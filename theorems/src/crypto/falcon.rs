//! Falcon (FN-DSA) digital signatures, through the `fn-dsa` crates.
//!
//! Which tactic proves what, and why:
//!
//! - `bv_decide` (Kani): conversions and encodings, which are adds, shifts and masks.
//! - `exhaust`: everything that multiplies or divides mod q. Kani stalls on a symbolic 32-bit
//!   product (`mq_mmul`, and `mq_div`'s 18 of them), but q = 12289 is small: every residue pair
//!   is ~151M cases, a proof by exhaustion in seconds with `fn-dsa-comm` optimized (see the
//!   workspace `Cargo.toml`). Degree-1 polynomials (`logn = 0`) reach the scalar arithmetic
//!   through the public API; the NTT is exhausted at degree 2 (`logn = 1`).
//! - `plausible`: full-size polynomials (`logn` 1..=10) against schoolbook arithmetic, and the
//!   signature scheme itself.

use fn_dsa_comm::{HASH_ID_RAW, HASH_ID_SHA256, codec, compute_mu, hash_to_point, mq};
use fn_dsa_kgen::{
    FN_DSA_LOGN_512, KeyPairGenerator, KeyPairGeneratorStandard, sign_key_size, vrfy_key_size,
};
use fn_dsa_sign::{DomainContext, SigningKey, SigningKey512, signature_size};
use fn_dsa_vrfy::{VerifyingKey, VerifyingKey512};
use gentzen::assume;
use rand_chacha::ChaCha20Rng;
use rand_core::RngCore;
use rand_core::SeedableRng;

const Q: u16 = 12289;
const QU: u32 = Q as u32;
const QI: i32 = Q as i32;
/// Signed inputs of `mqpoly_signed_to_ext` lie in `[-q/2, q/2]`.
const HALF_Q: i16 = (Q / 2) as i16;
/// Largest absolute value a signature coefficient may have.
const B_INF: i16 = codec::B_INF as i16;

// The signature scheme

fn gen_keypair(seed: [u8; 32]) -> (SigningKey512, VerifyingKey512, ChaCha20Rng) {
    let mut rng = ChaCha20Rng::from_seed(seed);
    let mut kg = KeyPairGeneratorStandard::default();
    let mut sk = [0u8; sign_key_size(FN_DSA_LOGN_512)];
    let mut vk = [0u8; vrfy_key_size(FN_DSA_LOGN_512)];
    kg.keygen(FN_DSA_LOGN_512, &mut rng, &mut sk, &mut vk);
    (
        SigningKey512::decode(&sk).unwrap(),
        VerifyingKey512::decode(&vk).unwrap(),
        rng,
    )
}

/// For any seed and message, `verify(vk, ctx, msg, sign(sk, ctx, msg))` holds (logn 9), with
/// the message pre-hashed as SHA-256 and the domain context `b"gentzen"`.
#[gentzen::theorem(by = plausible, runs = 100)]
fn sign_and_verify(seed: [u8; 32], message: [u8; 32]) -> bool {
    let (mut sign_key, vrfy_key, mut rng) = gen_keypair(seed);

    let ctx = DomainContext(b"gentzen");
    let mut sig = [0u8; signature_size(FN_DSA_LOGN_512)];
    sign_key.sign(&mut rng, &ctx, &HASH_ID_SHA256, &message, &mut sig);

    vrfy_key.verify(&sig, &ctx, &HASH_ID_SHA256, &message)
}

/// A signature on `m` does not verify for `m' ≠ m`
#[gentzen::theorem(by = plausible, runs = 100)]
fn wrong_message_rejected(seed: [u8; 32], message: [u8; 32], wrong_message: [u8; 32]) -> bool {
    assume(message != wrong_message);
    let (mut sign_key, vrfy_key, mut rng) = gen_keypair(seed);
    let ctx = DomainContext(b"gentzen");
    let mut sig = [0u8; signature_size(FN_DSA_LOGN_512)];
    sign_key.sign(&mut rng, &ctx, &HASH_ID_SHA256, &message, &mut sig);
    !vrfy_key.verify(&sig, &ctx, &HASH_ID_SHA256, &wrong_message)
}

/// A signature made with one key does not verify, on the same message, under another key
#[gentzen::theorem(by = plausible, runs = 100)]
fn wrong_key_rejected(seed: [u8; 32], message: [u8; 32]) -> bool {
    let (mut sign_key1, _vrfy_key1, mut rng) = gen_keypair(seed);
    let (_sign_key2, vrfy_key2, _) = gen_keypair(seed.map(|b| b ^ 0xFF));

    let ctx = DomainContext(b"gentzen");
    let mut sig = [0u8; signature_size(FN_DSA_LOGN_512)];
    sign_key1.sign(&mut rng, &ctx, &HASH_ID_SHA256, &message, &mut sig); // sign with key1
    !vrfy_key2.verify(&sig, &ctx, &HASH_ID_SHA256, &message) // verify with key2
}

/// Same message, different domain context → reject
#[gentzen::theorem(by = plausible, runs = 100)]
fn wrong_context_detected(seed: [u8; 32], message: [u8; 32]) -> bool {
    let (mut sign_key, vrfy_key, mut rng) = gen_keypair(seed);
    let ctx_1 = DomainContext(b"gentzen");
    let ctx_2 = DomainContext(b"wrongctx");
    let mut sig = [0u8; signature_size(FN_DSA_LOGN_512)];
    sign_key.sign(&mut rng, &ctx_1, &HASH_ID_SHA256, &message, &mut sig);
    !vrfy_key.verify(&sig, &ctx_2, &HASH_ID_SHA256, &message)
}

/// Same message and context, signed pre-hashed but verified as raw → reject
#[gentzen::theorem(by = plausible, runs = 100)]
fn wrong_hash_id_detected(seed: [u8; 32], message: [u8; 32]) -> bool {
    let (mut sign_key, vrfy_key, mut rng) = gen_keypair(seed);
    let ctx = DomainContext(b"gentzen");
    let mut sig = [0u8; signature_size(FN_DSA_LOGN_512)];
    sign_key.sign(&mut rng, &ctx, &HASH_ID_SHA256, &message, &mut sig);
    !vrfy_key.verify(&sig, &ctx, &HASH_ID_RAW, &message)
}

/// Flipping one bit of the signature → reject (or decode error)
#[gentzen::theorem(by = plausible, runs = 100)]
fn bitflip_rejected(seed: [u8; 32], message: [u8; 32]) -> bool {
    let (mut sign_key, vrfy_key, mut rng) = gen_keypair(seed);
    let ctx = DomainContext(b"gentzen");
    let mut sig = [0u8; signature_size(FN_DSA_LOGN_512)];
    sign_key.sign(&mut rng, &ctx, &HASH_ID_SHA256, &message, &mut sig);
    let random_index = (rng.next_u32() as usize) % sig.len();
    let random_bit = rng.next_u32() % 8;
    sig[random_index] ^= 1 << random_bit;
    !vrfy_key.verify(&sig, &ctx, &HASH_ID_SHA256, &message)
}

/// The verifying key re-derived from the signing key equals the one keygen output
#[gentzen::theorem(by = plausible, runs = 100)]
fn vk_from_sk(seed: [u8; 32]) -> bool {
    let mut rng = ChaCha20Rng::from_seed(seed);
    let mut kg = KeyPairGeneratorStandard::default();
    let mut sk = [0u8; sign_key_size(FN_DSA_LOGN_512)];
    let mut vk = [0u8; vrfy_key_size(FN_DSA_LOGN_512)];
    kg.keygen(FN_DSA_LOGN_512, &mut rng, &mut sk, &mut vk);
    let sign_key = SigningKey512::decode(&sk).unwrap();

    let mut rederived_vrfy_key = [0u8; vrfy_key_size(FN_DSA_LOGN_512)];
    sign_key.to_verifying_key(&mut rederived_vrfy_key);
    rederived_vrfy_key == vk
}

/// The message representative μ separates raw messages from pre-hashed ones, and one domain
/// context from another
#[gentzen::theorem(by = plausible, runs = 1_000)]
fn mu_domain_separation(seed: [u8; 32], message: [u8; 32]) -> bool {
    let mut hashed_vrfy_key = [0u8; 64];
    ChaCha20Rng::from_seed(seed).fill_bytes(&mut hashed_vrfy_key);
    let ctx = fn_dsa_comm::DomainContext(b"gentzen");
    let other_ctx = fn_dsa_comm::DomainContext(b"gentzen2");
    let raw = compute_mu(&hashed_vrfy_key, &ctx, &HASH_ID_RAW, &message);
    let prehashed = compute_mu(&hashed_vrfy_key, &ctx, &HASH_ID_SHA256, &message);
    let other = compute_mu(&hashed_vrfy_key, &other_ctx, &HASH_ID_RAW, &message);
    raw != prehashed && raw != other
}

/// Hashing (nonce, μ) to a point is deterministic, and every coefficient is in [0, q)
#[gentzen::theorem(by = plausible, runs = 200)]
fn hash_to_point_in_range(seed: [u8; 32]) -> bool {
    let mut rng = ChaCha20Rng::from_seed(seed);
    let (mut nonce, mut mu) = ([0u8; 40], [0u8; 64]);
    rng.fill_bytes(&mut nonce);
    rng.fill_bytes(&mut mu);
    let (mut c, mut again) = ([0u16; 512], [0u16; 512]);
    hash_to_point(&nonce, &mu, &mut c);
    hash_to_point(&nonce, &mu, &mut again);
    c.iter().all(|x| *x < Q) && c == again
}

// Representations mod q: external [0, q), internal [1, q] (q stands for 0), small, signed

/// The residue an internal coefficient in [1, q] stands for, in [0, q).
fn residue(x: u16) -> u16 {
    if x == Q { 0 } else { x }
}

/// The centred value of a coefficient in [0, q] (internal q counts as 0), in [-q/2, q/2].
fn centred(x: u16) -> i32 {
    if x > Q / 2 { x as i32 - QI } else { x as i32 }
}

/// For `a, b` in internal repr `[1, q]`, `mqpoly_sub_int` gives a value in `[1, q]` that is `≡ a −
/// b (mod q)`
#[gentzen::theorem(by = bv_decide, description = "Falcon's internal representation of integers mod q is closed under subtraction.")]
fn sub_int_mod_q(#[gentzen::range(1..=Q)] a: u16, #[gentzen::range(1..=Q)] b: u16) -> bool {
    let mut array_a = [a];
    mq::mqpoly_sub_int(0, &mut array_a, &[b]);
    let r = array_a[0];
    // q stands for 0 in internal repr, so compare residues
    (1..=Q).contains(&r) && residue(r) == (residue(a) + Q - residue(b)) % Q
}

/// For every x < q: `mqpoly_ext_to_int` gives a value in [1, q], and `mqpoly_int_to_ext` brings
/// back x.
#[gentzen::theorem(by = bv_decide, description = "Falcon's internal representation of integers mod q is consistent with the external representation.")]
fn ext_to_int_and_back(#[gentzen::range(0..Q)] x: u16) -> bool {
    let mut a = [x];
    mq::mqpoly_ext_to_int(0, &mut a);
    let internal = (1..=Q).contains(&a[0]) && residue(a[0]) == x;
    mq::mqpoly_int_to_ext(0, &mut a);
    internal && a[0] == x
}

/// For every x in [1, q]: `mqpoly_int_to_ext` gives x's residue in [0, q), and
/// `mqpoly_ext_to_int` brings back x
#[gentzen::theorem(by = bv_decide)]
fn int_to_ext_and_back(#[gentzen::range(1..=Q)] x: u16) -> bool {
    let mut a = [x];
    mq::mqpoly_int_to_ext(0, &mut a);
    let external = a[0] == residue(x);
    mq::mqpoly_ext_to_int(0, &mut a);
    external && a[0] == x
}

/// For every v in [-q/2, q/2], `mqpoly_signed_to_ext` gives v mod q in [0, q)
#[gentzen::theorem(by = bv_decide)]
fn signed_to_ext(#[gentzen::range(-HALF_Q..=HALF_Q)] v: i16) -> bool {
    let mut d = [0u16];
    mq::mqpoly_signed_to_ext(0, &[v], &mut d);
    let expected = if v < 0 {
        (v as i32 + QI) as u16
    } else {
        v as u16
    };
    d[0] == expected
}

/// For every i8 f, `mqpoly_small_to_int` gives f mod q in internal repr [1, q]
#[gentzen::theorem(by = bv_decide)]
fn small_to_int(f: i8) -> bool {
    let mut d = [0u16];
    mq::mqpoly_small_to_int(0, &[f], &mut d);
    // 0 maps to q, its internal representation.
    let expected = if f <= 0 {
        (QI + f as i32) as u16
    } else {
        f as u16
    };
    d[0] == expected
}

/// For every x in [1, q], `mqpoly_int_to_small` succeeds exactly when x's centred value is in
/// [-127, 127], and then returns that value
#[gentzen::theorem(by = bv_decide)]
fn int_to_small(#[gentzen::range(1..=Q)] x: u16) -> bool {
    let mut f = [0i8];
    let ok = mq::mqpoly_int_to_small(0, &[x], &mut f);
    let c = centred(x);
    let small = (-127..=127).contains(&c);
    ok == small && (!small || f[0] as i32 == c)
}

/// Small coefficients survive internal repr and back, except -128, which `int_to_small` rejects
#[gentzen::theorem(by = bv_decide)]
fn small_round_trip(f: i8) -> bool {
    let mut d = [0u16];
    mq::mqpoly_small_to_int(0, &[f], &mut d);
    let mut back = [0i8];
    let ok = mq::mqpoly_int_to_small(0, &d, &mut back);
    if f == i8::MIN {
        !ok
    } else {
        ok && back[0] == f
    }
}

// Multiplication and division mod q: exhausted, since Kani stalls on symbolic products

/// For all a, b in [1, q], `mqpoly_mul_ntt` (Montgomery multiplication, then a fix-up by R²) gives
/// a value in [1, q] that is ≡ a·b (mod q)
#[gentzen::theorem(by = exhaust)]
fn mul_ntt_mod_q(#[gentzen::range(1..=Q)] a: u16, #[gentzen::range(1..=Q)] b: u16) -> bool {
    let mut r = [a];
    mq::mqpoly_mul_ntt(0, &mut r, &[b]);
    (1..=Q).contains(&r[0]) && r[0] as u32 % QU == a as u32 * b as u32 % QU
}

/// For all a, b in [1, q], `mqpoly_div_ntt` gives a/b mod q in [1, q] when b ≢ 0; for b = q (zero)
/// it reports failure and gives q (zero)
#[gentzen::theorem(by = exhaust)]
fn div_ntt_mod_q(#[gentzen::range(1..=Q)] a: u16, #[gentzen::range(1..=Q)] b: u16) -> bool {
    let mut r = [a];
    let invertible = mq::mqpoly_div_ntt(0, &mut r, &[b]);
    if b == Q {
        !invertible && r[0] == Q
    } else {
        invertible && (1..=Q).contains(&r[0]) && r[0] as u32 * b as u32 % QU == a as u32 % QU
    }
}

/// A constant small polynomial f is invertible mod q exactly when f ≠ 0
#[gentzen::theorem(by = exhaust)]
fn small_is_invertible_constant(#[gentzen::range(i8::MIN..=i8::MAX)] f: i8) -> bool {
    let mut tmp = [0u16];
    mq::mqpoly_small_is_invertible(0, &[f], &mut tmp) == (f != 0)
}

/// For all small constants f ≠ 0 and g, `mqpoly_div_small_nttx` gives h in [0, q) with h·f ≡ g
#[gentzen::theorem(by = exhaust)]
fn div_small_constant(
    #[gentzen::range(i8::MIN..=i8::MAX)] f: i8,
    #[gentzen::range(i8::MIN..=i8::MAX)] g: i8,
) -> bool {
    assume(f != 0);
    let (mut h, mut tmp) = ([0u16], [0u16]);
    mq::mqpoly_div_small_nttx(0, &[f], &[g], &mut h, &mut tmp);
    h[0] < Q && (h[0] as i64 * f as i64 - g as i64).rem_euclid(QI as i64) == 0
}

/// For every degree-2 polynomial in internal repr, the NTT keeps coefficients in [1, q] and the
/// inverse NTT gives back the polynomial exactly
#[gentzen::theorem(by = exhaust)]
fn ntt_round_trip_degree_2(
    #[gentzen::range(1..=Q)] a0: u16,
    #[gentzen::range(1..=Q)] a1: u16,
) -> bool {
    let mut a = [a0, a1];
    mq::mqpoly_int_to_NTT(1, &mut a);
    let in_range = a.iter().all(|c| (1..=Q).contains(c));
    mq::mqpoly_NTT_to_int(1, &mut a);
    in_range && a == [a0, a1]
}

// Full-size polynomials: sampled against schoolbook arithmetic

/// `n` coefficients in external repr [0, q).
fn random_ext(rng: &mut ChaCha20Rng, n: usize) -> Vec<u16> {
    (0..n).map(|_| (rng.next_u32() % QU) as u16).collect()
}

/// `n` small coefficients in [-5, 5], about the size of Falcon's secret f and g.
fn random_small(rng: &mut ChaCha20Rng, n: usize) -> Vec<i8> {
    (0..n).map(|_| (rng.next_u32() % 11) as i8 - 5).collect()
}

/// Small coefficients mod q, in external repr.
fn small_to_ext(f: &[i8]) -> Vec<u16> {
    f.iter()
        .map(|&x| (x as i32).rem_euclid(QI) as u16)
        .collect()
}

/// a·b mod (X^n + 1, q) by schoolbook multiplication, in external repr: independent of the NTT.
fn negacyclic_mul(a: &[u16], b: &[u16]) -> Vec<u16> {
    let n = a.len();
    let q = QU as u64;
    let mut c = vec![0u64; n];
    for i in 0..n {
        for j in 0..n {
            let p = a[i] as u64 * b[j] as u64 % q;
            // X^n = -1: a product that wraps past degree n - 1 is subtracted.
            if i + j < n {
                c[i + j] = (c[i + j] + p) % q;
            } else {
                c[i + j - n] = (c[i + j - n] + q - p) % q;
            }
        }
    }
    c.into_iter().map(|x| x as u16).collect()
}

/// For every degree 2^logn up to 1024, the inverse NTT undoes the NTT
#[gentzen::theorem(by = plausible, runs = 200)]
fn ntt_round_trip(#[gentzen::range(1..=10)] logn: u32, seed: [u8; 32]) -> bool {
    let mut rng = ChaCha20Rng::from_seed(seed);
    let mut a = random_ext(&mut rng, 1 << logn);
    let original = a.clone();
    mq::mqpoly_ext_to_int(logn, &mut a);
    mq::mqpoly_int_to_NTT(logn, &mut a);
    mq::mqpoly_NTT_to_int(logn, &mut a);
    mq::mqpoly_int_to_ext(logn, &mut a);
    a == original
}

/// For every degree 2^logn up to 1024, multiplying in the NTT domain equals schoolbook
/// multiplication mod X^n + 1 and q
#[gentzen::theorem(by = plausible, runs = 30)]
fn ntt_mul_is_negacyclic(#[gentzen::range(1..=10)] logn: u32, seed: [u8; 32]) -> bool {
    let mut rng = ChaCha20Rng::from_seed(seed);
    let n = 1 << logn;
    let (a, b) = (random_ext(&mut rng, n), random_ext(&mut rng, n));
    let (mut x, mut y) = (a.clone(), b.clone());
    mq::mqpoly_ext_to_int(logn, &mut x);
    mq::mqpoly_ext_to_int(logn, &mut y);
    mq::mqpoly_int_to_NTT(logn, &mut x);
    mq::mqpoly_int_to_NTT(logn, &mut y);
    mq::mqpoly_mul_ntt(logn, &mut x, &y);
    mq::mqpoly_NTT_to_int(logn, &mut x);
    mq::mqpoly_int_to_ext(logn, &mut x);
    x == negacyclic_mul(&a, &b)
}

/// For invertible small f, `mqpoly_div_small_nttx` gives h = g/f: h·f = g mod X^n + 1 and q
/// (the public key h = g/f of keygen)
#[gentzen::theorem(by = plausible, runs = 30)]
fn div_small_inverts_f(#[gentzen::range(1..=10)] logn: u32, seed: [u8; 32]) -> bool {
    let mut rng = ChaCha20Rng::from_seed(seed);
    let n = 1 << logn;
    let (f, g) = (random_small(&mut rng, n), random_small(&mut rng, n));
    let mut tmp = vec![0u16; n];
    assume(mq::mqpoly_small_is_invertible(logn, &f, &mut tmp));
    let mut h = vec![0u16; n];
    mq::mqpoly_div_small_nttx(logn, &f, &g, &mut h, &mut tmp);
    // h comes out in the NTT domain, with external-range coefficients; bring it back.
    mq::mqpoly_ext_to_int(logn, &mut h);
    mq::mqpoly_NTT_to_int(logn, &mut h);
    mq::mqpoly_int_to_ext(logn, &mut h);
    negacyclic_mul(&h, &small_to_ext(&f)) == small_to_ext(&g)
}

// Norms: the bound a signature must meet

/// For every x in [0, q), the squared norm of a constant polynomial is x's centred value squared,
/// or saturates to 2^32 - 1 when that value exceeds B_INF in absolute value
#[gentzen::theorem(by = exhaust)]
fn sqnorm_binf_constant(#[gentzen::range(0..Q)] x: u16) -> bool {
    let c = centred(x);
    let expected = if c.abs() > codec::B_INF {
        u32::MAX
    } else {
        (c * c) as u32
    };
    mq::mqpoly_sqnorm_binf(0, &[x]) == expected
}

/// For every degree up to 1024, `mqpoly_sqnorm_binf` is the sum of centred squares, or 2^32 - 1
/// when a coefficient exceeds B_INF or the sum reaches 2^31
#[gentzen::theorem(by = plausible, runs = 500)]
fn sqnorm_binf(#[gentzen::range(1..=10)] logn: u32, seed: [u8; 32]) -> bool {
    let mut rng = ChaCha20Rng::from_seed(seed);
    let n = 1usize << logn;
    let bound = codec::B_INF as u32;
    let mut c: Vec<i32> = (0..n)
        .map(|_| (rng.next_u32() % (2 * bound + 1)) as i32 - codec::B_INF)
        .collect();
    // Half the runs put one coefficient anywhere in [-q/2, q/2], usually past B_INF.
    if rng.next_u32() & 1 == 0 {
        let i = rng.next_u32() as usize % n;
        c[i] = (rng.next_u32() % QU) as i32 - QI / 2;
    }
    let a: Vec<u16> = c.iter().map(|&v| v.rem_euclid(QI) as u16).collect();
    let sum: u64 = c.iter().map(|&v| (v * v) as u64).sum();
    let saturated = c.iter().any(|v| v.abs() > codec::B_INF) || sum >= 1 << 31;
    mq::mqpoly_sqnorm_binf(logn, &a) == if saturated { u32::MAX } else { sum as u32 }
}

/// For every v in [-2047, 2047], the squared norm of the constant polynomial v is v²
#[gentzen::theorem(by = exhaust)]
fn signed_sqnorm_constant(#[gentzen::range(-2047..=2047)] v: i16) -> bool {
    mq::signed_poly_sqnorm(0, &[v]) == (v as i32 * v as i32) as u32
}

/// For every degree up to 1024 with coefficients in [-2047, 2047], `signed_poly_sqnorm` is the
/// exact sum of squares (it fits in 32 bits)
#[gentzen::theorem(by = plausible, runs = 500)]
fn signed_sqnorm(#[gentzen::range(1..=10)] logn: u32, seed: [u8; 32]) -> bool {
    let mut rng = ChaCha20Rng::from_seed(seed);
    let v: Vec<i16> = (0..1usize << logn)
        .map(|_| (rng.next_u32() % 4095) as i16 - 2047)
        .collect();
    let sum: u64 = v.iter().map(|&x| (x as i64 * x as i64) as u64).sum();
    mq::signed_poly_sqnorm(logn, &v) as u64 == sum
}

// Encodings: keys and signatures on the wire

/// Four coefficients in [0, q) encode to 7 bytes (14 bits each) and decode back
#[gentzen::theorem(by = bv_decide)]
fn modq_round_trip(
    #[gentzen::range(0..Q)] h0: u16,
    #[gentzen::range(0..Q)] h1: u16,
    #[gentzen::range(0..Q)] h2: u16,
    #[gentzen::range(0..Q)] h3: u16,
) -> bool {
    let h = [h0, h1, h2, h3];
    let mut d = [0u8; 7];
    let written = codec::modq_encode(&h, &mut d);
    let mut back = [0u16; 4];
    written == 7 && codec::modq_decode(&d, &mut back) == Some(7) && back == h
}

/// Any 7 bytes decode exactly when all four 14-bit fields are below q, and then re-encode to the
/// same bytes: a public key has one encoding
#[gentzen::theorem(by = bv_decide)]
fn modq_decode_canonical(d: [u8; 7]) -> bool {
    let mut x = 0u64;
    for (i, byte) in d.iter().enumerate() {
        x |= (*byte as u64) << (8 * i);
    }
    let fields = [0, 1, 2, 3].map(|i| ((x >> (14 * i)) & 0x3FFF) as u16);
    let valid = fields.iter().all(|f| *f < Q);
    let mut h = [0u16; 4];
    match codec::modq_decode(&d, &mut h) {
        Some(7) => {
            let mut again = [0u8; 7];
            codec::modq_encode(&h, &mut again);
            valid && h == fields && again == d
        }
        None => !valid,
        Some(_) => false,
    }
}

/// Every pair of signature coefficients in [-B_INF, B_INF] compresses and decompresses back
#[gentzen::theorem(by = exhaust)]
fn comp_round_trip(
    #[gentzen::range(-B_INF..=B_INF)] a: i16,
    #[gentzen::range(-B_INF..=B_INF)] b: i16,
) -> bool {
    // Each value takes at most 15 bits.
    let mut d = [0u8; 4];
    let mut v = [0i16; 2];
    codec::comp_encode(&[a, b], &mut d) && codec::comp_decode(&d, &mut v) && v == [a, b]
}

/// `comp_encode` accepts an i16 exactly when its absolute value is at most B_INF
#[gentzen::theorem(by = exhaust)]
fn comp_encode_bounds(#[gentzen::range(i16::MIN..=i16::MAX)] v: i16) -> bool {
    let mut d = [0u8; 2];
    codec::comp_encode(&[v], &mut d) == ((v as i32).abs() <= codec::B_INF)
}

/// Any 2 bytes that decompress to a coefficient are that coefficient's only encoding (no "-0",
/// no stray padding bits): a signature cannot be re-encoded
#[gentzen::theorem(by = exhaust)]
fn comp_decode_canonical(
    #[gentzen::range(0..=u8::MAX)] d0: u8,
    #[gentzen::range(0..=u8::MAX)] d1: u8,
) -> bool {
    let mut v = [0i16];
    if !codec::comp_decode(&[d0, d1], &mut v) {
        return true;
    }
    let mut again = [0u8; 2];
    codec::comp_encode(&v, &mut again) && again == [d0, d1]
}

/// Eight coefficients in [-(2^(NBITS-1) - 1), 2^(NBITS-1) - 1] encode to NBITS bytes and decode
/// back.
fn trim_i8_round_trip<const NBITS: u32>(bytes: [i8; 8]) -> bool {
    // Sign-extend each byte's low NBITS bits: every in-range value is reached, so Kani still
    // covers them all, and sampling is not rejected almost always (an `assume` that all 8 random
    // bytes fit in 5 bits accepts ~1 in 10^8). Only -2^(NBITS-1) is excluded: it has no encoding.
    let shift = 32 - NBITS;
    let f = bytes.map(|x| (((x as i32) << shift) >> shift) as i8);
    assume(f.iter().all(|x| *x as i32 != -(1i32 << (NBITS - 1))));
    let len = NBITS as usize;
    let mut d = [0u8; 8];
    let written = codec::trim_i8_encode(&f, NBITS, &mut d[..len]);
    let mut back = [0i8; 8];
    written == len && codec::trim_i8_decode(&d[..len], &mut back, NBITS) == Some(len) && back == f
}

/// Secret f, g at logn 10 (5 bits per coefficient) encode and decode back
#[gentzen::theorem(by = bv_decide)]
fn trim_i8_round_trip_5(f: [i8; 8]) -> bool {
    trim_i8_round_trip::<5>(f)
}

/// Secret f, g at logn 8 and 9 (6 bits per coefficient) encode and decode back
#[gentzen::theorem(by = bv_decide)]
fn trim_i8_round_trip_6(f: [i8; 8]) -> bool {
    trim_i8_round_trip::<6>(f)
}

/// Secret f, g at logn 6 and 7 (7 bits per coefficient) encode and decode back
#[gentzen::theorem(by = bv_decide)]
fn trim_i8_round_trip_7(f: [i8; 8]) -> bool {
    trim_i8_round_trip::<7>(f)
}

/// Secret F, G, and f, g at logn 2..=5 (8 bits per coefficient), encode and decode back
#[gentzen::theorem(by = bv_decide)]
fn trim_i8_round_trip_8(f: [i8; 8]) -> bool {
    trim_i8_round_trip::<8>(f)
}
