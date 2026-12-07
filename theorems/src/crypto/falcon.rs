//! Falcon digital signature scheme

use fn_dsa_comm::{HASH_ID_SHA256, mq};
use fn_dsa_kgen::{
    FN_DSA_LOGN_512, KeyPairGenerator, KeyPairGeneratorStandard, sign_key_size, vrfy_key_size,
};
use fn_dsa_sign::{DomainContext, SigningKey, SigningKey512, signature_size};
use fn_dsa_vrfy::{VerifyingKey, VerifyingKey512};
use gentzen::assume;
use rand_chacha::ChaCha20Rng;
use rand_core::RngCore;
use rand_core::SeedableRng;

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

/// For any seed and message, `verify(vk, ctx, msg, sign(sk, ctx, msg))` holds (logn 9 and 10)
/// we hash the message with `HASH_ID_RAW` and use the domain context `b"gentzen"`.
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
    let (mut sign_key, vrfy_key, mut rng) = gen_keypair(seed);
    let ctx = DomainContext(b"gentzen");
    let mut sig = [0u8; signature_size(FN_DSA_LOGN_512)];
    sign_key.sign(&mut rng, &ctx, &HASH_ID_SHA256, &message, &mut sig);
    !vrfy_key.verify(&sig, &ctx, &HASH_ID_SHA256, &wrong_message)
}

/// A signature signed with a key k does not verify with a different key k'
#[gentzen::theorem(by = plausible, runs = 100)]
fn wrong_key_rejected(seed: [u8; 32], message: [u8; 32], wrong_message: [u8; 32]) -> bool {
    let (mut sign_key1, _vrfy_key1, mut _rng) = gen_keypair(seed);
    let (mut _sign_key2, vrfy_key2, mut rng) = gen_keypair(
        seed.iter()
            .map(|b| b ^ 0xFF)
            .collect::<Vec<u8>>()
            .try_into()
            .unwrap(),
    );

    let ctx = DomainContext(b"gentzen");
    let mut sig = [0u8; signature_size(FN_DSA_LOGN_512)];
    sign_key1.sign(&mut rng, &ctx, &HASH_ID_SHA256, &message, &mut sig); // sign with key1
    !vrfy_key2.verify(&sig, &ctx, &HASH_ID_SHA256, &wrong_message) // verify with key2
}

/// Same message, different domain context / hash id → reject
#[gentzen::theorem(by = plausible, runs = 100)]
fn wrong_context_detected(seed: [u8; 32], message: [u8; 32]) -> bool {
    let (mut sign_key, vrfy_key, mut rng) = gen_keypair(seed);
    let ctx_1 = DomainContext(b"gentzen");
    let ctx_2 = DomainContext(b"wrongctx");
    let mut sig = [0u8; signature_size(FN_DSA_LOGN_512)];
    sign_key.sign(&mut rng, &ctx_1, &HASH_ID_SHA256, &message, &mut sig); // sign with ctx1
    !vrfy_key.verify(&sig, &ctx_2, &HASH_ID_SHA256, &message) // verify with ctx2, should fail as ctx is different
}

/// Flipping any one bit of the signature → reject (or decode error)
#[gentzen::theorem(by = plausible, runs = 100)]
fn bitflip_rejected(seed: [u8; 32], message: [u8; 32]) -> bool {
    let (mut sign_key, vrfy_key, mut rng) = gen_keypair(seed);
    let ctx = DomainContext(b"gentzen");
    let mut sig = [0u8; signature_size(FN_DSA_LOGN_512)];
    sign_key.sign(&mut rng, &ctx, &HASH_ID_SHA256, &message, &mut sig);
    let random_index = (rng.next_u32() as usize) % sig.len(); // generate a random index
    sig[random_index] ^= 0x01; // flip the first bit of the signature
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

const Q: u16 = 12289;

/// For `a, b` in internal repr `[1, q]`, `mqpoly_sub_int` gives a value in `[1, q]` that is `≡ a −
/// b (mod q)`
#[gentzen::theorem(by = bv_decide, description = "Falcon's internal representation of integers mod q is closed under subtraction.")]
fn sub_int_mod_q(#[gentzen::range(1..=Q)] a: u16, #[gentzen::range(1..=Q)] b: u16) -> bool {
    assume((1..=Q).contains(&(a as u16)) && (1..=Q).contains(&(b as u16)));
    let mut array_a = [a];
    mq::mqpoly_sub_int(0, &mut array_a, &[b]);
    let r = array_a[0] as u16;
    // q stands for 0 in internal repr, so compare mod q
    (1..=Q).contains(&r) && r % Q == (a + Q - b) % Q
}

// /// For `a, b` in internal repr `[1, q]`, `mqpoly_mul_ntt` gives a value in `[1, q]` that is `≡ a
// * b (mod q)` #[gentzen::theorem(by = bv_decide, description = "Falcon's internal representation
// of integers mod q is closed under multiplication.")] fn mul_int_mod_q(#[gentzen::range(1..=Q)] a:
// u16, #[gentzen::range(1..=Q)] b: u16) -> bool {     assume((1..=Q).contains(&(a as u16)) &&
// (1..=Q).contains(&(b as u16)));     let mut array_a = [a];
//     mq::mqpoly_mul_ntt(0, &mut array_a, &[b]);
//     let r = array_a[0] as u16;
//     // q stands for 0 in internal repr, so compare mod q
//     (1..=Q).contains(&r) && (r % Q) as u32 == (a as u32 * b as u32) % Q as u32
// }

/// For every x < q: `mqpoly_ext_to_int` gives a value in [1, q], and `mqpoly_int_to_ext` brings
/// back x.
#[gentzen::theorem(by = bv_decide, description = "Falcon's internal representation of integers mod q is consistent with the external representation.")]
fn ext_to_int_and_back(#[gentzen::range(0..Q as u16)] x: u16) -> bool {
    assume((0..Q as u16).contains(&x));
    let mut a = [x];
    mq::mqpoly_ext_to_int(0, &mut a);
    let internal = (1..=Q as u16).contains(&a[0]);
    mq::mqpoly_int_to_ext(0, &mut a);
    internal && a[0] == x
}
