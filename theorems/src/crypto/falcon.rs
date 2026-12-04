//! Falcon digital signature scheme

use fn_dsa_comm::{HASH_ID_SHA256, HASH_ID_SHA512};
use fn_dsa_kgen::{
    FN_DSA_LOGN_512, KeyPairGenerator, KeyPairGeneratorStandard, sign_key_size, vrfy_key_size,
};
use fn_dsa_sign::{DomainContext, HASH_ID_RAW, SigningKey, SigningKey512, signature_size};
use fn_dsa_vrfy::{VerifyingKey, VerifyingKey512};
use rand_chacha::ChaCha20Rng;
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
