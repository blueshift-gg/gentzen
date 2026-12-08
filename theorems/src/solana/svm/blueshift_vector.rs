//! Vector's Ed25519 program (blueshift-gg/vector) on a real SVM, with rent enforced: alice's
//! vector moves only under her signature. Loads `tests/fixtures/vector_ed25519.so`.

use ed25519_dalek::{Signer, SigningKey};
use gentzen::{Spec, spec};
use gentzen_solana::{
    Account, Accounts, Instruction, Pubkey, Svm, TransactionError, address, wallet,
};
use vector_core::{
    ED25519, VectorAccount, advance_vector_digest, create_advance_instruction,
    create_close_subinstruction, create_passthrough_instruction, create_withdraw_subinstruction,
    ed25519_pubkey, find_vector_pda,
};

use crate::lamports::WALLET;

/// `Rent::default().minimum_balance(65)`: a 33-byte header and a 32-byte Ed25519 key.
const VECTOR_RENT: u64 = 1_343_280;
/// Lamports alice's vector holds above its rent: few, so `decide` visits few states.
const SPARE: u64 = 10;
/// The nonce both vectors start from.
const START: [u8; 32] = [0xff; 32];

/// The vector's nonce; zeros once it is closed.
fn nonce(s: &Accounts, vector: &Pubkey) -> [u8; 32] {
    let data = &s.get(vector).data;
    data.get(..32)
        .map_or([0; 32], |n| n.try_into().expect("32 bytes"))
}

/// The vector account of `identity` holding `lamports`, at `START`.
fn vector_account(identity: [u8; 32], lamports: u64) -> (Pubkey, Account) {
    let (pda, bump) = find_vector_pda(&ED25519, &identity);
    let mut data = VectorAccount { nonce: START, bump }.header_bytes().to_vec();
    data.extend(identity);
    let account = Account {
        lamports,
        data,
        owner: ED25519.program_id,
        executable: false,
        rent_epoch: 0,
    };
    (pda, account)
}

/// `signer` signs an advance of `identity`'s vector at `nonce`, committing to `signed` after it;
/// the transaction sends that advance followed by `sent` (the same, unless tampered with).
fn advance(
    identity: &[u8; 32],
    signer: &SigningKey,
    nonce: &[u8; 32],
    signed: &[Instruction],
    sent: &[Instruction],
) -> Vec<Instruction> {
    let digest = advance_vector_digest(&ED25519, nonce, identity, &[], signed);
    let signature = signer.sign(&digest).to_bytes();
    let mut tx = vec![create_advance_instruction(&ED25519, identity, &signature)];
    tx.extend_from_slice(sent);
    tx
}

/// An action whose transaction is built over `vector`'s nonce now, as a real signer would.
fn signed<A: 'static>(
    svm: &Svm,
    payer: Pubkey,
    vector: Pubkey,
    build: impl Fn([u8; 32], A) -> Vec<Instruction> + 'static,
) -> impl Fn(&mut Accounts, A) -> Result<(), TransactionError> + 'static {
    let tx = svm.transaction(payer, move |(nonce, arg)| build(nonce, arg));
    move |s, arg| {
        tx(s, (nonce(s, &vector), arg))?;
        // shortcut: the runtime deletes accounts left without lamports, mollusk keeps them;
        // emulated for this vector only, move it into gentzen-solana when another spec needs it.
        let (_, account) =
            s.0.iter_mut()
                .find(|(key, _)| *key == vector)
                .expect("tracked");
        if account.lamports == 0 {
            *account = Account::default();
        }
        Ok(())
    }
}

/// Only alice's key moves her vector: mallory's forged, tampered, appended, cross-vector and
/// unadvanced transactions never take from it, nor a replay once its nonce is spent.
#[gentzen::theorem(by = decide)]
fn only_the_key_moves_the_vector() -> Spec<Accounts> {
    let [alice, mallory, payer] = ["alice", "mallory", "payer"].map(address);
    let (alice_key, mallory_key) = (
        SigningKey::from_bytes(&[1; 32]),
        SigningKey::from_bytes(&[2; 32]),
    );
    let (alice_id, mallory_id) = (ed25519_pubkey(&alice_key), ed25519_pubkey(&mallory_key));
    let (vector, alice_vector) = vector_account(alice_id, VECTOR_RENT + SPARE);
    let (mallory_vector, mallory_vector_account) = vector_account(mallory_id, VECTOR_RENT);
    let svm = Svm::default()
        .program(&ED25519.program_id, "vector_ed25519")
        .rent();
    // A passthrough under alice's vector that withdraws `amount` to `to`, or closes it to alice.
    let pays = move |to: Pubkey, amount| {
        let withdraw = create_withdraw_subinstruction(&ED25519, &alice_id, &to, amount);
        create_passthrough_instruction(&ED25519, &alice_id, &[withdraw])
    };
    let close = [create_passthrough_instruction(
        &ED25519,
        &alice_id,
        &[create_close_subinstruction(&ED25519, &alice_id, &alice)],
    )];

    let key = alice_key.clone();
    let alice_withdraws = signed(&svm, payer, vector, move |n, amount| {
        let ix = [pays(alice, amount)];
        advance(&alice_id, &key, &n, &ix, &ix)
    });
    let key = alice_key.clone();
    let alice_closes = signed(&svm, payer, vector, move |n, ()| {
        advance(&alice_id, &key, &n, &close, &close)
    });
    let key = mallory_key.clone();
    let forges = signed(&svm, payer, vector, move |n, amount| {
        let ix = [pays(mallory, amount)];
        advance(&alice_id, &key, &n, &ix, &ix)
    });
    let key = alice_key.clone();
    let tampers = signed(&svm, payer, vector, move |n, amount| {
        advance(
            &alice_id,
            &key,
            &n,
            &[pays(alice, amount)],
            &[pays(mallory, amount)],
        )
    });
    let key = alice_key.clone();
    let appends = signed(&svm, payer, vector, move |n, amount| {
        let ix = [pays(alice, amount), pays(mallory, amount)];
        advance(&alice_id, &key, &n, &ix[..1], &ix)
    });
    // mallory's valid advance of her own vector, followed by a drain of alice's.
    let own_advance = signed(&svm, payer, mallory_vector, move |n, amount| {
        let ix = [pays(mallory, amount)];
        advance(&mallory_id, &mallory_key, &n, &ix, &ix)
    });
    // alice's first withdrawal, signed at `START`, captured and sent again.
    let first = [pays(alice, 1)];
    let first = advance(&alice_id, &alice_key, &START, &first, &first);
    let replays = svm.transaction(payer, move |()| first.clone());
    let bare_passthrough = svm.transaction(payer, move |amount| vec![pays(mallory, amount)]);
    let direct_withdraw = svm.instruction(move |amount| {
        create_withdraw_subinstruction(&ED25519, &alice_id, &mallory, amount)
    });

    let total = 3 * WALLET + 2 * VECTOR_RENT + SPARE;
    let accounts = [alice, mallory, payer, vector, mallory_vector];
    spec(Accounts(vec![
        (alice, wallet(WALLET)),
        (mallory, wallet(WALLET)),
        (payer, wallet(WALLET)),
        (vector, alice_vector),
        (mallory_vector, mallory_vector_account),
    ]))
    .trusting(svm.trusted())
    .trusting("vector-core's digest and instruction builders")
    .action("alice withdraws", [1, 5], alice_withdraws)
    .action("alice closes", [()], alice_closes)
    .action("mallory forges alice's signature", [1, 5], forges)
    .action("mallory tampers with alice's payload", [1, 5], tampers)
    .action("mallory appends to alice's transaction", [1, 5], appends)
    .action("mallory replays alice's first withdrawal", [()], replays)
    .action("mallory advances her own vector", [1, 5], own_advance)
    .action("mallory sends a bare passthrough", [1, 5], bare_passthrough)
    .action("mallory calls withdraw directly", [1, 5], direct_withdraw)
    .theorem("mallory never gains", move |s| {
        s.get(&mallory).lamports <= WALLET
    })
    .theorem("lamports conserved", move |s| {
        accounts.iter().map(|key| s.get(key).lamports).sum::<u64>() == total
    })
    .theorem("the vector keeps alice's key", move |s| {
        let account = s.get(&vector);
        account.lamports == 0
            || (account.owner == ED25519.program_id
                && account.data.get(33..) == Some(&alice_id[..]))
    })
    .step_theorem(
        "only alice's signature moves her vector",
        move |before, label, after| {
            before.get(&vector) == after.get(&vector)
            || label.starts_with("alice ")
            // Her own signed transaction, valid once: at the nonce she signed it over.
            || (label.starts_with("mallory replays") && nonce(before, &vector) == START)
        },
    )
    .step_theorem(
        "every signed step installs a new nonce",
        move |before, label, after| {
            !label.starts_with("alice ") || nonce(before, &vector) != nonce(after, &vector)
        },
    )
    .step_theorem(
        "a withdrawal or close moves its lamports to alice",
        move |before, label, after| {
            if !label.starts_with("alice ") {
                return true;
            }
            let lamports = |s: &Accounts, key| s.get(key).lamports;
            let gained = lamports(after, &alice).checked_sub(lamports(before, &alice));
            let lost = lamports(before, &vector).checked_sub(lamports(after, &vector));
            let emptied = !label.starts_with("alice closes(") || lamports(after, &vector) == 0;
            gained.is_some_and(|gained| gained > 0) && gained == lost && emptied
        },
    )
    // Every theorem above also holds if no transaction lands, e.g. with a stale .so.
    .reachable("alice can withdraw", |_, label, _| {
        label.starts_with("alice withdraws(")
    })
    .reachable("alice can close", |_, label, _| {
        label.starts_with("alice closes(")
    })
    .reachable("the replay lands at the start", |_, label, _| {
        label.starts_with("mallory replays")
    })
}
