//! A tiny instruction codec: a tag byte, then a little-endian amount.

#[derive(Clone, Debug, PartialEq, Eq)]
enum Instruction {
    Deposit(u64),
    Withdraw(u64),
    Close,
}

fn encode(instruction: &Instruction) -> Vec<u8> {
    let (tag, amount) = match instruction {
        Instruction::Deposit(amount) => (0, Some(amount)),
        Instruction::Withdraw(amount) => (1, Some(amount)),
        Instruction::Close => (2, None),
    };
    let amount = amount.map(|amount| amount.to_le_bytes().to_vec());
    [vec![tag], amount.unwrap_or_default()].concat()
}

fn decode(bytes: &[u8]) -> Option<Instruction> {
    let (&tag, rest) = bytes.split_first()?;
    let amount = || Some(u64::from_le_bytes(rest.try_into().ok()?));
    match tag {
        0 => amount().map(Instruction::Deposit),
        1 => amount().map(Instruction::Withdraw),
        2 if rest.is_empty() => Some(Instruction::Close),
        _ => None,
    }
}

/// Bytes decode to nothing, or to the one instruction that encodes back to exactly them.
///
/// `fuzz`: coverage guidance finds each tag's exact length, which random bytes rarely hit.
#[gentzen::theorem(by = fuzz)]
fn decoding_is_canonical(bytes: Vec<u8>) -> bool {
    decode(&bytes).is_none_or(|instruction| encode(&instruction) == bytes)
}
