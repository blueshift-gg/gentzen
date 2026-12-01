//! Votor's stake thresholds and one slot's notar votes.

pub const BP_DENOM: u64 = 10_000;
pub const MAX_BYZANTINE_BP: u64 = 2_000;
pub const FAST_FINALIZATION_BP: u64 = 8_000;
pub const NOTARIZATION_BP: u64 = 6_000;

/// Whether `stake` is at least `bp` basis points of `total` (exact, no division).
pub fn meets_threshold(stake: u64, bp: u64, total: u64) -> bool {
    stake as u128 * BP_DENOM as u128 >= bp as u128 * total as u128
}

/// `u32` stake keeps the sum of a network's stakes in `u64`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, gentzen::Arbitrary)]
pub struct Node {
    pub stake: u32,
    pub byzantine: bool,
}

/// Candidate blocks for one slot; a leader may propose several (Lean's `BlockId`).
#[derive(Clone, Copy, PartialEq, Eq, Debug, gentzen::Arbitrary)]
pub enum Block {
    B1,
    B2,
    B3,
}

impl Block {
    pub const ALL: [Block; 3] = [Block::B1, Block::B2, Block::B3];
}

/// A node and, per candidate block, whether it notar-voted for it in one slot.
/// An array, not a set: the random generator discards sets that collapse duplicates.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, gentzen::Arbitrary)]
pub struct NodeVotes {
    pub node: Node,
    pub notar: [bool; Block::ALL.len()],
}

impl NodeVotes {
    pub fn voted_for(&self, block: Block) -> bool {
        self.notar[block as usize]
    }
}

/// Stake of the nodes `keep` selects, each counted once however many votes it cast.
pub fn stake(nodes: &[NodeVotes], keep: impl Fn(&NodeVotes) -> bool) -> u64 {
    nodes
        .iter()
        .filter(|n| keep(n))
        .map(|n| u64::from(n.node.stake))
        .sum()
}

/// Whether the nodes `keep` selects hold at least `bp` basis points of all stake.
pub fn quorum(nodes: &[NodeVotes], keep: impl Fn(&NodeVotes) -> bool, bp: u64) -> bool {
    meets_threshold(stake(nodes, keep), bp, stake(nodes, |_| true))
}

/// `block` is notarized: the nodes that notar-voted for it hold ≥ 60% of stake.
pub fn notarized(nodes: &[NodeVotes], block: Block) -> bool {
    quorum(nodes, |n| n.voted_for(block), NOTARIZATION_BP)
}
