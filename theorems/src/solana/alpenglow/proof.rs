//! `Proof.lean`'s theorems, in its order: thresholds, stake accounting, quorums, uniqueness.
//! Sampled over random networks of one slot and 3 candidate blocks; evidence, not proof.

use gentzen::assume;

use super::votor::{
    Block, FAST_FINALIZATION_BP, MAX_BYZANTINE_BP, NOTARIZATION_BP, NodeVotes, meets_threshold,
    notarized, quorum, stake,
};

/// Two 60% quorums share at least 20% of stake; that it equals `MAX_BYZANTINE_BP` is the point.
const MIN_OVERLAP_BP: u64 = 2_000;

/// A fast-finalization quorum (≥ 80% of stake) is also a notarization quorum (≥ 60%).
#[gentzen::theorem(by = plausible)]
fn fast_implies_notar(stake: u64, total: u64) -> bool {
    assume(meets_threshold(stake, FAST_FINALIZATION_BP, total));
    meets_threshold(stake, NOTARIZATION_BP, total)
}

/// Stake that voted for `a` plus stake that voted for `b` is at most all stake plus the stake
/// that voted for both.
#[gentzen::theorem(by = plausible)]
fn stake_inclusion_exclusion(nodes: Vec<NodeVotes>, a: Block, b: Block) -> bool {
    stake(&nodes, |n| n.voted_for(a)) + stake(&nodes, |n| n.voted_for(b))
        <= stake(&nodes, |_| true) + stake(&nodes, |n| n.voted_for(a) && n.voted_for(b))
}

/// The stake that voted for a block is at most its honest part plus all Byzantine stake.
#[gentzen::theorem(by = plausible)]
fn stake_le_honest_plus_byzantine(nodes: Vec<NodeVotes>, a: Block) -> bool {
    stake(&nodes, |n| n.voted_for(a))
        <= stake(&nodes, |n| n.voted_for(a) && !n.node.byzantine)
            + stake(&nodes, |n| n.node.byzantine)
}

/// If some stake voted for a block, some node voted for it.
#[gentzen::theorem(by = plausible)]
fn positive_stake_has_node(nodes: Vec<NodeVotes>, a: Block) -> bool {
    assume(stake(&nodes, |n| n.voted_for(a)) > 0);
    nodes.iter().any(|n| n.voted_for(a))
}

/// If 60% voted for `a` and 60% voted for `b`, at least 20% voted for both.
#[gentzen::theorem(by = plausible, runs = 10_000)]
fn quorum_intersection(nodes: Vec<NodeVotes>, a: Block, b: Block) -> bool {
    assume(notarized(&nodes, a) && notarized(&nodes, b));
    quorum(&nodes, |n| n.voted_for(a) && n.voted_for(b), MIN_OVERLAP_BP)
}

/// With under 20% Byzantine stake, if 60% voted for `a` and 60% for `b`, an honest node voted
/// for both.
///
/// Few random networks meet the preconditions, hence the extra runs.
#[gentzen::theorem(by = plausible, runs = 100_000)]
fn honest_in_overlap(nodes: Vec<NodeVotes>, a: Block, b: Block) -> bool {
    assume(notarized(&nodes, a) && notarized(&nodes, b));
    assume(!quorum(&nodes, |n| n.node.byzantine, MAX_BYZANTINE_BP));
    nodes
        .iter()
        .any(|n| n.voted_for(a) && n.voted_for(b) && !n.node.byzantine)
}

/// At most one candidate block per slot is notarized, however under 20% Byzantine stake votes.
///
/// Honest nodes notar-vote for at most one candidate; Byzantine ones for any.
#[gentzen::theorem(by = plausible, runs = 100_000)]
fn notarization_is_unique(nodes: Vec<NodeVotes>) -> bool {
    assume(!quorum(&nodes, |n| n.node.byzantine, MAX_BYZANTINE_BP));
    assume(
        nodes
            .iter()
            .all(|n| n.node.byzantine || n.notar.iter().filter(|&&v| v).count() <= 1),
    );
    Block::ALL.iter().filter(|&&b| notarized(&nodes, b)).count() <= 1
}
