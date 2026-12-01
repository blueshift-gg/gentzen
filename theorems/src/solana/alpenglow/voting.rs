//! One slot's notar voting as a state machine: nodes vote one at a time, `decide` tries every
//! order. Proves for this one network what `proof.rs` samples across random ones.

use super::votor::{Block, FAST_FINALIZATION_BP, Node, NodeVotes, notarized, quorum};
use gentzen::{Spec, check};

/// Byzantine stake 19%, just under `MAX_BYZANTINE_BP`; honest 81%, just over fast finalization.
const NETWORK: [(u32, bool); 5] = [(30, false), (25, false), (26, false), (10, true), (9, true)];

fn every_vote() -> Vec<(usize, Block)> {
    (0..NETWORK.len())
        .flat_map(|node| Block::ALL.map(|block| (node, block)))
        .collect()
}

/// Honest nodes notar-vote once per slot; Byzantine ones vote for any blocks they like.
fn vote(nodes: &mut [NodeVotes], (at, block): (usize, Block)) -> Result<(), &'static str> {
    let n = &mut nodes[at];
    if n.voted_for(block) || (!n.node.byzantine && n.notar.contains(&true)) {
        return Err("already voted");
    }
    n.notar[block as usize] = true;
    Ok(())
}

fn notarized_blocks(nodes: &[NodeVotes]) -> impl Iterator<Item = Block> + '_ {
    Block::ALL.into_iter().filter(|&b| notarized(nodes, b))
}

/// However votes arrive, under 20% Byzantine stake at most one block is notarized, and a
/// notarization is never undone.
#[gentzen::theorem(by = decide)]
fn notarization_is_unique_in_every_order() -> Spec<Vec<NodeVotes>> {
    let start = NETWORK.map(|(stake, byzantine)| NodeVotes {
        node: Node { stake, byzantine },
        notar: [false; Block::ALL.len()],
    });
    check(start.to_vec())
        .action("vote", every_vote(), |s, v| vote(s, v))
        .theorem("at most one block notarized", |s| {
            notarized_blocks(s).count() <= 1
        })
        .step_theorem("notarization is permanent", |before, _, after| {
            notarized_blocks(before).all(|b| notarized(after, b))
        })
        // Guards the theorems above against a network where no quorum ever forms.
        .reachable("a block is fast-finalized", |_, _, after| {
            Block::ALL
                .iter()
                .any(|&b| quorum(after, |n| n.voted_for(b), FAST_FINALIZATION_BP))
        })
}
