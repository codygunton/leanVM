//! A node's loop: each interval aggregates the same raw leanSPHINCS signatures and the previous interval's proof, its
//! one child, so the claims stay the same from one interval to the next.

use aggregation::{AggregateClaims, AggregateProof, OutputClaims, aggregate, signers_cache};
use isa::{Prover, pretty_f64};
use std::hash::{DefaultHasher, Hash, Hasher};
use std::time::{Duration, Instant};

/// Intervals before the loop is steady: the leaf, then the first node, whose child is a leaf.
const UNSTEADY: usize = 2;

/// Run the loop `repeat` times, `intervals` intervals of `n` signatures each, and print each interval's time from the
/// end of the one before, its proof's hash, and the steady interval, its mean over intervals `UNSTEADY..`.
pub fn run_node_loop<P: Prover>(n: usize, intervals: usize, log_inv_rate: usize, repeat: usize, cooldown: u64) {
    assert!(
        n > 0 && intervals > UNSTEADY,
        "a loop needs signatures and more than {UNSTEADY} intervals"
    );
    let raw = signers_cache::get_lean_sphincs_signers::<P>(n);
    for pass in 0..repeat {
        std::thread::sleep(Duration::from_secs(cooldown));
        let start = Instant::now();
        let mut ends = Vec::with_capacity(intervals);
        let mut proofs = Vec::with_capacity(intervals);
        let mut previous: Option<(AggregateClaims, AggregateProof)> = None;
        for _ in 0..intervals {
            let children: Vec<_> = previous.take().into_iter().collect();
            let (claims, proof, _) =
                aggregate::<P>(&children, vec![], raw.clone(), None, OutputClaims::All, log_inv_rate)
                    .expect("the interval aggregates");
            ends.push(start.elapsed().as_secs_f64());
            proofs.push(proof.to_bytes());
            previous = Some((claims, proof));
        }
        report(pass, n, &ends, &proofs);
    }
}

/// Print one pass of the loop.
fn report(pass: usize, n: usize, ends: &[f64], proofs: &[Vec<u8>]) {
    println!("\nnode loop pass {pass}, {n} leanSPHINCS signatures an interval");
    let mut last = 0.0;
    for (k, (&end, proof)) in ends.iter().zip(proofs).enumerate() {
        let mut hasher = DefaultHasher::new();
        proof.hash(&mut hasher);
        println!(
            "  interval {k}: {} ms, proof {:016x}",
            pretty_f64((end - last) * 1000.0),
            hasher.finish()
        );
        last = end;
    }
    let steady = (ends[ends.len() - 1] - ends[UNSTEADY - 1]) / (ends.len() - UNSTEADY) as f64;
    println!(
        "  steady interval             : {} ms, {} node signatures/s, peak memory {} GiB",
        pretty_f64(steady * 1000.0),
        pretty_f64(n as f64 / steady),
        crate::report::peak_gib()
    );
}
