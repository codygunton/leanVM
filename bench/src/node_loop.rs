//! A node's loop: each interval aggregates the same raw leanSPHINCS signatures and the previous interval's proof, its
//! one child, so the claims stay the same from one interval to the next.

use aggregation::{AggregateClaims, AggregateProof, OutputClaims, aggregate, aggregate_after, signers_cache};
use isa::{Prover, pretty_f64};
use std::hash::{DefaultHasher, Hash, Hasher};
use std::sync::{Mutex, mpsc};
use std::time::{Duration, Instant};

/// Intervals before the loop is steady: the leaf, then the first node, whose child is a leaf.
const UNSTEADY: usize = 2;

type RawLeanSphincs = (
    lean_sphincs::LeanSphincsPublicKey,
    lean_sphincs::Message,
    lean_sphincs::LeanSphincsSignature,
);

/// Run the loop `repeat` times, `intervals` intervals of `n` signatures each, and print each interval's time from the
/// end of the one before, its proof's hash, and the steady interval, its mean over intervals `UNSTEADY..`. With
/// `overlap`, interval `k + 1` starts with `aggregate_after` once interval `k` has its child, so its run overlaps
/// interval `k`'s proving.
pub fn run_node_loop<P: Prover>(
    n: usize,
    intervals: usize,
    overlap: bool,
    log_inv_rate: usize,
    repeat: usize,
    cooldown: u64,
) {
    assert!(
        n > 0 && intervals > UNSTEADY,
        "a loop needs signatures and more than {UNSTEADY} intervals"
    );
    let raw = signers_cache::get_lean_sphincs_signers::<P>(n);
    for pass in 0..repeat {
        std::thread::sleep(Duration::from_secs(cooldown));
        let (ends, proofs) = if overlap {
            overlapped::<P>(&raw, intervals, log_inv_rate)
        } else {
            sequential::<P>(&raw, intervals, log_inv_rate)
        };
        report(pass, n, overlap, &ends, &proofs);
    }
}

/// Each interval's end, in seconds from the loop's start, and its proof: one `aggregate` after the other.
fn sequential<P: Prover>(raw: &[RawLeanSphincs], intervals: usize, log_inv_rate: usize) -> (Vec<f64>, Vec<Vec<u8>>) {
    let start = Instant::now();
    let mut ends = Vec::with_capacity(intervals);
    let mut proofs = Vec::with_capacity(intervals);
    let mut previous: Option<(AggregateClaims, AggregateProof)> = None;
    for _ in 0..intervals {
        let children: Vec<_> = previous.take().into_iter().collect();
        let (claims, proof, _) = aggregate::<P>(&children, vec![], raw.to_vec(), None, OutputClaims::All, log_inv_rate)
            .expect("the interval aggregates");
        ends.push(start.elapsed().as_secs_f64());
        proofs.push(proof.to_bytes());
        previous = Some((claims, proof));
    }
    (ends, proofs)
}

/// [`sequential`]'s, with interval `k + 1`'s `aggregate_after` started once interval `k`'s call has its child.
fn overlapped<P: Prover>(raw: &[RawLeanSphincs], intervals: usize, log_inv_rate: usize) -> (Vec<f64>, Vec<Vec<u8>>) {
    // Every interval's claims: the raw signatures', sorted, each once.
    let mut lean_sphincs: Vec<_> = raw.iter().map(|(pk, message, _)| (*pk, *message)).collect();
    lean_sphincs.sort();
    lean_sphincs.dedup();
    let claims = AggregateClaims {
        lean_xmss: Vec::new(),
        lean_sphincs,
        da_commitment: None,
    };
    let start = Instant::now();
    let done = Mutex::new(vec![(0.0, Vec::new()); intervals]);
    let record = |k: usize, (claims, proof, _)| {
        done.lock().unwrap()[k] = (start.elapsed().as_secs_f64(), AggregateProof::to_bytes(&proof));
        (claims, proof)
    };
    std::thread::scope(|scope| {
        let (record, claims) = (&record, &claims);
        let mut proving = scope.spawn(move || {
            let leaf = aggregate::<P>(&[], vec![], raw.to_vec(), None, OutputClaims::All, log_inv_rate);
            record(0, leaf.expect("the leaf aggregates"))
        });
        let (asked, ask) = mpsc::channel();
        for k in 1..intervals {
            let (child, asked) = (proving, asked.clone());
            proving = scope.spawn(move || {
                let previous = move || {
                    let child = child.join().expect("the interval before proves");
                    asked.send(()).expect("the loop waits for the ask");
                    Ok(child)
                };
                let node = aggregate_after::<P>(
                    claims,
                    previous,
                    vec![],
                    raw.to_vec(),
                    None,
                    OutputClaims::All,
                    log_inv_rate,
                );
                record(k, node.expect("the interval aggregates"))
            });
            ask.recv().expect("the interval asks for its child");
        }
        proving.join().expect("the last interval proves");
    });
    done.into_inner().unwrap().into_iter().unzip()
}

/// Print one pass of the loop.
fn report(pass: usize, n: usize, overlap: bool, ends: &[f64], proofs: &[Vec<u8>]) {
    let mode = if overlap { "overlapped" } else { "sequential" };
    println!("\nnode loop pass {pass}, {mode}, {n} leanSPHINCS signatures an interval");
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
