//! One leaf proof's verify: its heap allocations, bytes and peak, and its time.
//!
//! `cargo run --release -p leanvm-bench --example verify_allocs -- <proof file> [leanXMSS count] [repeats]`
//!
//! The file holds the claims' length, the claims, then the proof. A missing file is first written with a leaf of
//! that many leanXMSS signatures at rate 1/4, so that two builds can verify the same bytes.

use aggregation::{AggregateClaims, AggregateProof, OutputClaims, aggregate, signers_cache};
use experimental_dispatch::ExperimentalProver;
use std::alloc::{GlobalAlloc, Layout};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::time::Instant;

struct Counting;

static ALLOCS: AtomicUsize = AtomicUsize::new(0);
static REALLOCS: AtomicUsize = AtomicUsize::new(0);
static BYTES: AtomicUsize = AtomicUsize::new(0);
static LIVE: AtomicUsize = AtomicUsize::new(0);
static PEAK: AtomicUsize = AtomicUsize::new(0);

fn grow(by: usize) {
    let live = LIVE.fetch_add(by, Relaxed) + by;
    PEAK.fetch_max(live, Relaxed);
}

// SAFETY: every call is forwarded to jemalloc unchanged; the counters only observe.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        ALLOCS.fetch_add(1, Relaxed);
        BYTES.fetch_add(layout.size(), Relaxed);
        grow(layout.size());
        // SAFETY: the caller's contract, passed on.
        unsafe { allocator::Jemalloc.alloc(layout) }
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        ALLOCS.fetch_add(1, Relaxed);
        BYTES.fetch_add(layout.size(), Relaxed);
        grow(layout.size());
        // SAFETY: the caller's contract, passed on.
        unsafe { allocator::Jemalloc.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        LIVE.fetch_sub(layout.size(), Relaxed);
        // SAFETY: the caller's contract, passed on.
        unsafe { allocator::Jemalloc.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        REALLOCS.fetch_add(1, Relaxed);
        BYTES.fetch_add(new_size.saturating_sub(layout.size()), Relaxed);
        if new_size >= layout.size() {
            grow(new_size - layout.size());
        } else {
            LIVE.fetch_sub(layout.size() - new_size, Relaxed);
        }
        // SAFETY: the caller's contract, passed on.
        unsafe { allocator::Jemalloc.realloc(ptr, layout, new_size) }
    }
}

#[global_allocator]
static GLOBAL: Counting = Counting;

fn main() {
    let mut args = std::env::args().skip(1);
    let path = args.next().expect("a proof file");
    let n: usize = args.next().map_or(900, |n| n.parse().expect("a leanXMSS count"));
    let repeats: usize = args.next().map_or(200, |n| n.parse().expect("a repeat count"));

    if std::fs::metadata(&path).is_err() {
        let signers = signers_cache::get_signers::<ExperimentalProver>(n);
        let (claims, proof, _) =
            aggregate::<ExperimentalProver>(&[], signers, vec![], None, OutputClaims::All, 2).expect("leaf aggregates");
        let claims = claims.to_bytes();
        let bytes = [&(claims.len() as u64).to_le_bytes()[..], &claims, &proof.to_bytes()].concat();
        std::fs::write(&path, bytes).expect("the proof is written");
    }
    let bytes = std::fs::read(&path).expect("the proof is read");
    let (len, rest) = bytes.split_first_chunk().expect("a length");
    let (claims, proof) = rest.split_at(u64::from_le_bytes(*len) as usize);
    let claims = AggregateClaims::from_bytes(claims).expect("claims");
    let proof = AggregateProof::from_bytes(proof).expect("a proof");

    assert!(proof.verify(&claims), "the proof verifies");
    let (allocs, reallocs, bytes, live) = (
        ALLOCS.load(Relaxed),
        REALLOCS.load(Relaxed),
        BYTES.load(Relaxed),
        LIVE.load(Relaxed),
    );
    PEAK.store(live, Relaxed);
    assert!(proof.verify(&claims), "the proof verifies");
    println!("allocations per verify: {}", ALLOCS.load(Relaxed) - allocs);
    println!("reallocations per verify: {}", REALLOCS.load(Relaxed) - reallocs);
    println!("bytes allocated per verify: {}", BYTES.load(Relaxed) - bytes);
    println!("heap peak per verify: {}", PEAK.load(Relaxed) - live);

    let mut times: Vec<f64> = (0..repeats)
        .map(|_| {
            let started = Instant::now();
            assert!(proof.verify(&claims), "the proof verifies");
            started.elapsed().as_secs_f64() * 1e3
        })
        .collect();
    times.sort_by(f64::total_cmp);
    println!(
        "verify ms over {repeats}: min {:.3}, median {:.3}, p90 {:.3}",
        times[0],
        times[repeats / 2],
        times[repeats * 9 / 10]
    );
}
