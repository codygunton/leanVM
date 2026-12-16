//! Measurement only (salvage of PRs #700/#701), over jemalloc as the CLI: `verifier::Bytecode::new` and `Bytecode::evaluate` on the
//! aggregation guest's stacked bytecode.
//!
//! `bytecode_micro dump <file>` writes the guest's stacked bytecode (compiles the guest).
//! `bytecode_micro run <file> [points] [new_calls]` reads it, then times the first `Bytecode::new` of the process with
//! its allocations, `new_calls` more calls, and `evaluate` at `points` fixed pseudo-random points.

use allocator::Jemalloc;
use std::alloc::{GlobalAlloc, Layout};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::time::{Duration, Instant};
use verifier::{Bytecode, E};

struct Counting;
static ALLOCS: AtomicUsize = AtomicUsize::new(0);
static BYTES: AtomicUsize = AtomicUsize::new(0);
static LIVE: AtomicUsize = AtomicUsize::new(0);
static PEAK: AtomicUsize = AtomicUsize::new(0);

unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        ALLOCS.fetch_add(1, Relaxed);
        BYTES.fetch_add(layout.size(), Relaxed);
        let live = LIVE.fetch_add(layout.size(), Relaxed) + layout.size();
        PEAK.fetch_max(live, Relaxed);
        unsafe { Jemalloc.alloc(layout) }
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        LIVE.fetch_sub(layout.size(), Relaxed);
        unsafe { Jemalloc.dealloc(ptr, layout) }
    }
    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        ALLOCS.fetch_add(1, Relaxed);
        BYTES.fetch_add(new_size, Relaxed);
        let live = LIVE.fetch_add(new_size, Relaxed) + new_size;
        PEAK.fetch_max(live, Relaxed);
        LIVE.fetch_sub(layout.size(), Relaxed);
        unsafe { Jemalloc.realloc(ptr, layout, new_size) }
    }
}

#[global_allocator]
static GLOBAL: Counting = Counting;

fn median(mut times: Vec<Duration>) -> Duration {
    times.sort();
    times[times.len() / 2]
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    match args.get(1).map(String::as_str) {
        Some("dump") => {
            let table = aggregation::unified_guest().stacked_bytecode();
            let bytes: Vec<u8> = table.iter().flat_map(|word| word.to_le_bytes()).collect();
            std::fs::write(&args[2], bytes).expect("write");
            println!("wrote {} words", table.len());
        }
        Some("run") => {
            let bytes = std::fs::read(&args[2]).expect("read");
            let points: usize = args.get(3).map_or(500, |s| s.parse().expect("points"));
            let new_calls: usize = args.get(4).map_or(7, |s| s.parse().expect("new_calls"));
            let table: Vec<u64> = bytes
                .as_chunks::<8>()
                .0
                .iter()
                .map(|word| u64::from_le_bytes(*word))
                .collect();
            let variables = table.len().trailing_zeros() as usize;
            // Position loads per evaluate, counted from the table: every nonzero word (main), or with each block's most
            // frequent word replaced by its zeros when it has more positions than the block has zeros (#700).
            let (mut listed, mut complemented, mut blocks_complemented, mut distinct) =
                (0usize, 0usize, 0usize, 0usize);
            for block in table.chunks(1 << 14.min(variables)) {
                let mut counts = std::collections::HashMap::<u64, usize>::new();
                for &word in block.iter().filter(|&&word| word != 0) {
                    *counts.entry(word).or_default() += 1;
                }
                let nonzero: usize = counts.values().sum();
                let (top, zeros) = (counts.values().copied().max().unwrap_or(0), block.len() - nonzero);
                listed += nonzero;
                distinct += counts.len();
                if top > zeros {
                    complemented += nonzero - top + zeros;
                    blocks_complemented += 1;
                } else {
                    complemented += nonzero;
                }
            }
            println!(
                "position loads per evaluate (counted from the table): main {listed}, complemented {complemented} ({blocks_complemented} blocks complemented); distinct nonzero values over all blocks {distinct}"
            );

            let (allocs, bytes0) = (ALLOCS.load(Relaxed), BYTES.load(Relaxed));
            let live0 = LIVE.load(Relaxed);
            PEAK.store(live0, Relaxed);
            let start = Instant::now();
            let bytecode = Bytecode::new(&table).expect("a program");
            let first = start.elapsed();
            println!(
                "new first call: {:.3} ms, allocations {}, bytes allocated {}, transient peak {} B, retained {} B",
                first.as_secs_f64() * 1e3,
                ALLOCS.load(Relaxed) - allocs,
                BYTES.load(Relaxed) - bytes0,
                PEAK.load(Relaxed) - live0,
                LIVE.load(Relaxed) - live0,
            );
            let times: Vec<Duration> = (0..new_calls)
                .map(|_| {
                    let start = Instant::now();
                    std::hint::black_box(Bytecode::new(std::hint::black_box(&table)).expect("a program"));
                    start.elapsed()
                })
                .collect();
            if new_calls > 0 {
                println!("new median of {new_calls}: {:.3} ms", median(times).as_secs_f64() * 1e3);
            }

            let mut state = 0x9E37_79B9_7F4A_7C15u64;
            let mut next = move || {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                state
            };
            // Warm the caches and the eq tables' pages once.
            let point: Vec<E> = (0..variables).map(|_| E::new(1, 2, 3)).collect();
            std::hint::black_box(bytecode.evaluate(&point).expect("a point"));
            let mut checksum = E::ZERO;
            let times: Vec<Duration> = (0..points)
                .map(|_| {
                    let point: Vec<E> = (0..variables).map(|_| E::new(next(), next(), next())).collect();
                    let start = Instant::now();
                    let value = std::hint::black_box(&bytecode).evaluate(&point).expect("a point");
                    let time = start.elapsed();
                    checksum += value;
                    time
                })
                .collect();
            if points == 0 {
                return;
            }
            let min = *times.iter().min().expect("a point");
            println!(
                "evaluate over {points} points ({} words): median {:.1} us, min {:.1} us, checksum {:?}",
                table.len(),
                median(times).as_secs_f64() * 1e6,
                min.as_secs_f64() * 1e6,
                checksum
            );
        }
        _ => panic!("usage: bytecode_micro dump <file> | run <file> [points] [new_calls]"),
    }
}
