//! Throwaway micro-benchmark: verify one fixed proof (the verifier tests' fixture) many times, counting heap
//! allocations per verify and timing it. `cargo run --release -p stable_lean_vm_core --example verify_bench -- [iters]`

extern crate stable_lean_vm_core as lean_vm_core;

#[allow(dead_code)]
#[path = "../tests/verifiers/fixture.rs"]
mod fixture;

use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
use std::time::Instant;

struct Counting;
static ALLOCS: AtomicU64 = AtomicU64::new(0);
static BYTES: AtomicU64 = AtomicU64::new(0);

// SAFETY: forwards to `System`, only counting.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        ALLOCS.fetch_add(1, Relaxed);
        BYTES.fetch_add(layout.size() as u64, Relaxed);
        unsafe { System.alloc(layout) }
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        unsafe { System.dealloc(ptr, layout) }
    }
    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        ALLOCS.fetch_add(1, Relaxed);
        BYTES.fetch_add(new_size as u64, Relaxed);
        unsafe { System.realloc(ptr, layout, new_size) }
    }
}

#[global_allocator]
static GLOBAL: Counting = Counting;

fn main() {
    let iters: u64 = std::env::args().nth(1).map_or(200, |s| s.parse().unwrap());
    let f = fixture::fixture();
    let verify = || verifier::verify_execution(f.program.bytecode(), &f.public_input_bytes, &f.proof).unwrap();
    let count = |run: &dyn Fn()| {
        let (a, b) = (ALLOCS.load(Relaxed), BYTES.load(Relaxed));
        run();
        (ALLOCS.load(Relaxed) - a, BYTES.load(Relaxed) - b)
    };
    let (first_allocs, first_bytes) = count(&|| {
        verify();
    });
    let (allocs, bytes) = count(&|| {
        verify();
    });
    println!("proof bytes: {}", f.proof.len());
    println!("first verify: {first_allocs} allocations, {first_bytes} bytes");
    println!("steady verify: {allocs} allocations, {bytes} bytes");
    let start = Instant::now();
    for _ in 0..iters {
        std::hint::black_box(verify());
    }
    let per = start.elapsed() / iters as u32;
    println!("verify time: {per:?} per verify (mean of {iters})");
}
