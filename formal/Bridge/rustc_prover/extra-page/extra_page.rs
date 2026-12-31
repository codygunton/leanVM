//! Does the extra page of a segmented run change a proof? `run.sh` builds and runs it.
//!
//! `extra_page prove <threads> <out dir>`: proves each program at rates 1..=4 and writes `<out>/<program>-r<rate>.bin`.
//! `threads` 0 is the default pool. `extra_page verify <dir>` only verifies the files in `<dir>`.
//! The loop is that of `lean_vm_core`'s `cpu/segments/tests.rs` (`plain(frame0, benign, heap = false)`).

use dispatch::{__tiers_here, __with_tier, TieredProver};
use isa::{CompiledProgram, DerefMode, Op, Program, RHint, g_pow};
use std::collections::HashMap;
use verifier::E;

const PAGE: usize = 65536;
const STRIDE: usize = 64;
const ITERATIONS: usize = 40;
const MARKER: u32 = 8;
const EXTRA: u32 = 40;

type Witness = Vec<(String, Vec<Vec<E>>)>;

fn word(v: u64) -> E {
    E::new(v, 0, 0)
}
fn address(i: usize) -> E {
    word(g_pow(i as u32))
}
fn set(o: usize, k: E) -> Op {
    Op::Set { o: o as u32, k }
}
fn deref(o1: u32, o3: u32) -> Op {
    Op::Deref { o1, o2: 0, o3, mode: DerefMode::Cell }
}

/// The loop, with a main frame of exactly `main_frame` cells: the run uses no cell past it.
fn program(main_frame: usize) -> (Program, Witness) {
    let frame0 = main_frame - (ITERATIONS + 2) * STRIDE;
    let mut code = vec![set(7, E::new(0, 0, 0)); 64];
    code[0] = set(frame0, word(7));
    code[1] = set(2, word(1));
    code[2] = set(3, address(MARKER as usize));
    code[3] = set(4, address(frame0));
    code[4] = set(310, word(7));
    code[5] = set(311, word(9));
    code[6] = set(312, word(7));
    code[7] = Op::Jump { oc: 2, od: 3, of: 4 };
    let mut body = vec![
        set(4, word(7)),
        set(5, word(1)),
        Op::Mul { a: STRIDE as u32, b: 5, c: 4 },
        deref(1, 0),
    ];
    body.extend((0..4).map(|k| deref(8 + k, 24 + k)));
    body.extend([set(33, address(EXTRA as usize)), Op::Jump { oc: 34, od: 33, of: 35 }]);
    let back = MARKER as usize + body.len();
    body.extend([set(6, address(MARKER as usize)), Op::Jump { oc: 3, od: 6, of: 2 }]);
    body.extend([
        set(7, address(63)),
        set(30, address(5000)),
        deref(30, 31),
        Op::Jump { oc: 5, od: 7, of: 5 },
    ]);
    code[MARKER as usize..][..body.len()].copy_from_slice(&body);
    code[EXTRA as usize] = set(36, address(back));
    code[EXTRA as usize + 1] = Op::Jump { oc: 5, od: 36, of: 35 };
    let stack = |name: &str, base, len| RHint::WitnessStack { name: name.into(), base, len };
    let write = |q: u32| RHint::WitnessHeap { name: format!("v{q}"), ptr: 16 + q, lo: 0, len: 1 };
    let hints = HashMap::from([
        (MARKER, vec![stack("loop", 1, 3), stack("ptrs", 8, 4), stack("wptrs", 16, 3), stack("extra", 34, 2)]),
        (EXTRA, vec![stack("pad", 37, 1)]),
        (12, vec![write(0)]),
        (14, vec![write(1)]),
        (15, vec![write(2)]),
    ]);
    let program = Program::from(CompiledProgram {
        prog: code,
        hints,
        main_frame: main_frame as u32,
        fn_ranges: Vec::new(),
        src_lines: Vec::new(),
    });
    let mut streams: Witness = ["loop", "ptrs", "wptrs", "v0", "v1", "v2", "extra", "pad"]
        .map(|s| (s.to_string(), Vec::new()))
        .into();
    for i in 0..ITERATIONS {
        let more = word(u64::from(i + 1 < ITERATIONS));
        streams[0].1.push(vec![address(1000 + i), address(frame0 + (i + 1) * STRIDE), more]);
        streams[1].1.push((0..4).map(|k| address(2000 + 16 * i + k)).collect());
        streams[2].1.push((0..3).map(|k| address(2008 + 16 * i + k)).collect());
        for q in 0..3 {
            streams[3 + q].1.push(vec![word(7)]);
        }
        streams[6].1.push(vec![word(0), address(frame0 + i * STRIDE)]);
    }
    (program, streams)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let programs = [
        ("control", 2 * PAGE - STRIDE), // no extra page in either run
        ("pages-cex", 2 * PAGE),        // 2 serial, 3 in segments
        ("three", 3 * PAGE),            // 3 serial, 4 in segments: the extra page lies inside the announced image
        ("four", 4 * PAGE),             // 4 serial, 5 in segments: counted, it would double the image
    ];
    let proving = args[1] == "prove";
    let dir = std::path::Path::new(&args[if proving { 3 } else { 2 }]);
    if proving {
        TieredProver::set_num_threads(args[2].parse().unwrap());
        TieredProver::init();
        std::fs::create_dir_all(dir).unwrap();
    }
    for (name, main_frame) in programs {
        let (program, witness) = program(main_frame);
        for rate in 1..=4 {
            let mut proved = Vec::new();
            if proving {
                for tier in __tiers_here() {
                    eprintln!("RUN {name} rate {rate} tier {tier:?}");
                    let (proof, _) =
                        __with_tier(tier, || TieredProver::prove(&program, &witness, [word(0); 2], rate)).unwrap();
                    let file = dir.join(format!("{name}-r{rate}-{tier:?}.bin"));
                    std::fs::write(&file, proof).unwrap();
                    proved.push(file);
                }
            } else {
                let prefix = format!("{name}-r{rate}-");
                proved.extend(std::fs::read_dir(dir).unwrap().map(|f| f.unwrap().path()).filter(|f| {
                    f.file_name().unwrap().to_str().unwrap().starts_with(&prefix)
                }));
                assert!(!proved.is_empty());
            }
            for file in proved {
                let mut proof = std::fs::read(&file).unwrap();
                let ok = verifier::verify_execution(program.bytecode(), &[0; 32], &proof).is_ok();
                let n = proof.len();
                proof[n / 2] ^= 1;
                let bad = verifier::verify_execution(program.bytecode(), &[0; 32], &proof).is_err();
                println!("{} bytes {n} verified {ok} flipped-byte-refused {bad}", file.display());
            }
        }
    }
}
