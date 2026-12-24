module

public import ProverX64V3Clmul.Execute.SegRun.Worker.Contract

/-!
# `walk::<Segment>` (x86-64): its pieces

`execute::walk::<segments::Segment>` (`execute.rs:938`), ingested as
`ProverX64V3Clmul.Execute.SegmentsSegment` (24 parts): 11679 assembly lines, 965 blocks
(`.LBB520_*`), frame six pushes and 2744 bytes. Its contract is `SegWalkSpec`
(`Execute/SegRun/Worker/Contract.lean`). rustc inlines all of `impl Machine for Segment`
(`segments.rs:629`) except `Segment::over`, `Segment::spread` and `Segment::link`, and every hint's
and opcode's handler, so the function splits at the interpreter loop's dispatches into
callee-sized pieces; a label's directive index (`ProverX64V3Clmul.Execute.SegmentsSegment.code`, 11042 directives) follows it in parentheses. Each piece runs from its handler's entry to one of three exits: the loop's
continuation (the hint loop's `.LBB520_30` (250), or the back edge `.LBB520_1545` (9534) after an opcode), the
error exit (`.LBB520_1550` (9593), `.LBB520_1552` (9608) and their kin, which write the `ExecError` to the
result), or a stop entry. A piece's contract is the model's step on `SegMem` (`segInterp`'s
`walkStepM`): `SegMem.gNote`, `put`, `read`, `bump`, `derefCell`, `row`, ... on the segment's bytes
(`SegAt`), with the walk's locals (pc, fp, `next_free`, steps, the streams, the counts and the
rows, taken out of the run at the entry) in its frame.

## The loop (`execute.rs:960-1000`), shared

| piece | blocks | asm instr. | what |
|---|---|---|---|
| head | entry to `.LBB520_22` (200) (14 blocks) | 252 | prologue, the run's locals taken (`take`), the halt test (`pc ≥ ending_pc`), the stop test (`plan.at[pc]`, `Stop::At`), the step limit and `abandoned`, the hint list's start |
| hint loop | `.LBB520_27` (232) to `.LBB520_31` (256) | 30 | next hint; jump table `.LJTI520_0` (16 entries, `RHint`'s order) |
| opcode dispatch | `.LBB520_806` (4470) | 40 | `bytecode_count[pc] += 1`, the decoded op (48 bytes), jump table `.LJTI520_1` (6 entries: `Xor`, `Mul` share one) |
| exit | from `.LBB520_1` (123), `.LBB520_3` (128) (39 blocks) | 277 | `break`: the locals back into the run, `drop::<RowSet>` of the placeholder, return `Ok(stopped)` |
| error exit and frees | `.LBB520_1550` (9593)... (28 blocks shared by all) | 146 | the `ExecError` into the result, the taken locals freed (`free` ×15) |
| unwinding | 119 blocks no normal path reaches | 642 | landing pads (`drop::<RowSet>`, `drop::<Drain<(u8, u32)>>`, `_Unwind_Resume`): outside `SpecOrStop`'s paths |

## The handlers

Blocks and instructions are those only this handler reaches. Calls are every call it reaches
(shared error paths included), but `free` and the stop entries.

| handler | entry | blocks | instr. | callees |
|---|---|---|---|---|
| `FrameAddress` (`g_note`) | `.LBB520_32` (269) | 3 | 41 | `ExecError::new` (cell past `MAX_CELLS`), `HashMap<u64,u32>::insert` (the cache) |
| `Alloc` | `.LBB520_76` (507) | 1 (+19 shared with the other `Alloc*`) | 4 (+179) | `Segment::over`, `Segment::spread`, `grow_one<Event>`, `HashMap<u64,u32>::insert`, `ExecError::new` |
| `AllocFrames` | `.LBB520_125` (760) | 23 | 263 | as `Alloc`, `GPow::find` |
| `AllocDyn` | `.LBB520_87` (557) | 22 | 247 | as `Alloc`, `GPow::find` |
| `AllocArm` | `.LBB520_52` (384) | 22 | 248 | as `Alloc`, `GPow::find` |
| `CellAddress` | `.LBB520_132` (803) | 11 | 130 | `Segment::over`, `Segment::spread`, `grow_one<Event>`, `ExecError::new` |
| `WitnessStack` | `.LBB520_146` (886) | 16 | 146 | `Stream::pop`, `Segment::over`, `Segment::spread`, `grow_one<Event>`, `ExecError::new` |
| `WitnessHeap` | `.LBB520_92` (582) | 18 | 183 | `Stream::pop`, `heap_base::<Segment>`, `Segment::over`, `Segment::spread`, `grow_one<Event>` |
| `Log2Ceil` | `.LBB520_180` (1076) | 32 | 325 | `heap_base::<Segment>`, `Segment::over` ×2, `Segment::spread`, `grow_one<Event>` |
| `BitDecompose` | `.LBB520_68` (467) | 28 | 259 | `heap_base::<Segment>`, `Segment::over` ×2, `Segment::spread`, `grow_one<Event>` |
| `BitDecomposeExp` | `.LBB520_173` (1039) | 30 | 285 | `bounded_dlog`, `heap_base::<Segment>`, `Segment::over` ×2, `Segment::spread` |
| `DigitDecomposeExp` | `.LBB520_45` (347) | 49 | 475 | `bounded_dlog` ×2, `heap_base::<Segment>`, `Segment::over` ×3, `Segment::spread` |
| `WindowsExp` | `.LBB520_60` (423) | 35 | 338 | `heap_base::<Segment>`, `Segment::over` ×2, `Segment::spread` |
| `FieldLimbs` | `.LBB520_138` (843) | 46 | 407 | `Segment::over` ×4, `Segment::spread` ×3, `grow_one<Event>` ×4 |
| `Inverse` | `.LBB520_38` (310) | 20 | 311 | `F64::inv`, `Segment::over` ×2, `Segment::spread` |
| `Print` | `.LBB520_77` (512) | 26 | 297 | `bounded_dlog`, `eprint` ×5, `pretty_integer<u64>`, `pretty_integer<u128>`, `Segment::over` ×2 |
| `Xor`, `Mul` | `.LBB520_809` (4510) | 114 | 1335 | `Segment::over` ×12, `Segment::spread` ×2, `F64::inv`, `grow_one` of `Event`, `Fixup`, `(u8, u32)`, `Vec<Xrow>` and the rows' chunks, `malloc` |
| `Set` | `.LBB520_838` (4650) | 25 | 263 | `Segment::over` ×2, `Segment::spread`, `grow_one` of `Event`, `Fixup`, `(u8, u32)`, `Srow`, chunks, `malloc` |
| `Deref` | `.LBB520_829` (4602) | 111 | 1164 | `Segment::over` ×10, `Segment::spread` ×3, `Segment::link`, `GPow::find` ×2, `HashMap<u64,u32>::insert` ×4, `grow_one` ×4 kinds, `malloc` |
| `Jump` | `.LBB520_855` (4782) | 37 | 423 | `walk::<Segment>::{closure#17}` ×3, `GPow::find` ×2, `HashMap<u64,u32>::insert` ×2, `grow_one` of `Drow`, `Fixup`, chunks, `malloc` |
| `Keccak` | `.LBB520_845` (4689) | 103 | 1713 | `keccak_input`, `place_value`, `walk::<Mem>::{closure#20}`, `GenericShunt::next` (`{closure#22}`) ×2, `Segment::over` ×7, `Segment::spread` ×2, `reserve_and_handle`, `Vec<Vec<Krow>>::push_mut`, `grow_one` of `Lanes`, `Krow`, `Event`, `Fixup`, `(u8, u32)`, `malloc` ×3 |

The four largest (`Xor`/`Mul`, `Deref`, `Keccak`, `DigitDecomposeExp`) split further at their
inlined machine calls: each operand's access (`read`/`put`/`bump`, one `Segment::slot` and
`Segment::over`, the pending count's push), the back-solve (`F64::inv`), the row's push.

## The callees and their contracts

| callee | contract |
|---|---|
| `Segment::over`, `Segment::spread`, `Segment::link` | none (lane B, this split) |
| `HashMap<u64, u32>::insert` (the cache) | GPowInit, `prover-fv/b-hashbrown` (`ProverAsm/Runtime/HashTable.lean`, in progress) |
| `GPow::find`, `bounded_dlog`, `TABLE`'s `Once` | `prover-fv/b-hints` / `b-gpow` (`FindSpec`, `DlogSpec`, `TableInitSpec`); CpuHints2, GPowFns |
| `heap_base::<Segment>` | none; `heap_base::<Mem>` is ExecOnce2's (not started): both inline `GPow::log_below` |
| `Stream::pop` | ExecOnce2, `prover-fv/b-execonce` (`Execute/Pop.lean`, `pop_spec`, success path) |
| `walk::<Mem>::{closure#20}`, `GenericShunt::next` (`{closure#22}`) | ExecOnce2 (`Execute/WalkNext.lean`, `next_spec`; `{closure#20}` none) |
| `walk::<Segment>::{closure#17}` | none |
| `F64::inv` | `Field/Inv/Contract.lean` |
| `keccak_input`, `place_value` (`isa::keccak`) | none |
| `grow_one` (`RawVec`), `reserve_and_handle` | `GrowOneSpecFor` / `ReserveSpecFor` per element type |
| `Vec<Vec<Krow>>::push_mut` | none |
| `ExecError::new`, `eprint`, `pretty_integer` | error and `Print` paths: `ExecError::new` needs a contract for the error exit; `Print` writes to stderr (a runtime contract, none yet) |
| `malloc`, `free` | Statement `Runtime/Alloc.lean` |

The smallest pieces, in order: `FrameAddress` (a cache insert after `g_note`'s table product,
or `abandoned`), `Alloc`'s entry and the shared allocation path, `CellAddress`, `Set`.
-/
