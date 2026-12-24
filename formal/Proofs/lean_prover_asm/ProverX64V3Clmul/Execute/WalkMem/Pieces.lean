module

public import ProverX64V3Clmul.Execute.WalkMem.Contract

/-!
# `walk::<Mem>` (x86-64): its pieces

`execute::walk::<Mem>` (`execute.rs:938`), ingested as `ProverX64V3Clmul.Execute.ExecuteMem`
(19 parts, 8572 directives): 7847 instructions, 688 blocks (`.LBB484_*`, ingested as
`.LExecuteMem_*`). Its frame is six pushes and 2632 bytes. A label's directive index in
`ExecuteMem.code` follows it in parentheses. Its contract is `WalkMemSpec` (`WalkMem/Contract.lean`).

## Not `walk::<Segment>` relabelled

`walk::<Mem>` and `walk::<Segment>` (`SegWalk/Pieces.lean`) come from the same source, but rustc
inlines a different `impl Machine` into each. `Mem`'s `read`/`put`/`at` index its page table and
call `Mem::grow`, `Mem::spread` and `Mem::conflict`. `Segment`'s go through `Segment::over` and its
cache. The g-power table is `GPow::extend`, `GPow::log_miss`, `Index::insert` here and
`GPow::find`, a cache insert there. The bodies differ beyond labels (7847 instructions against
11042 directives), so `run_relabel` does not carry a handler's proof from one to the other. They
share:
- the model: both refine `Model.Execute.walkStepM` (`Machine.lean`), the `Mem` instance here, the
  `SegMem` one there;
- the loop's shape: the hint loop, the opcode dispatch, the back edge;
- the representations `SegRun.MemAt`, `RunAt`, `ErrAt`, `walkResBytes`.

## The loop (`execute.rs:960-1000`), shared

| piece | blocks | instr. | what |
|---|---|---|---|
| prologue | entry to `.LBB484_1` (126) | 125 | the run's locals taken (`take`: streams, bytecode counts, rows, profile), the stop's fields, the plan's slices |
| loop head | `.LBB484_1` (126), `_4`, `_5`, `_13`, `_16`, `_20` | 98 | the halt test (`pc ≥ ending_pc`), the stop test (`plan.at[pc]`, `Stop::First`/`At`), the step limit, `dbg_pc`, the profile, the hint list's start |
| hint loop | `.LBB484_26` (242), `_27` (249), `_28` (270) | 33 | next hint, `dbg_hint`; jump table `.LJTI484_0` (16 entries, `RHint`'s order); the four `Alloc*` share `.LBB484_28`, a second table `.LJTI484_1` |
| opcode dispatch | `.LBB484_544` (3251), `_545` (3262) | 56 | `gGrow(max(pc + 2, fp))` (`GPow::extend` at `.LBB484_970` (6632)), `bytecode_count[pc] += 1`, the decoded op (48 bytes), jump table `.LJTI484_2` (6 entries, `Xor` and `Mul` share one) |
| back edge | `.LBB484_693` (4141), `.LBB484_856` (5720) | — | `steps += 1`, to `.LBB484_1` |
| halt exit | `.LBB484_1037` (7061) (6 blocks) | 82 | `break false`: the locals back into the run, `drop::<RowSet>` of the placeholder, `Ok(false)`, `ret` at `.LBB484_1147` (7823) |
| stop exit | `.LBB484_1067` (7320), `.LBB484_1073` (7390) (8 blocks) | 86 | `break true`, as the halt exit |
| error exit and frees | `.LBB484_1029` (7008)… (30 blocks) | 157 | the `ExecError` into the result, the taken locals freed (`free` ×15) |
| head errors | `.LBB484_1158` (7943) step limit, `.LBB484_1165` (8009) halt outside main | — | `ExecError::new`, then the error exit |
| unwinding | 52 blocks no normal path reaches | 114 | landing pads, `_Unwind_Resume`: outside `SpecOrStop`'s paths |

## The handlers

`own` counts the blocks and instructions only this handler reaches. Calls are every call it
reaches, shared error paths included, except `free` and the stop entries (`panic_bounds_check`,
`handle_error`, `panic_fmt`, `capacity_overflow`). Every handler ends at the hint loop's
continuation `.LBB484_26`, at the back edge, or at the error exit.

| handler | entry | own blk | own instr. | callees |
|---|---|---|---|---|
| `FrameAddress` | `.LBB484_50` (374) | 6 | 83 | `Index::insert`, `GPow::extend`, `ExecError::new` |
| `AllocFrames` | `.LBB484_29` (278) | 12 | 154 | `ExecError::new` ×7, `Mem::grow` ×2, `GPow::extend` ×2, `GPow::log_miss`, `Mem::conflict`, `Mem::spread`, `Index::insert` |
| `Alloc` | `.LBB484_405` (2450) | 0 | 0 | the shared allocation path: `GPow::extend` ×2, `Mem::grow` ×2, `ExecError::new` ×2, `Mem::spread`, `Index::insert`, `Mem::conflict` |
| `AllocDyn` | `.LBB484_79` (517) | 11 | 141 | as `AllocFrames` (`ExecError::new` ×5) |
| `AllocArm` | `.LBB484_93` (597) | 11 | 139 | as `AllocFrames` (`ExecError::new` ×6) |
| `CellAddress` | `.LBB484_128` (779) | 11 | 140 | `ExecError::new` ×2, `Mem::conflict`, `Mem::spread`, `Mem::grow`, `GPow::extend` |
| `WitnessStack` | `.LBB484_154` (928) | 13 | 126 | `Stream::pop`, `ExecError::new` ×2, `Mem::grow`, `Mem::conflict`, `Mem::spread` |
| `WitnessHeap` | `.LBB484_100` (628) | 14 | 152 | `Stream::pop`, `heap_base::<Mem>`, `ExecError::new` ×4, `Mem::spread`, `Mem::conflict`, `Mem::grow` |
| `Log2Ceil` | `.LBB484_183` (1086) | 23 | 251 | `heap_base::<Mem>`, `ExecError::new` ×2, `Mem::grow`, `Mem::spread`, `Mem::conflict` |
| `BitDecompose` | `.LBB484_71` (484) | 18 | 182 | `heap_base::<Mem>`, `ExecError::new` ×2, `Mem::grow`, `Mem::conflict`, `Mem::spread` |
| `BitDecomposeExp` | `.LBB484_176` (1055) | 19 | 208 | `bounded_dlog`, `heap_base::<Mem>`, `ExecError::new` ×4, `Mem::spread`, `Mem::conflict`, `Mem::grow` |
| `DigitDecomposeExp` | `.LBB484_43` (343) | 29 | 340 | `bounded_dlog` ×2, `heap_base::<Mem>`, `ExecError::new` ×7, `Mem::grow`, `Mem::spread`, `Mem::conflict` |
| `WindowsExp` | `.LBB484_63` (446) | 24 | 256 | `heap_base::<Mem>`, `ExecError::new` ×2, `Mem::conflict`, `Mem::grow`, `Mem::spread` |
| `FieldLimbs` | `.LBB484_146` (893) | 31 | 321 | `Mem::grow` ×3, `Mem::spread` ×3, `Mem::conflict` ×3, `ExecError::new` ×2 |
| `Inverse` | `.LBB484_36` (312) | 11 | 243 | `F64::inv`, `ExecError::new` ×2, `Mem::conflict`, `Mem::spread`, `Mem::grow` |
| `Print` | `.LBB484_83` (534) | 9 | 150 | `eprint` ×5, `pretty_integer` ×4, `bounded_dlog`, `ExecError::new` |
| `Xor`, `Mul` | `.LBB484_548` (3290) | 47 | 761 | `Mem::grow` ×5, `grow_one<Vec<Drow>>`/`<Drow>` ×4, `ExecError::new` ×4, `malloc` ×2, `grow_one<u32>` ×2, `Mem::spread` ×2, `Mem::conflict` ×2, `F64::inv` |
| `Set` | `.LBB484_584` (3490) | 15 | 161 | `Mem::grow` ×2, `grow_one<Srow>`, `grow_one<Vec<Drow>>`, `Mem::conflict`, `Mem::spread`, `ExecError::new`, `malloc` |
| `Deref` | `.LBB484_567` (3387) | 84 | 950 | `Mem::grow` ×7, `Mem::conflict` ×4, `Mem::spread` ×4, `ExecError::new` ×4, `GPow::extend` ×2, `GPow::log_miss` ×2, `Index::insert` ×2, `grow_one<Vec<Drow>>`/`<Drow>` ×2, `Mem::link`, `grow_one<u32>`, `malloc` |
| `Jump` | `.LBB484_595` (3590) | 37 | 450 | `ExecError::new` ×8, `grow_one<u32>` ×3, `Mem::grow` ×3, `grow_one<Vec<Drow>>`/`<Drow>` ×2, `GPow::log_miss` ×2, `malloc` |
| `Keccak` | `.LBB484_586` (3497) | 90 | 1505 | `keccak_input`, `place_value`, `walk::<Mem>::{closure#20}`, `GenericShunt::next` (`{closure#22}`) ×2, `Mem::grow` ×5, `Mem::spread` ×2, `Mem::conflict` ×2, `ExecError::new` ×5, `malloc` ×3, `grow_one<u32>` ×2, `grow_one<Krow>`, `grow_one<Vec<Drow>>`, `reserve_and_handle` |

90 blocks (592 instructions) are shared between handlers: the `Alloc*` path, each machine call's
growth and conflict paths, the rows' pushes.

## The groups for B-E1…E5

About 1,300 own instructions each, the shared paths with the first group that reaches them:

| group | handlers | own instr. |
|---|---|---|
| B-E1 | `FrameAddress`, the `Alloc*` (and their shared path), `CellAddress`, `WitnessStack`, `WitnessHeap`, `Inverse`, `Print` | 1,328 |
| B-E2 | `Log2Ceil`, `BitDecompose`, `BitDecomposeExp`, `DigitDecomposeExp`, `WindowsExp`, `FieldLimbs` | 1,558 |
| B-E3 | `Xor`/`Mul`, `Set`, `Jump` | 1,372 |
| B-E4 | `Deref` | 950 |
| B-E5 | `Keccak` | 1,505 |

## The callees and their contracts

| callee | contract |
|---|---|
| `Mem::grow` | `Execute.Grow.grow_spec` (b-execonce), from `CallocSpec` and `GrowOneSpecFor` |
| `heap_base::<Mem>` | `Execute.HeapBase.heap_full_spec` (`HeapFullSpec`, every result), from `Hints.LogMissSpec` |
| `Stream::pop` | `Execute.Pop.pop_spec` (b-execonce, success path) |
| `GenericShunt::next` (`{closure#22}`) | `Callee.ShuntNextSpec`: `ShuntNext.shuntNext_spec` (`Callee/ShuntNext/Spec.lean`), from `ExecErrorNewSpec`; its error path too |
| `Mem::spread`, `Mem::link` | none: SegCallees (package B-D), `LinksRehashSpec` (b-hbrh 20355e2583) |
| `Mem::conflict` | none needed: it always builds an `ExecError`; each call site is a conflict, proved unreachable on a valid input or taken as the error exit |
| `GPow::extend`, `GPow::log_miss`, `Index::insert`, `bounded_dlog` | `Hints.ExtendSpec`, `LogMissSpec`, `InsertSpec`, `DlogSpec` (b-hints; CpuHints2) |
| `F64::inv` | `Field/Inv/Contract.lean` |
| `walk::<Mem>::{closure#20}`, `keccak_input`, `place_value` | none |
| `grow_one` (`u32`, `Drow`, `Vec<Drow>`, `Srow`, `Krow`, `[u8; 19]`), `reserve_and_handle` | `GrowOneSpecFor` / `ReserveSpecFor` per element type (SmallGlue, package B-J) |
| `ExecError::new` | error exits (decision a): its callers' success paths prove it unreachable, or it is the walk's error result (`ErrAt`) |
| `eprint`, `pretty_integer` | `Print` only: stderr, a runtime contract (none yet) |
| `malloc`, `free` | Statement `Runtime/Alloc.lean` |
-/
