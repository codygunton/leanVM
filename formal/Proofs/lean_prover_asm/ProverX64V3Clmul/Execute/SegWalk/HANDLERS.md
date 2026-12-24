# `walk::<Segment>`'s handlers: the recipe and the table

`FrameAddress` (`SegWalk/FrameAddress/`) is the template. Each handler is a piece with its own
contract, stated at its own entry, so that the handlers can be proved in parallel and before the
loop's cuts exist. The loop (`SegWalkSpec`'s assembly) later turns a loop cut at the handler's entry
into the handler's precondition, and the handler's postcondition back into a loop cut, by
`At2.ofPieceG` (`ProverAsm/Witness/X64/Tramp/Run/Kit.lean`): the regions are the same and the
loop's words carry over, because a handler writes only its own ranges of the frame.

Directive indices are those of `ProverX64V3Clmul.Execute.SegmentsSegment.code` (11042 directives).
The ingested labels are `.LSegmentsSegment_N`, the assembly's `.LBB520_N`: `_N` below is either.

## The shared statement (`SegWalk/Handler.lean`, `SegWalk/Glue.lean`)

- `HCtx`: what is fixed at the handler's entry `m0`: the runtime (`rt`, `S`, `σ`), the machine on
  the segment (`sa`, `h`, `s`, `pg`, `pgt`, `ga`, `n`, `gh`, `tb`), the loop's RSP `R`, the hint
  `q`, the loop's `fp`, program and pc.
- `HandlerPre c`: RSP `R`, RDI the hint, R10 the segment; `SegOn` with `S + 8` bytes of stack (a
  callee runs at `R - 8` with `S`); `HintLocals` and `FrameOk` (`SegWalk/Locals.lean`); the hint's
  40 bytes (`HintOk`); the lookups off `TABLE`; the program's sites for `ExecError::new`.
  An opcode handler needs its own variant: RDI is not the hint, and its operands come from the
  decoded op (48 bytes) the dispatch copied into the frame. Add `OpPre` next to `HandlerPre` when
  the first opcode handler starts, with the same fields but `hint`.
- `HandlerNext c fw kept s' m`: at the loop's continuation, RSP `R`, the registers `kept` and the
  direction flag kept, the frame's bytes outside the handler's writes `fw` kept, and
  `SegStep … c.W σ' h' s' tb' c.m0 m` to the model's next machine `s'`.
- The error exit: `ErrOut c fw kept s' Res m` (`Handler.lean`), the machine `s'` held, the error's
  blocks handed out, the error `Res eb m`: `ErrStored c tag` (at `192(%rsp)` with its fault's
  tag), or the handler's own form where the exit keeps part of it in registers (`_1550`, 9593).
- `Glue.lean`: `Frame.of_safe` and `SegStep.of_writes` (the handler's own writes to the segment are
  a step), `SegStep.mono`, `SegOn.call` (a callee's `SegCallPre` from the handler's frame: RSP
  `R - 8`, memory changed only in the frame since the entry).

## The recipe, per handler `X` (directory `SegWalk/X/`)

1. **Contract** (`X/Contract.lean`): `HintAt` (the hint's fields' words), `fw` (the frame's ranges
   it writes), `Spec k c …`: from `⟨c.m0, addrOf (k + entry)⟩`, `Eventually` either the
   continuation with `HandlerNext c fw s'` where `s'` is the model's (`runHintS` /
   `runOpS`, `ProverAsm/Model/Execute/Machine.lean`), the error exit with `ErrOut` and the model's
   fault, or `AtStop`. State the model's step as a lemma first (`X/Model.lean`, as
   `FrameAddress.frameAddress_step`): the `MachineM` term on `SegMem GPow` unfolded to the
   `SegMem` operations the code inlines (`gNote`, `put`, `read`, `bump`, `over`, …).
2. **Cuts** (`X/Cuts.lean`): region 0 the frame from `R - 8` (`frameBytes + 8`, ghost 17), then
   the regions the handler reads in place (segment 20, hint 21, g-power table 22, a lookup as a
   label region, …), read-only ones in `ro`. `mkCut` adds the callee-saved registers
   (`savedRegs`) and the exact dirty ranges (`dirtyRs`). Cut after every call (the call's return
   directive), before any value whose symbolic form would grow (a product, a loop), and at each
   exit: the continuation (250 or 9534) and the error exit. A cut that drops words a callee may
   change (`afterIns` drops the segment's word at `184`) needs no proof that they were kept.
   Directive 250 reads `112(%rsp)` and `792(%rsp)`: the exit cuts keep only `frameWords`; the
   loop's own words come from the loop's cut, not from the handler.
3. **Walks** (`X/Walks.lean`): one `sym_walk` per cut, with the literal jump table `jt` (standing
   rule 19: `#eval jumpTable code` restricted to the jumps the walks meet). Check the leaves with
   `#eval` in a scratch file first, then state each edge as a `heavy_decide` lemma in the walks'
   own module (standing rule 14): `edgeOk2 σ A B p S lim ∧ (A.dirty ++ lim).all (covered σ [] A B)`
   for a leaf at a cut, `callOk2 … ∧ writesWithin … ∧ covered … ∧` the argument registers for a
   call leaf (`ok_entryErr`, `ok_cov`).
4. **Setup** (`X/Setup.lean`, copy `FrameAddress/Setup.lean`): `Out` (what the callees write
   outside the cuts' regions: the runtime's memory, the callees' stack, the segment's blocks and
   own cells, `TABLE` and its blocks), the entry's ghosts `gE`, `entry_wf`, `entry_match`,
   `entry_at`. `not_out` gives `At2.outer` for any region apart from those; `out_frame`,
   `out_seg`, `out_ga`, `out_hint`, `out_lookup` are the five regions every handler has. Move
   `not_out`, `below_nw`, `known_of_wordAt`, `frameW` to `Handler.lean` when the second handler
   needs them.
5. **Steps** (`X/Steps.lean`): from each cut, `At2.walk` with the walk, then per leaf:
   - a leaf at a cut: `At2.next` with the edge lemma; `hcov` from `covered_all`.
   - a call leaf: `At2.callS` with the callee's contract (`SpecOrStop`). Its precondition is
     `SegOn.call` plus the callee's own (arguments from the call lemma's register facts). Its
     `CallEff` frame comes from `SegCallPost`/`RtPost`: the footprint `SegW ∨ TableMem ∨ scratch`
     is `Out` (`Out` was made for this). `SegStep.of_post` turns the postcondition into a step;
     `SegStep.trans` chains it with the steps before.
   - a fall into the segment's bytes (`movb $1, 264(%r10)`): `SegHeld.abandon`
     (`HeldAgree.lean`), then `SegStep.of_writes`.
   - a leaf the precondition excludes (an `Ok` niche of `-1`, a capacity above `2^63`):
     contradict it from the callee's postcondition (`NewErrAt`'s `cap < 2 ^ 63`).
6. **The theorem** (`X/Proof.lean`): `Cfg.spec2` over the cuts, or `Eventually.bind` along a
   straight chain of steps. Guard it with `#guard_axioms` (standing rule 20). Build without
   `--dev` from deleted `.olean`/`.ilean` files, the artifact cache off (standing rule 15), and run
   `formal/tools/escape-scan.py` on the handler's directory.

Callees with no proof yet are hypotheses of the theorem, stated as `Spec`s in `Callees.lean`
(`ExecErrorNewSpec`, `OverSpec`, `SpreadSpec`, `LinkSpec`, `ReadKSpec`, `KeccakInputSpec`,
`PlaceValueSpec`, `KeccakFaultSpec`; `HeapBaseSpec` is proved, `HeapBase.heap_base_spec`, and
`SegWalkCallees.heapBaseOk` gives it from its callees'), `CacheInsertSpec` (`Held.lean`; its
`SegCallPost` form is SegCache's, `b-segcache`), `Hints.FindSpec`, `Hints.DlogSpec`, `Pop.pop_spec`,
`F64::inv`'s `Field/Inv/Contract.lean`, `GrowOneSpecFor`/`ReserveSpecFor` per element type.

## `FrameAddress`: the proof's files

`FrameAddress.spec` (`Proof.lean`) proves `Spec` from `CacheInsertSpec` and `ExecErrorNewSpec`,
guarded by `#guard_axioms`. The files, in the order of the proof:

- `Setup.lean`: `entry_at`, `Out`, `not_out` and the regions apart from `Out`;
- `Steps.lean`: `abandon_next`, the table not covering `k`;
- `CovEdge.lean`: `cov_at`, the edge to the product (the stride and the first power new
  read-only regions);
- `Exit.lean`: `exit_end`, an exit cut to `HandlerEnd` (reusable: a frame byte outside `fw` is in
  no dirty range); `ins_next`, 309 to 250;
- `Call.lean`: what a call leaf needs: the windows below `R`, a callee's stack inside the
  handler's (`out_window`, `scratch_W`), the frame's sub-ranges (`frame_sub`), the call's memory
  effect outside the cut's regions (`rc_frame`, `RcIns`);
- `Ins.lean`: `ins_at`, the cache insert (`cacheInsert_seg`), its key `g^k` and exponent `k`
  (`ins_model`), the step through the return slot and the insert;
- `Err.lean`: `err_at`, `ExecError::new`, then `err_exit`; the machine held under the runtime
  after the call (`SegHeld.of_rt`, `Glue.lean`), the error and its tag stored (`ErrBody`).

The entry cut's `ret` is `281`, where `ExecError::new` returns: a call leaf's `RetOk` needs the
cut's return address. A second handler should move `Call.lean`, `exit_end` and `ErrBody` to
`Handler.lean`/`Glue.lean`.

## `Xor`/`Mul`: done

`Arith.arith_spec` (`Arith/Assemble.lean`) proves the handler's contract from its pieces;
`Arith.arith_ok` (`Arith/Lift.lean`) lifts it to the loop's `OpOk 0 ∧ OpOk 1` under the callees'
contracts (`Arith.Callees`: `over`, `spread`, `F64::inv`, `grow_one`, `malloc`,
`ExecError::new`). The lift is generic (`Loop/OpLift.lean`, for `Set`, `Deref`, `Jump`):
`OpPre.toOp` (the handler's precondition from the loop's), `op_post` (the handler's end to
`OpPost`, by `On.of_opStep`), and per error exit `ExitOk` (the error copied to the result, on to
10251; `exit_of_leaf` from a walk, `Arith/Exits.lean` for the arith exits).

## `FrameAddress`: lifted

`FrameAddress.hintOk` (`FrameAddress/Lift.lean`) lifts `FrameAddress.spec` to the loop's
`HintOk 0`, under `CacheInsertSpec` and `ExecErrorNewSpec`. The hint lift is generic
(`Loop/HintLift.lean`, for every hint handler):

- `HintPre.toHandler`: the handler's `HandlerPre` over `Ctx.hctx s (hintAddr hp i) sid m` from
  the loop's `HintPre` (the hint's bytes are the shared reads, so apart from the loop's own
  regions). The hint's fields come from `LoopKit.HintAt` (`hintAt_frameAddress` for
  `FrameAddress`; add one field per hint, proved in `Kit/Loop.lean` from `hintAt40`).
- `hint_post`: the handler's end in the model's terms (`HintOut`) to `HintPost`, given that
  `kept` holds R15, the frame writes `fw` miss `HintKeep` (check it with
  `FwFreeIn hintKeepOffs l = true`, `decide`, then `hintFw_free`), and each error exit is
  `ExitOk` (`Loop/HintExits.lean`: `exit_9716`, the exit of `FrameAddress` and `CellAddress`;
  `exit_9593`, RAX and EBX, the allocations', the witness hints' and the bit and limb hints';
  `exit_9580`, all from the frame).
  `HintOut`'s next hint: `runHintS` to `(r', mem')` with `HandlerNext`, `r'` keeping
  `nextFree`, `steps`, `streams`, `bytecodeCount` and `fp`, the rows, pending counts and bumps
  kept. Its error exit: `ErrOut` with `ErrStored` and `ErrExitRegs (c.opc s m) e`, the rows kept.
- `ErrOut.err` carries, as `OpErrOut`'s `OpStep` does, `TABLE`'s new blocks handed, the new
  tables' empty groups old ones, and none of the error's blocks the machine's or `TABLE`'s new
  ones; `FrameAddress.errOut_of` shows how an `ExecError::new` exit proves them.
- A hint that pops a stream (`WitnessStack`, `WitnessHeap`) ends in `HintOut`'s pop branch: the
  handler's end and a `SegStep` whose write set is `c.W` and the stream `sid`'s cursor (8 bytes at
  `s.hs.ptr + 40 sid + 32`); each stream after at `s.hs.ptr + 40 i` (`StreamAt`, entries `s.ent`),
  each the old one but its cursor, their count kept. `On.of_opStepT` (`Loop/StepLift.lean`, the
  run that also writes in the taken streams' block) and `TakenAt.popped` lift it. The pop's
  failure is one premise per hint (`PopFailOk`, user decision 7), as walk::<Mem>'s.

The table (`Loop/Handlers.lean`): `SegWalkCallees` (every callee contract once, on the callees'
stack `S - (walkFrame + 8)`; the inlined `g_log_below` copies' `GLog.Spec` take its `find`, on
`T` with `T + findFrame = S`, and `cacheInsert`), `OpenHandlers` (what is not proved yet),
`handlersOk`, and `walk_seg_spec`, `walk_spec` with the callees and what is open. `Print` is closed by `Print.hintOk_print`: the plan has no print hint
(`HintPre.noPrint`). `Jump` writes `fp` (`124`), so its lift is `op_post_fp` (the frame's kept
bytes but `fp`'s; an error exit's run takes `fp` from the frame), and its bound `g_log_below(d,
prog.len())` needs the program's length at most `MAX_INDEX` and its word apart from the g-power
table: `Jump.PlanLenLaw`, a law of the shared objects that `handlersOk` and `walk_seg_spec` take.
`Deref` (`Deref/Lift.lean`) lifts through `op_post`; the same law bounds its `pc + 2` (the `Pc`
mode's exponent, a `u32`), and its fields come from `LoopKit.opAt_deref`. Its model step
(`deref_ok_eq`) generalizes both `g_log_below` results before it uses their machines.
`FieldLimbs` (`FieldLimbs/Lift.lean`) lifts through `hint_post_hspec`, its fields from
`LoopKit.hintAt_fieldLimbs`.
`WitnessStack` and `WitnessHeap` (`WitnessStack/Lift.lean`, `WitnessHeap/Lift.lean`) lift through
`hint_post`'s pop branch. Their precondition `WitnessPre` comes from the loop's
(`Loop/WitnessLift.lean`, `HintPre.toWitness`): the streams in the taken streams' `Vec`, each
stream's 40 bytes in its block (`streamBlock_ok`), the reads the kit's. `WitnessHeap`'s pointer
cell past `MAX_CELLS` exits at `.LBB520_1602` (10079, `exit_10079`, RAX and EDX).
`WindowsExp` (`WindowsExp/Lift.lean`) lifts through `hint_post_hspec`, its fields from
`LoopKit.hintAt_windowsExp`; its `width ≤ 64` and `WinBound` (`start + width · count < 193`,
which makes its `assert!` at 10592 and the shift's at 10600 dead) are the plan's `hintWF`
(`HintPre.wf`). `DigitDecomposeExp` (`DigitDecomposeExp/Lift.lean`) lifts the same way, its fields
from `LoopKit.hintAt_digitDecomposeExp` (the start cell's word at `36`), `nbits < 81` and
`digitBits ≤ 64` from `hintWF`.
`KECCAK` (`Keccak/`) is assembled from its pieces (`Keccak.spec_out`, `Proof.lean`, over the
eight obligations of `Cuts.lean`, `Pieces`) and lifted by `Keccak.keccak_ok` (`Lift.lean`): its
precondition from the loop's (`keccak_steps`' header and block from `LoopKit.lanes_block`,
`lanesPre_of`; `readsOff_of`), its end by `On.of_opStepL`, the general form of `On.of_opStepT`
in which a run may also swap the Keccak steps' blocks and push one more state (`LoopKit.lanes_step`),
and each error exit by `Keccak.exits_ok`. Proved pieces, from the callees' contracts
(`Keccak.SegKeccakCallees`, built from `SegWalkCallees` by `SegWalkCallees.keccak`;
`OpenPieces.pieces`): the cells (`Cells.cells_spec`), the reads (`Reads.reads_spec`), the input
(`Input.input_spec`), the base (`Base.base_spec`), the row (`Row.row_spec`); and, with no callee,
the rounds (`Rounds.rounds_spec`: `keccak_f` inlined, one iteration of two rounds proved on the
executor's normal forms against `ProverAsm.Model.Keccak.round`, the twelve by induction). The
read-only data at every entry (`Keccak.consts_of`, `Pre.constsOff`) comes from the loop's invariant
(`Held.kconsts`), which the entry takes from `SegWalkPre.keccakConsts`. What stays open
(`OpenHandlers`): the unplaced cells' and the placed cells' obligations (`Keccak.OpenPieces`).

## Internal panics

A lifted handler's contract may end at a stop entry the program reaches by its own panic, not a
callee's or an allocation's failure. User decision 14 (c) excludes such internal panics from the
end theorem; the end theorem's migration plan turns each into an obligation. The sites:

| handler | site | condition |
|---|---|---|
| `FieldLimbs` (`13`) | `.LBB520_1683` (10582), `core::panicking`, from the entry 843 (`Obs/Entry.lean`, `stop10582`) | `len - 1 ≥ 3` as a `u32` (`len = 0` or `len > 3`) |
| `FieldLimbs` (`13`) | `panic_bounds_check` through `.LBB520_1706` (its return 10686), after the third limb's `put` (`Put/Cuts2.lean`, `exit`) | a fourth limb (`len > 3`), which the entry's test already sends to 10582 |
| `WitnessStack` (`6`), `WitnessHeap` (`7`) | `.LBB520_1701` (10663; `WitnessHeap`'s `.LBB520_1702`, 10667, joins it), `panic_bounds_check` (`WitnessStack/Panic.lean`, `stop1701`) | the hint's stream id past the streams' count (`sid ≥ streams.len()`) |
| every handler that reads or writes a cell, `Deref` and `FieldLimbs` among the lifted | `.LBB520_898` (9665), `Option::expect_failed` (`Arith/Stop.lean`, `stop898`; `PutKit.panic_leaf`) | an array index out of bounds: a cell's page past the page table, a row's chunk past its table |
| `Keccak` (`5`) | `.LBB520_898` (9665) from the reads (5002, 5036, 5047); `.LBB520_1682` (10575) from the unplaced put (7397, 7477); `.LBB520_1689` (10607) from the placed write's `get` (7850, 7875); `.LBB520_1690` (10613) from the placed put (8004, 8084); all `Option::expect_failed` | a cell's page past the page table |
| `Keccak` (`5`) | `.LBB520_1358` (10687), `panic_bounds_check(30, 30)`, from the placed put (7954-7956, 8097-8100) | the placed cell index `j = 13` (`r[17 + j]`, `ROW_CELLS = 30`); dead: `n = (o + 35) >> 4 ≤ 3` for `o = 2c`, `c < 8` (`PlaceValueSpec`) |
| `Keccak` (`5`) | `.LBB520_1566` (9713), `capacity_overflow`, from the prior words' `Vec<Limbs>` (7535-7545) | `16 n` past `isize::MAX`; dead: `n ≤ 3` |

## The other 20 handlers

`own` is the number of directives the handler reaches that no other handler reaches; `reach` all it
reaches from its entry to the exits (the loop's continuation 250, the hint loop's event push
`_27`/`_28` (232/244), the opcode back edge `_1545` (9534), the error exits `_1550` (9593) and
`_1552` (9608)). The ranges are what it reaches, the label of each range's first directive in
parentheses. The ranges at 10251-10430 (`_1616` to `_1653`) are the shared growth of the events',
fixups' and pending counts' `Vec`s (`grow_one`); 9665-9671 (`_898`) and 10713-10714 (`_1676`) the
shared `expect_failed`/bounds stop entries.

| handler | entry | reach / own | ranges (own code first) | callees (beside `free`, stop entries) | model step |
|---|---|---|---|---|---|
| `Alloc` | 507 (`_76`) | 387 / 5 | 507-511; the shared allocation path 4242-4403 (`_579`), 4441-4447 (`_802`), 9580-9592, 9644-9654, 10259-10430 | `over`, `spread`, `grow_one<Event>`, `cache.insert`, `ExecError::new` | `allocateS r ptr size` |
| `AllocFrames` | 760 (`_125`) | 717 / 287 | 760-802, 1418-1429 (`_236`), 1729-1759 (`_297`), 2396-2548 (`_416`), 9572-9592 (`_442`), 9694-9706, 9750-9764, 9795-9818, 10190-10200; then `Alloc`'s path | as `Alloc`, `GPow::find` | `inK`, `gLogOrS span`, `allocateS r ptr (size·n + tail)` or `outOfMemory` |
| `AllocDyn` | 557 (`_87`) | 673 / 271 | 557-581, 1187-1209 (`_195`), 1581-1593 (`_264`), 3223-3399 (`_563`), 3814-3819 (`_712`), 4220-4241 (`_791`), 9896-9908; then `Alloc`'s path | as `AllocFrames` | `inK`, `gLogOrS sz`, `allocateS` |
| `AllocArm` | 384 (`_52`) | 689 / 271 | 384-422, 1376-1388 (`_226`), 1655-1685 (`_282`), 2258-2395 (`_390`), 9681-9693, 9780-9794, 9862-9883; then `Alloc`'s path | as `AllocFrames` | `inK`, `gLogOrS x`, `sizes[k]`, `allocateS` |
| `CellAddress` | 803 (`_132`) | 170 / 141 | 803-842, 1433-1470 (`_239`), 1519-1539 (`_254`), 1886-1927 (`_337`), 1936-1946 (`_347`), 2198-2201 (`_379`), 9716-9720 (`_1567`) | `over`, `spread`, `grow_one<Event>`, `ExecError::new` | `gGrowPowS c`, `putS` |
| `WitnessStack` | 886 (`_146`) | 366 / 163 | 886-926, 928-973 (`_154`), 975-995 (`_160`), 997-1038 (`_163`), 9728-9734, 9849-9861, 10663-10666, 10678-10686 | `Stream::pop`, `over`, `spread`, `grow_one<Event>`, `ExecError::new` | `runAt`, `popStream`, `putRunS` |
| `WitnessHeap` | 582 (`_92`) | 418 / 202 | 582-647, 649-694 (`_106`), 696-716 (`_112`), 718-759 (`_115`), 9721-9727, 9843-9861, 10079-10089, 10667-10669, 10680-10686 | `Stream::pop`, `heap_base`, `over`, `spread`, `grow_one<Event>`, `ExecError::new` | `heapBaseS`, `runAt`, `popStream`, `putRunS` |
| `Log2Ceil` | 1076 (`_180`) | 569 / 358 | 1076-1147, 1149-1186 (`_192`), 1210-1275 (`_197`), 1277-1288, 1290-1351 (`_209`), 1540-1580 (`_257`), 1928-1981 (`_345`), 10090-10110 | `heap_base`, `over` ×2, `spread`, `grow_one<Event>`, `ExecError::new` | `bitsBaseS`, `log2CeilWordS`, `putS (g ^ max cl floor)` |
| `BitDecompose` | 467 (`_68`) | 495 / 288 | 467-506, 1495-1506 (`_250`), 1821-1852 (`_321`), 2874-2932 (`_496`), 2934-3051 (`_509`…`_519`), 9678-9680, 10145-10165, 10587-10606 | `heap_base`, `over` ×2, `spread`, `grow_one<Event>`, `ExecError::new` | `getS`, `bitsBaseS`, `putEachS (wordBit v j)` |
| `BitDecomposeExp` | 1039 (`_173`) | 541 / 316 | 1039-1075, 1471-1482 (`_246`), 1760-1789 (`_305`), 2549-2569 (`_443`), 3502-3669 (`_648`…`_671`), 9707-9709, 9765-9779, 9831-9842, 10190-10257 | `bounded_dlog`, `heap_base`, `over` ×2, `spread`, `ExecError::new` | `inK`, `boundedDlog`, `bitsBaseS`, `putEachS` |
| `DigitDecomposeExp` | 347 (`_45`) | 750 / 525 | 347-383, 1364-1375 (`_224`), 1625-1654 (`_274`), 2237-2257 (`_386`), 3400-3501 (`_624`), 3702-3721 (`_690`), 3933-4165 (`_734`…`_766`), 9710-9712, 9735-9749, 9819-9830, 10177-10257, 10384-10451 | `bounded_dlog` ×2, `heap_base`, `over` ×3, `spread`, `ExecError::new` | `inK`, `boundedDlog` (×2 with `startCell`), `bitsBaseS`, `putEachS` |
| `WindowsExp` | 423 (`_60`) | 582 / 375 | 423-466, 1483-1494 (`_248`), 1790-1820 (`_313`), 2609-2873 (`_451`…`_484`), 9675-9677, 10124-10144, 10592-10606 | `heap_base`, `over` ×2, `spread`, `ExecError::new` | `getS`, `bitsBaseS`, `putEachS (g ^ window …)` |
| `FieldLimbs` | 843 (`_138`) | 473 / 453 | 843-885, 1507-1518 (`_252`), 1853-1885 (`_329`), 3052-3222 (`_530`), 3722-3813 (`_694`), 4166-4219 (`_778`), 4426-4440 (`_799`), 4448-4468 (`_803`), 10582-10599, 10680-10700 | `over` ×4, `spread` ×3, `grow_one<Event>` ×4, `ExecError::new` | `getS`, `runAt`, `putEachS` of the three limbs |
| `Inverse` | 310 (`_38`) | 344 / 331 | 310-346, 1352-1363 (`_222`), 1594-1624 (`_266`), 1982-2236 (`_357`) | `F64::inv`, `over` ×2, `spread`, `grow_one<Event>`, `ExecError::new` | `getS`, `putS (v⁻¹ or 0)` |
| `Print` | 512 (`_77`) | 332 / 323 | 512-556, 1389-1417 (`_228`), 1686-1728 (`_290`), 2570-2608 (`_447`), 3670-3701 (`_682`), 3820-3932 (`_714`), 4404-4425 (`_795`) | `bounded_dlog`, `eprint` ×5, `pretty_integer`, `over` ×2, `ExecError::new` | `writtenS`, `getS` (the memory is unchanged; stderr needs a runtime contract, none yet) |
| `Xor`, `Mul` | 4510 (`_809`) | 1679 / 1451 | 4510-4600, 4921-4949 (`_879`), 5237-5270 (`_942`), 6266-6299 (`_1019`), 6965-6991 (`_1133`), 7200-7221 (`_1183`), 7618-7813 (`_1243`), 8541-9533 (`_1429`…`_1525`), 9547-9553, 9566-9571, 9807-9818, 9884-9895, 9927-9937, 10497-10505, 10657-10662 | `over` ×12, `spread` ×2, `F64::inv`, `grow_one` of `Event`, `Fixup`, `(u8, u32)`, `Vec<Xrow>`, the rows' chunks, `malloc`, `ExecError::new` | `runArithS isXor r a b c` |
| `Set` | 4650 (`_838`) | 479 / 288 | 4650-4687, 5083-5103 (`_918`), 5342-5427 (`_961`), 5557-5682 (`_1001`…`_1010`), 9554-9560, 10452-10463, 10657-10662 | `over` ×2, `spread`, `grow_one` of `Event`, `Fixup`, `(u8, u32)`, `Srow`, chunks, `malloc`, `ExecError::new` | `runOpS` `.set o k` |
| `Deref` | 4602 (`_829`) | 1530 / 1278 | 4602-4648, 5283-5341 (`_951`), 5428-5556 (`_978`), 6300-6755 (`_1023`…`_1584`), 6992-7199 (`_1141`), 7555-7617 (`_1233`), 7814-7818, 8257-8540 (`_1381`…`_1420`), 9561-9565, 9913-9951 | `over` ×10, `spread` ×3, `link`, `GPow::find` ×2, `cache.insert` ×4, `grow_one` ×4 kinds, `malloc`, `ExecError::new` | `runOpS` `.deref` (`derefCellS`, the `pc`/`fp` modes) |
| `Jump` | 4782 (`_855`) | 692 / 462 | 4782-4920 (`_855`, `_874`), 5104-5236 (`_921`), 5271-5282 (`_948`), 6475-6477, 6853-6964 (`_1109`), 9620-9627, 9952-9965, 10047-10078, 10111-10123, 10464-10468 | `{closure#17}` ×3, `GPow::find` ×2, `cache.insert` ×2, `grow_one` of `Drow`, `Fixup`, chunks, `malloc`, `ExecError::new` | `runOpS` `.jump oc od of` |
| `Keccak` | 4689 (`_845`) | 2019 / 1817 | 4689-4780, 4950-5082 (`_887`…`_905`), 5683-6265 (`_910`), 6756-6852 (`_1094`, `_1101`), 7222-7554 (`_1187`), 7819-8256 (`_1307`, `_1372`), 9604-9607, 9616-9643, 9713-9715, 9814-9818, 10166-10176, 10478-10581, 10607-10619, 10659-10662, 10687-10714 | `keccak_input`, `place_value`, `{closure#20}`, `GenericShunt::next` ×2, `over` ×7, `spread` ×2, `reserve_and_handle`, `Vec<Vec<Krow>>::push_mut`, `grow_one` of `Lanes`, `Krow`, `Event`, `Fixup`, `(u8, u32)`, `malloc` ×3, `ExecError::new` | `runOpS` `.keccak …` (`keccakWriteS`) |

The opcode handlers are entered from the opcode dispatch (4470, `_806`) and end at the back edge
9534 (`_1545`); `Jump` and `Keccak` also reach the error exits directly. The four `Alloc*` share
the allocation path from `_579` (4242): prove it once, as `Alloc`'s piece from 4242 with the size
in a register, and let `AllocFrames`, `AllocDyn` and `AllocArm` end at 4242.

Suggested order and grouping for a fan-out: (1) `CellAddress`, `Inverse` (one machine write each);
(2) `Alloc` and its shared path, then `AllocFrames`, `AllocDyn`, `AllocArm`; (3) `WitnessStack`,
`WitnessHeap`; (4) `Log2Ceil`, `BitDecompose`, `BitDecomposeExp`, `WindowsExp`,
`DigitDecomposeExp`, `FieldLimbs` (their `putEachS` loops need a loop cut each); (5) `Set`, `Jump`;
(6) `Xor`/`Mul`, `Deref`, `Keccak`, split at their inlined machine calls; `Print` last (stderr).
