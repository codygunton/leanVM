module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.RowsAcc
public import ProverX64V3Clmul.Execute.SegWalk.Loop.Model
public import ProverX64V3Clmul.Execute.SegWalk.Loop.Keep
public import ProverAsm.Model.Execute.CountBound
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment

/-!
# `walk::<Segment>`'s loop (x86-64): its invariant, its states, its pieces

The loop's head (`.LBB520_1`, directive 123, where `pc ≥ ending_pc`, or `.LBB520_4`, 131) holds
`LoopInv`: the loop's state `s` (`On`), the run since the entry (`Acc`), the model's walk from `s`
a walk from the start (`Rel`), the segment's rows at most the steps (each step records at most one
row; the opcodes' fixups store a row's index as a `u32`, and the step limit is `2^27`), the pending
counts drained (the last op's `Machine::row`; a hint bumps nothing), the pc and `fp` `u32`s.

A pass from the head's state `s0` (`Pass`: neither halting nor stopping, under the step limit, not
given up) runs through these states, each a predicate on the machine:

- `TopSt s0 i`: at the hint loop's body (`.LBB520_31`, 256), the list's first `i` hints run;
- `HintSt s0 i`: at hint handler `t`'s entry (`.LJTI520_0`'s entry `t`, `hintEntry t`), the list's
  `i`th hint, `HintPre`;
- `NextSt s0 i`: at the hint loop's next hint (`.LBB520_30`, 250), the first `i + 1` hints run;
- `DispSt s0`: at the op's dispatch (`.LBB520_806`, 4470), every hint run;
- `OpSt s0`: at op handler `t`'s entry (`.LJTI520_1`'s entry `t`, `opEntry t`), `OpPre` from the
  op's state (`opFrom`: the g-power cover, the bytecode count);
- `BackSt s0`: at the back edge `.LBB520_1545` (9534), the op run, the step not yet counted;
- `HeadSt n`: at the head, `LoopInv` with `n` steps.

The exits: `ExitSt` at the write-back `.LBB520_1592` (9971), from the halt (`.LBB520_1554`) or the
stop (`.LBB520_1590`), the model's walk from the loop's state returning there; `ErrSt` at the error
exit `.LBB520_1616` (10251), the error in the result and the model's walk failing; `Ret`, returned
with `SegWalkPost`.

The loop's own code is the obligations `Pieces` (the prologue, the head, the hint loop's body and
next hint, the dispatch, the back edge, the write-back, the error exit and its frees); the
handlers' are `HandlerOk`, at this level (`HintOk`, `OpOk`; each handler group's contract over
`HCtx` is lifted to it). `Run.lean` chains them into `SegWalkSpec`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (Run Plan RHint Op Fault HintList walkHead maxSteps runHintS runOpS
  WalkState hintWF cellBumps)
open ProverAsm.Model.Segments (SegMem SegOut Walk segInterp reached)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.WalkMem (hintTag opTag OpIns tableOf rowFields)

@[expose] public section

/-! ## The jump tables -/

/-- **`.LJTI520_0`'s targets**, `RHint`'s order (`hintTag`): `FrameAddress` `.LBB520_32`,
`AllocFrames` `.LBB520_125`, `Alloc` `.LBB520_76`, `AllocDyn` `.LBB520_87`, `AllocArm`
`.LBB520_52`, `CellAddress` `.LBB520_132`, `WitnessStack` `.LBB520_146`, `WitnessHeap`
`.LBB520_92`, `Log2Ceil` `.LBB520_180`, `BitDecompose` `.LBB520_68`, `BitDecomposeExp`
`.LBB520_173`, `DigitDecomposeExp` `.LBB520_45`, `WindowsExp` `.LBB520_60`, `FieldLimbs`
`.LBB520_138`, `Inverse` `.LBB520_38`, `Print` `.LBB520_77`. -/
def hintEntries : List Nat :=
  [269, 760, 507, 557, 384, 803, 886, 582, 1076, 467, 1039, 347, 423, 843, 310, 512]

/-- Hint handler `t`'s entry. -/
def hintEntry (t : Nat) : Nat := hintEntries.getD t 0

/-- **`.LJTI520_1`'s targets**, `Op`'s order (`opTag`): `Xor` and `Mul` `.LBB520_809`, `Set`
`.LBB520_838`, `Deref` `.LBB520_829`, `Jump` `.LBB520_855`, `Keccak` `.LBB520_845`. -/
def opEntries : List Nat := [4510, 4510, 4650, 4602, 4782, 4689]

/-- Op handler `t`'s entry. -/
def opEntry (t : Nat) : Nat := opEntries.getD t 0

/-! ## The invariant -/

/-- **The model's walk from the loop's state** is one from the start: the start's walk reaches the state, and every result
that the walk from it reaches. -/
def Rel (c : Ctx) (a : Start) (s : LS) : Prop :=
  ProverAsm.Model.Segments.Reaches (segInterp c.plan) a.x0 (xOf a s) ∧ ∀ r, Walk (segInterp c.plan) c.stop (xOf a s) r → Walk (segInterp c.plan) c.stop a.x0 r

/-- The segment's pending counts drained: the last op's `Machine::row` took them, a hint bumps
nothing. -/
def Drained (s : LS) : Prop := s.mem.seg.pending = #[] ∧ s.mem.seg.nbump = 0

/-- **The segment's state at the walk's entry** (`segInit`'s, `SegWalkPre.fresh`): no row
recorded, no count pending. The prologue's `RowSet` is empty, which `RowsAt` ties to the rows. -/
def Fresh (x : WalkState GPow × SegOut) : Prop :=
  x.2.2.1.rows = (fun _ ↦ 0) ∧ x.2.2.1.pending = #[] ∧ x.2.2.1.nbump = 0

/-- **The model's part of the invariant**: the model's walk from `s` one from the start (`Rel`), the
segment's own ranges the start's, its rows and the run's bytecode counts at most the steps (each
step records one row and counts one pc), the pending counts drained, the pc and `fp` `u32`s. -/
structure ModelOk (c : Ctx) (a : Start) (s : LS) : Prop where
  rel : Rel c a s
  own : s.mem.seg.own = a.x0.2.2.1.own
  /-- The segment's ranges the start's, its cache sound. -/
  mem : MemOk a s.r s.mem
  /-- Each step records at most one row, in its op's table. -/
  rows : ∀ t, s.mem.seg.rows t ≤ s.r.steps
  drained : Drained s
  pcLt : s.r.pc < 2 ^ 32
  fpLt : s.r.fp < 2 ^ 32
  /-- Each step counts one pc. -/
  counts : ∀ i, s.r.bytecodeCount i ≤ s.r.steps
  /-- Room for `cellBumps` bumps of each cell per step left (`Loop/Room.lean`): the code's `u32`
  counts match the model's. -/
  room : CountsFit (cellBumps * (maxSteps - s.r.steps)) s.mem
  /-- The start's own cells lie in the pages (`SegWalkPre.ownPaged`). -/
  ownPaged : ∀ k, segOwn a.x0.2.2.1 k = true → k < pageCells * c.n

/-- `segOwn` depends only on the own ranges. -/
theorem segOwn_congr {g g' : ProverAsm.Model.Segments.Segment} (h : g.own = g'.own) (k : Nat) :
    segOwn g k = segOwn g' k := by
  unfold segOwn
  rw [h]

/-- **The loop's invariant at its head**: the machine at the loop's state (`On`), the run since
the entry (`Acc`), the model's part (`ModelOk`). -/
structure LoopInv [Kraken.Labels] (c : Ctx) (a : Start) (s : LS) (m : MachineData) : Prop where
  on : On c s m
  acc : AccR c a s s m
  model : ModelOk c a s

/-- **A pass from the head's state `s0`**: the head's tests passed (the model's head test, the
stop test, the step limit, the segment not given up). -/
structure Pass (c : Ctx) (a : Start) (s0 : LS) : Prop where
  rel : Rel c a s0
  own : s0.mem.seg.own = a.x0.2.2.1.own
  mem : MemOk a s0.r s0.mem
  head : walkHead c.plan s0.r = .ok false
  notReached : reached (segInterp c.plan) c.stop (xOf a s0) = false
  lim : s0.r.steps < maxSteps
  notAbandoned : s0.mem.seg.abandoned = false
  rows : ∀ t, s0.mem.seg.rows t ≤ s0.r.steps
  drained : Drained s0
  pcLt : s0.r.pc < 2 ^ 32
  fpLt : s0.r.fp < 2 ^ 32
  counts : ∀ i, s0.r.bytecodeCount i ≤ s0.r.steps
  room : CountsFit (cellBumps * (maxSteps - s0.r.steps)) s0.mem
  ownPaged : ∀ k, segOwn a.x0.2.2.1 k = true → k < pageCells * c.n

/-- What an opcode handler's model needs of the op's state `s` (`opFrom`'s, the step not yet
counted): under the step limit, the rows at most the steps (so below `2^32`), the pending counts
drained. The loop's proof gives it from `Pass`. -/
structure OpModel (s : LS) : Prop where
  lim : s.r.steps < maxSteps
  rows : ∀ t, s.mem.seg.rows t ≤ s.r.steps
  drained : Drained s
  /-- Every cell's count has room for an op's three bumps (the code's counts are `u32`s). -/
  fit : CountsFit 3 s.mem
  /-- The pc's bytecode count, this step's in it, at most the steps with this one. -/
  count : s.r.bytecodeCount s.r.pc ≤ s.r.steps + 1
  /-- The next pc a `u32`, as the handlers store it. -/
  pcNext : s.r.pc + 1 < 2 ^ 32
  /-- Every cell's count has room for the most one step bumps a cell (`cellBumps`): `KECCAK`'s
  bumps, each cell at most once per run it reads and once written. -/
  room : CountsFit cellBumps s.mem

/-- The bytecode count the row takes is a `u32`. -/
theorem OpModel.cnt_lt {s : LS} (M : OpModel s) : s.r.bytecodeCount s.r.pc - 1 < 2 ^ 32 :=
  lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_le_of_lt M.count (by
    have := M.lim
    have : maxSteps ≤ 2 ^ 27 := by decide
    omega))

/-! ## The handlers' obligations -/

/-- The `i`th hint's address, from the hints at `hp`. -/
def hintAddr (hp : BitVec 64) (i : Nat) : BitVec 64 := hp + BitVec.ofNat 64 (40 * i)

/-- **At a hint handler's entry**, the hint `h` the `i`th of `n` at `hp` (`hintAddr`), its stream
`sid`, the loop in `s`: RSP `R` (`On`), RDI the hint (also at `32(%rsp)`), R14D its stream, R10 the
segment; the iteration's locals and the hint loop's; the hint's tag and fields (`LK.HintAt`), its
40 bytes the shared reads; `hintWF` and not a print hint. -/
structure HintPre [Kraken.Labels] (c : Ctx) (s : LS) (i n : Nat) (hp sp : BitVec 64) (h : RHint)
    (sid : Nat) (m : MachineData) : Prop where
  on : On c s m
  iter : IterLocals c s.r.pc s.r.fp m.dmem
  loop : HintLoop c i n hp sp m.dmem
  rdi : reg m .rdi = hintAddr hp i
  w32 : WordAt m.dmem (c.slot 32) 8 (hintAddr hp i).toNat
  r14 : ((reg m .r14).setWidth 32).toNat = sid
  /-- R14 the stream's index in full (the dispatch's `movl` zero-extends it). -/
  r14Full : reg m .r14 = BitVec.ofNat 64 sid
  r10 : reg m .r10 = c.sa
  hint : WordAt m.dmem (hintAddr hp i) 4 (hintTag h) ∧ c.LK.HintAt m.dmem (hintAddr hp i) h
  hintReads : NoWrap (hintAddr hp i) 40 ∧ ∀ j < 40, c.K.reads (hintAddr hp i + BitVec.ofNat 64 j)
  /-- The hint one the code computes as the model does (`Ctx.planWF`'s `hintWF`). -/
  wf : hintWF h
  /-- A witness hint's stream is one of the run's: the code's lookup does not panic. -/
  stream : h.streamName.isSome → sid < s.r.streams.size
  /-- Not a print hint (`Ctx.planWF`'s `Plan.NoPrint`): `Print`'s handler is never entered. -/
  noPrint : h.isPrint = false
  /-- What the hint's fields point to (`AllocArm`'s sizes) among the shared reads. -/
  refReads : ∀ p, WalkMem.hintRefs m.dmem (hintAddr hp i) h p → c.K.reads p
  /-- An `AllocArm`'s fields in full, its sizes past its 40 bytes. -/
  armFields : ∀ ptr sel sizes, h = .allocArm ptr sel sizes →
    WalkMem.allocArmFields m.dmem (hintAddr hp i) ptr sel sizes
  /-- The segment's own cells lie in the pages (`ModelOk.ownPaged`, the own ranges the start's). -/
  ownPaged : ∀ k, segOwn s.mem.seg k = true → k < pageCells * c.n

/-- A hint keeps the segment's rows and pending counts: it records no row and bumps no count (the
handler's `RowsAt` in `On` and its machine trace show it). -/
def HintRows (s s' : LS) : Prop :=
  s'.mem.seg.rows = s.mem.seg.rows ∧ s'.mem.seg.pending = s.mem.seg.pending ∧
    s'.mem.seg.nbump = s.mem.seg.nbump

/-- An op records at most one row (its table's, `Machine::row`) and drains the pending counts. -/
def OpRows (s s' : LS) : Prop := (∀ t, s'.mem.seg.rows t ≤ s.mem.seg.rows t + 1) ∧ Drained s'

/-- **A hint handler's end**: at the hint loop's next hint (`.LBB520_30`, 250), the loop in a state
`s'` whose model is `runHintS`'s, the Keccak steps, the rows and the pending counts kept
(`HintRows`, `RowsOld`); or at the error exit (`.LBB520_1616`, 10251) with the error, owning `eb` (none of the
segment's or the loop's blocks or `TABLE`'s new ones), written to the result, `runHintS` failing and
the segment's own ranges kept; either way a `Step`, the locals kept; or a stop of the run `E` (`RunCfg.Stp`). -/
def HintPost [Host] (E : RunCfg) (c : Ctx) (k : Nat) (s : LS) (h : RHint) (sid : Nat) (m : MachineData)
    (st : MachineState) : Prop :=
  (KeepsLocals c true m st.data ∧
    ((st.pc = Host.addrOf (k + 250) ∧ ∃ s' : LS, On c s' st.data ∧ Step c s s' [] m st.data ∧
        runHintS s.r h sid s.mem = .ok (s'.r, s'.mem) ∧ s'.ks = s.ks ∧ HintRows s s' ∧
        RowsOld m.dmem st.data.dmem s.rs s'.rs) ∨
      (st.pc = Host.addrOf (k + 10251) ∧ ∃ (s' : LS) (eb : List Region) (f : Fault),
        On c s' st.data ∧ Step c s s' eb m st.data ∧ ErrAt st.data.dmem c.res eb ∧
        (∀ b ∈ eb, b ∉ s'.h.blocks ++ s'.blocks ++ tableNew s.tb s'.tb) ∧
        runHintS s.r h sid s.mem = .error f ∧ s'.mem.seg.own = s.mem.seg.own))) ∨
  E.Stp st

/-- The kits, the runtime and the stack of a call. -/
def Ctx.Is (c : Ctx) (K : WalkKit GPow) (LK : LoopKit) (rt : Runtime) (S : Nat) : Prop :=
  c.K = K ∧ c.LK = LK ∧ c.rt = rt ∧ c.S = S

/-- **Hint handler `t`'s obligation** (`RHint`'s tag `t`, `.LJTI520_0`'s entry `t`), for the kits
`K`, `LK`, the runtime `rt` and the walk's stack `S`, under the run `E`: from its entry in `HintPre`, the loop's bytes the run's
(`LoopIn`), the segment's lists with room for the hint's looks and an instruction, the machine reaches `HintPost`. -/
def HintOk [Host] (E : RunCfg) (K : WalkKit GPow) (LK : LoopKit) (rt : Runtime) (S : Nat) (t : Nat) : Prop :=
  ∀ k, Placed SegmentsSegment.code k → ∀ (c : Ctx) s i n hp sp h sid m, c.Is K LK rt S →
    hintTag h = t → HintPre c s i n hp sp h sid m → LoopIn E c s m → Room E s.mem (h.reads + 6) 64 →
    Eventually E.tr (HintPost E c k s h sid m) ⟨m, Host.addrOf (k + hintEntry t)⟩

/-- The op at the pc, `48 pc` bytes past the program's ops. -/
def opAddr (c : Ctx) (pc : Nat) : BitVec 64 := c.ph.ops + BitVec.ofNat 64 (48 * pc)

/-- **At an op handler's entry**, the op `op` at the pc, the loop in `s` (the model past the hints,
the g-power cover and the bytecode count: the state the op runs from): RSP `R` (`On`), the decoded
op in registers (`OpRegs`, over `Ctx.octx`, the count before the dispatch's increment at
`816(%rsp)`), R10 the segment, the iteration's locals; the op's tag and fields (`LK.OpAt`), its 48
bytes the shared reads. -/
structure OpPre [Kraken.Labels] (c : Ctx) (s : LS) (op : Op) (m : MachineData) : Prop where
  on : On c s m
  iter : IterLocals c s.r.pc s.r.fp m.dmem
  pcLt : s.r.pc < c.plan.prog.size
  isOp : c.plan.prog[s.r.pc]? = some op
  regs : OpRegs (c.octx s (opAddr c s.r.pc) (s.r.bytecodeCount s.r.pc - 1) m)
  cnt : WordAt m.dmem (c.slot 816) 8 (s.r.bytecodeCount s.r.pc - 1)
  r10 : reg m .r10 = c.sa
  opBytes : WordAt m.dmem (opAddr c s.r.pc) 1 (opTag op) ∧ c.LK.OpAt m.dmem (opAddr c s.r.pc) op
  opReads : NoWrap (opAddr c s.r.pc) 48 ∧
    ∀ j < 48, c.K.reads (opAddr c s.r.pc + BitVec.ofNat 64 j)
  /-- The segment's own cells lie in the pages (`ModelOk.ownPaged`, the own ranges the start's). -/
  ownPaged : ∀ k, segOwn s.mem.seg k = true → k < pageCells * c.n

/-- **The row an op pushes**, the op `op` run from `s` in `d` to `s'` in `d'`: for every step with
its emit `e` (`runOpE`, `e`'s instruction the op's kind), its row on `e`'s table, the counts and the
bytecode count those before the step (`bytecode_count[pc]` before the dispatch's increment). -/
def OpRow (c : Ctx) (s s' : LS) (op : Op) (d d' : DataMem) : Prop :=
  ∀ prog e, OpIns op e.ins →
    ProverAsm.Model.Execute.runOpE c.plan prog s.ks s.r op s.mem =
      .ok (((s'.r, s'.ks), e), s'.mem) →
    RowNew d d' s.rs s'.rs (tableOf e.ins)
      (rowFields e (ProverAsm.Model.Trace.rowCounts e (ProverAsm.Model.Segments.segCnt s.mem))
        (s.r.bytecodeCount s.r.pc - 1))

/-- **An op handler's end**, the op `op` run from `s`: at the back edge `.LBB520_1545` (9534), the
loop in `s'` whose model is `runOpS`'s (the step not yet counted), at most one row recorded and the
pending counts drained (`OpRows`), its row pushed (`OpRow`), EBP the next pc, the pc and `fp` `u32`s; or at the error exit
with `runOpS` failing, the error owning `eb` (none of the segment's or the loop's blocks or `TABLE`'s
new ones), the segment's own ranges kept; each a `Step`, the fixed locals kept (`KeepsSlots`);
or a stop of the run `E` (`RunCfg.Stp`). -/
def OpPost [Host] (E : RunCfg) (c : Ctx) (k : Nat) (s : LS) (op : Op) (m : MachineData) (st : MachineState) :
    Prop :=
  (KeepsSlots c m st.data ∧
    ((st.pc = Host.addrOf (k + 9534) ∧ ∃ s' : LS, On c s' st.data ∧ Step c s s' [] m st.data ∧
        runOpS c.plan s.ks s.r op s.mem = .ok ((s'.r, s'.ks), s'.mem) ∧
        OpRows s s' ∧ (reg st.data .rbp).toNat % 2 ^ 32 = s'.r.pc ∧ s'.r.pc < 2 ^ 32 ∧
        s'.r.fp < 2 ^ 32 ∧ OpRow c s s' op m.dmem st.data.dmem) ∨
      (st.pc = Host.addrOf (k + 10251) ∧ ∃ (s' : LS) (eb : List Region) (f : Fault),
        On c s' st.data ∧ Step c s s' eb m st.data ∧ ErrAt st.data.dmem c.res eb ∧
        (∀ b ∈ eb, b ∉ s'.h.blocks ++ s'.blocks ++ tableNew s.tb s'.tb) ∧
        runOpS c.plan s.ks s.r op s.mem = .error f ∧ s'.mem.seg.own = s.mem.seg.own))) ∨
  E.Stp st

/-- **Op handler `t`'s obligation** (`Op`'s tag `t`, `.LJTI520_1`'s entry `t`), for `K`, `LK`,
`rt`, `S` and the run `E` as `HintOk`'s: from its entry in `OpPre`, the op's model state `OpModel`, the loop's bytes the run's
(`LoopIn`), room in the segment's lists and in the Keccak steps' list if the run needs it, the machine reaches `OpPost`. -/
def OpOk [Host] (E : RunCfg) (K : WalkKit GPow) (LK : LoopKit) (rt : Runtime) (S : Nat) (t : Nat) : Prop :=
  ∀ k, Placed SegmentsSegment.code k → ∀ (c : Ctx) s op m, c.Is K LK rt S → opTag op = t →
    OpPre c s op m → OpModel s → LoopIn E c s m → Room E s.mem 6 64 → (AnyStop E ∨ s.ks.size ≤ maxSteps) →
    Eventually E.tr (OpPost E c k s op m) ⟨m, Host.addrOf (k + opEntry t)⟩

/-- The handlers: the hints' sixteen and the ops' six. -/
inductive Handler where
  | hint (t : Fin 16)
  | op (t : Fin 6)

/-- **A handler's obligation** under the run `E`. -/
def HandlerOk [Host] (E : RunCfg) (K : WalkKit GPow) (LK : LoopKit) (rt : Runtime) (S : Nat) : Handler → Prop
  | .hint t => HintOk E K LK rt S t
  | .op t => OpOk E K LK rt S t

/-! ## The states of a pass -/

section
variable [Host] (k : Nat) (c : Ctx) (a : Start)

/-- **At the loop's head** with `n` steps: `LoopInv`, EBP the pc, R10 the segment; at
`.LBB520_1` (123) where `pc ≥ ending_pc` (`520(%rsp)`), EAX `fp`, or at `.LBB520_4` (131) where
`pc < ending_pc`. -/
def HeadSt (n : Nat) (st : MachineState) : Prop :=
  ∃ s : LS, LoopInv c a s st.data ∧ s.r.steps = n ∧ (reg st.data .rbp).toNat % 2 ^ 32 = s.r.pc ∧
    reg st.data .r10 = c.sa ∧
    ((st.pc = Host.addrOf (k + 123) ∧ c.plan.prog.size - 1 ≤ s.r.pc ∧
        (reg st.data .rax).toNat % 2 ^ 32 = s.r.fp) ∨
      (st.pc = Host.addrOf (k + 131) ∧ s.r.pc < c.plan.prog.size - 1))

/-- **At the hint loop's body** (`.LBB520_31`, 256), the first `i` hints of the pc's list `l` run
from `s0` to `s`: RSI `i`, R10 the segment; the list's count (`792`), its pointers `lp` (`472`,
`512`); the iteration's locals. -/
def TopSt (s0 : LS) (i : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 256) ∧
  ∃ (s : LS) (l : HintList), i < l.hints.length ∧ Pass c a s0 ∧ c.plan.lists s0.r.pc = some l ∧
    hintsUpTo l.hints i s0.r s0.mem = .ok (s.r, s.mem) ∧ s.ks = s0.ks ∧ HintRows s0 s ∧
    On c s st.data ∧ AccR c a s0 s st.data ∧ IterLocals c s0.r.pc s0.r.fp st.data.dmem ∧
    WordAt st.data.dmem (c.slot 792) 8 l.hints.length ∧
    WordAt st.data.dmem (c.slot 472) 8 (c.lp s0.r.pc).1.toNat ∧
    WordAt st.data.dmem (c.slot 512) 8 (c.lp s0.r.pc).2.toNat ∧
    reg st.data .rsi = BitVec.ofNat 64 i ∧ reg st.data .r10 = c.sa

/-- **At hint handler `hintTag h`'s entry**, the `i`th hint `(h, sid)` of the pc's list `l`, the
first `i` run from `s0` to `s`. -/
def HintSt (s0 : LS) (i : Nat) (st : MachineState) : Prop :=
  ∃ (s : LS) (l : HintList) (h : RHint) (sid : Nat) (hi : i < l.hints.length),
    Pass c a s0 ∧ c.plan.lists s0.r.pc = some l ∧ l.hints[i] = (h, sid) ∧
    hintsUpTo l.hints i s0.r s0.mem = .ok (s.r, s.mem) ∧ s.ks = s0.ks ∧ HintRows s0 s ∧
    HintPre c s i l.hints.length (c.lp s0.r.pc).1 (c.lp s0.r.pc).2 h sid st.data ∧
    AccR c a s0 s st.data ∧ st.pc = Host.addrOf (k + hintEntry (hintTag h))

/-- **At the hint loop's next hint** (`.LBB520_30`, 250), the first `i + 1` hints of the pc's list
`l` run from `s0` to `s`. -/
def NextSt (s0 : LS) (i : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 250) ∧
  ∃ (s : LS) (l : HintList), i < l.hints.length ∧ Pass c a s0 ∧ c.plan.lists s0.r.pc = some l ∧
    hintsUpTo l.hints (i + 1) s0.r s0.mem = .ok (s.r, s.mem) ∧ s.ks = s0.ks ∧ HintRows s0 s ∧
    On c s st.data ∧ AccR c a s0 s st.data ∧ IterLocals c s0.r.pc s0.r.fp st.data.dmem ∧
    HintLoop c i l.hints.length (c.lp s0.r.pc).1 (c.lp s0.r.pc).2 st.data.dmem

/-- **At the op's dispatch** (`.LBB520_806`, 4470), every hint of the pc run from `s0` to `s`
(which keeps the pc, `fp` and the step count), R10 the segment. -/
def DispSt (s0 : LS) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 4470) ∧
  ∃ s : LS, Pass c a s0 ∧
    (c.plan.hintsAt s0.r.pc).foldlM hintStepS s0.r s0.mem = .ok (s.r, s.mem) ∧ s.ks = s0.ks ∧
    HintRows s0 s ∧ On c s st.data ∧
    AccR c a s0 s st.data ∧ IterLocals c s0.r.pc s0.r.fp st.data.dmem ∧ reg st.data .r10 = c.sa

/-- **At op handler `opTag op`'s entry**: the hints of the pc run from `s0` to `(r1, m1)`, which
keep the rows and the pending counts, the op `op` the pc's, the loop in `s`, the op's state
(`opFrom`). -/
def OpSt (s0 : LS) (st : MachineState) : Prop :=
  ∃ (s : LS) (m1 : SegMem GPow) (r1 : Run) (op : Op), Pass c a s0 ∧
    (c.plan.hintsAt s0.r.pc).foldlM hintStepS s0.r s0.mem = .ok (r1, m1) ∧
    m1.seg.rows = s0.mem.seg.rows ∧ m1.seg.pending = s0.mem.seg.pending ∧
    m1.seg.nbump = s0.mem.seg.nbump ∧
    c.plan.prog[r1.pc]! = op ∧ (s.mem, s.r) = opFrom m1 r1 ∧ s.ks = s0.ks ∧
    OpPre c s op st.data ∧ AccR c a s0 s st.data ∧ st.pc = Host.addrOf (k + opEntry (opTag op))

/-- **At the back edge** (`.LBB520_1545`, 9534): the pass from `s0` run, the loop in `s` but for
the step count (`s0`'s, which the back edge counts); EBP the next pc; the rows at most the steps
counted, the pending counts drained, the segment's own ranges the start's, its cache sound (`MemOk`), the bytecode counts at
most the steps counted. -/
def BackSt (s0 : LS) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 9534) ∧
  ∃ s : LS, Pass c a s0 ∧ Rel c a { s with r := { s.r with steps := s0.r.steps + 1 } } ∧
    On c s st.data ∧ AccR c a { s with r := { s.r with steps := s0.r.steps + 1 } } s st.data ∧
    s.r.steps = s0.r.steps ∧
    (reg st.data .rbp).toNat % 2 ^ 32 = s.r.pc ∧ s.r.pc < 2 ^ 32 ∧ s.r.fp < 2 ^ 32 ∧
    (∀ t, s.mem.seg.rows t ≤ s0.r.steps + 1) ∧ Drained s ∧ s.mem.seg.own = a.x0.2.2.1.own ∧ MemOk a s.r s.mem ∧
    (∀ i, s.r.bytecodeCount i ≤ s0.r.steps + 1) ∧
    CountsFit (cellBumps * (maxSteps - (s0.r.steps + 1))) s.mem

/-- **At the write-back** (`.LBB520_1592`, 9971): the model's walk from the loop's state `s` returns
`b` there; EAX the pc, ECX `fp`, BL `b` (`0` from the halt, `1` from the stop). -/
def ExitSt (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 9971) ∧
  ∃ (s : LS) (b : Bool), On c s st.data ∧ AccR c a s s st.data ∧ Rel c a s ∧
    s.mem.seg.own = a.x0.2.2.1.own ∧
    Walk (segInterp c.plan) c.stop (xOf a s) (.ok (b, xOf a s)) ∧ s.r.pc < 2 ^ 32 ∧
    s.r.fp < 2 ^ 32 ∧ (reg st.data .rax).toNat % 2 ^ 32 = s.r.pc ∧
    (reg st.data .rcx).toNat % 2 ^ 32 = s.r.fp ∧
    (reg st.data .rbx).toNat % 2 ^ 8 = (if b then 1 else 0)

/-- **At the error exit** (`.LBB520_1616`, 10251): the result an error owning `eb`, none of the
segment's or the loop's blocks or `TABLE`'s new ones, the model's walk from the start failing, the
segment's own ranges the start's. -/
def ErrSt (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 10251) ∧
  ∃ (s : LS) (eb : List Region), On c s st.data ∧ Acc c a s eb st.data ∧
    ErrAt st.data.dmem c.res eb ∧ (∃ e, Walk (segInterp c.plan) c.stop a.x0 (.error e)) ∧
    (∀ b ∈ eb, b ∉ s.h.blocks ++ s.blocks ++ tableNew a.tb0 s.tb) ∧ s.mem.seg.own = a.x0.2.2.1.own

/-- **Returned** from the walk, `SegWalkPost` holding. -/
def Ret (st : MachineState) : Prop :=
  st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧
    SegWalkPost c.K c.rt c.S a.σ0 c.plan a.x0 c.stop c.pg c.pgt c.ga c.n a.bl0 c.m0 st.data

end

/-! ## The loop's own code -/

/-- **The prologue's obligation** (`Pieces.entry`): with the walk's frame and a callee's return
slot in its stack, from `SegWalkPre` with the call's bytes the run's (`WalkIn`), the loop's head with the start's steps, the context and the
start the entry's. -/
def EntryOk [Host] (E : RunCfg) (K : WalkKit GPow) (LK : LoopKit) (rt : Runtime) (S : Nat) (k : Nat) : Prop :=
  walkFrame + 8 ≤ S →
  ∀ σ plan x stop pg pgt ga n bl m, SegWalkPre K rt S σ plan x stop pg pgt ga n bl m → WalkIn E K rt S x pg pgt ga n m → WalkModel plan stop x →
    (AnyStop E ∨ ProverAsm.Model.Segments.WalkRoom plan x) →
    Eventually E.tr (fun st ↦ E.Stp st ∨ ∃ (c : Ctx) (tb : Option GPowHdr),
      c.Is K LK rt S ∧ c.m0 = m ∧ c.plan = plan ∧ c.stop = stop ∧ c.pg = pg ∧ c.pgt = pgt ∧
      c.ga = ga ∧ c.n = n ∧ CallIn E c ⟨σ, x, bl, tb⟩ ∧ HeadSt k c ⟨σ, x, bl, tb⟩ x.2.1.steps st) ⟨m, Host.addrOf k⟩

/-- **The loop's own code**, its code at `k`, under the run `E`, which holds the call's bytes (`CallIn`): from each state the next, or a stop of `E`.

- `entry`: the prologue (directives 1 to 122), from the walk's entry to the head (`EntryOk`);
- `head`: the head's tests (the halt, `HaltOutsideMain`, the stop, the step limit, the segment
  given up) to the write-back, the error exit (through `ExecError::new`), or a pass's first state
  (the hint loop's body, or the dispatch where the pc has no hints);
- `top`: the hint loop's body to the hint's handler (`.LJTI520_0`);
- `next`: the hint loop's next hint, or the dispatch;
- `disp`: the dispatch (the g-power cover, the bytecode count) to the op's handler (`.LJTI520_1`);
- `back`: the back edge to the head, the step counted;
- `exit`: the write-back, the run's parts back in place, returned;
- `err`: the error exit, the taken parts and the rows freed, returned. -/
structure Pieces [Host] (E : RunCfg) (K : WalkKit GPow) (LK : LoopKit) (rt : Runtime) (S : Nat) (k : Nat) :
    Prop where
  entry : EntryOk E K LK rt S k
  head : ∀ (c : Ctx) a n st, c.Is K LK rt S → CallIn E c a → HeadSt k c a n st →
    Eventually E.tr (fun st ↦ ExitSt k c a st ∨ ErrSt k c a st ∨ E.Stp st ∨
      ∃ s0 : LS, s0.r.steps = n ∧ (TopSt k c a s0 0 st ∨ DispSt k c a s0 st)) st
  top : ∀ (c : Ctx) a s0 i st, c.Is K LK rt S → CallIn E c a → TopSt k c a s0 i st →
    Eventually E.tr (fun st ↦ HintSt k c a s0 i st ∨ E.Stp st) st
  next : ∀ (c : Ctx) a s0 i st, c.Is K LK rt S → CallIn E c a → NextSt k c a s0 i st →
    Eventually E.tr
      (fun st ↦ TopSt k c a s0 (i + 1) st ∨ DispSt k c a s0 st ∨ E.Stp st) st
  disp : ∀ (c : Ctx) a s0 st, c.Is K LK rt S → CallIn E c a → DispSt k c a s0 st →
    Eventually E.tr (fun st ↦ OpSt k c a s0 st ∨ E.Stp st) st
  back : ∀ (c : Ctx) a s0 st, c.Is K LK rt S → CallIn E c a → BackSt k c a s0 st →
    Eventually E.tr (fun st ↦ HeadSt k c a (s0.r.steps + 1) st ∨ E.Stp st) st
  exit : ∀ (c : Ctx) a st, c.Is K LK rt S → CallIn E c a → ExitSt k c a st →
    Eventually E.tr (fun st ↦ Ret c a st ∨ E.Stp st) st
  err : ∀ (c : Ctx) a st, c.Is K LK rt S → CallIn E c a → ErrSt k c a st →
    Eventually E.tr (fun st ↦ Ret c a st ∨ E.Stp st) st

end

end ProverX64V3Clmul.Execute.SegWalk.Loop
