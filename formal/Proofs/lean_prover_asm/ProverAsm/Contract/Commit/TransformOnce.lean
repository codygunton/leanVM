module

public import ProverAsm.Contract.Commit.CallerMem
public import ProverAsm.Contract.Commit.SinkOnce
import ProverAsm.Heavy

/-!
# `transform`'s contract for a sink with a split initializer

The trusted `TransformPre` asks for the sink's code between the threads as `SinkAdmissible`. For the Merkle sink this is
not provable, for two reasons:

- `SinkCodeSteps.start` admits a call whose stack holds bytes where the job's model keeps its heap. Two such calls can
  make `excl` false (`sinkCodeSteps_stack_conflict`, `Keep/SinkConflict.lean`).
- `SinkCodeSteps` takes a call of `Once::call` as one step. So `excl` is false for two calls that could both allocate.

Here is a contract of `transform` that asks for the sink's code in the form that the pool's machine uses
(`SinkStepsRealizedOnce`), for the calls whose stacks are off a set `Bad` of bytes. For the Merkle sink `Bad` is the
hole (`InHole`), where the model's flags are.

- `SinkAdmissibleOnce Bad Ro`: the claims are linearizable, the sink's code realizes their steps, and what it writes of
  the job's bytes is off `Ro`.
- `dispatchRo`: the read-only bytes of the pool's threads and of `transform`'s vtables. `transform` uses it as `Ro`.
- `TransformPreOnce Bad`: `transform`'s own stack is off `Bad` and off the job's `Fresh`, the job's bytes are off what
  the pool's code uses, the clauses of `TransformPre` that do not speak of the sink's code,
  `SinkAdmissibleOnce Bad`, and what the call needs of its caller's memory (`CallerMem`).
- `ExactPlanAt`: the plan in `transform`'s result, by the number of threads and the sizes.
- `TransformSpecOnce Bad`: `transform`'s contract with this precondition and `TransformPost`, and at the return the hole left alone
  (`HoleKept`) and the exact plan, which `TransformPost` does not say. `transform_once`
  (`ProverX64V3Clmul/Ntt/Transform/Whole.lean`) proves it from the placed code. `codeSteps_of_sink` (`SinkPool.lean`)
  is the step from the sink's code to the pool's machine for it.

`TransformPre` reads the sink's stack `Ss` only in the sink's code steps. At `Ss = 2 ^ 64` no call starts, so there only
the model's fields are left (`sinkStepsRealized_model`). So a caller proves the other clauses of `TransformPre` at that
`Ss`, by the theorems for each `Ss`.
-/

namespace ProverAsm.Contract.Commit

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

/-- **With `2 ^ 64` bytes of stack no call starts**, so the trusted steps there are facts of the model: its
representation, and the cut of the claims' steps into blocks and segments. -/
theorem sinkStepsRealized_model [Kraken.Labels] {exe : Executable} {rt : Runtime} {sink : Sink} {j : SinkJob}
    {J : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)} {T n first k : Nat} {blk : Nat → List K}
    {L : DataMem → List (BitVec 64 × Nat)} {O : List (BitVec 64 × Nat)} {Loc : Type}
    {steps : Claim → List (DataMem × Loc → DataMem × Loc)}
    {bsteps : Claim → Nat → List (DataMem × Loc → DataMem × Loc)} {l0 : Claim → Loc} {Pre : DataMem → Prop}
    {Same : DataMem → DataMem → Prop} {Rep : DataMem → DataMem × (Claim → Loc) → Prop} {Bl : Claim → Nat → Loc → Prop}
    {segs : Claim → Nat → List (List (DataMem × Loc → DataMem × Loc))}
    (init : ∀ d, Pre d → Rep d (d, l0))
    (reads : ∀ M M' s, Rep M s → (∀ q, JobByte J H M q → M'.get? q = M.get? q) → Rep M' s)
    (final : ∀ M s, Rep M s → ∃ d, Same d s.1 ∧ ∀ q, JobByte J H M q → M.get? q = d.get? q)
    (split : ∀ c, steps c = (List.range' c.start (c.stop - c.start)).flatMap (bsteps c))
    (bl0 : ∀ c, Bl c c.start (l0 c)) (flat : ∀ c i, (segs c i).flatten = bsteps c i) :
    SinkStepsRealized exe rt (2 ^ 64) sink j J H T n first k blk L O steps l0 Pre Same :=
  ⟨bsteps, Rep, Bl, fun _ _ _ _ _ _ _ ↦ False, fun _ _ _ _ _ _ _ ↦ False, segs, fun _ _ _ _ _ _ _ ↦ False,
    { init := init, reads := reads, final := final, split := split, bl0 := bl0, flat := flat
      start := fun _ _ _ m0 _ _ _ _ hc ↦ absurd (rspOf m0).isLt (Nat.not_lt.mpr hc.1.1.1)
      rep := fun _ _ _ _ _ _ _ h ↦ False.elim h
      seg := fun _ _ _ _ _ _ _ _ _ h ↦ False.elim h
      wrIn := fun _ _ _ _ _ _ _ h ↦ False.elim h
      excl := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h ↦ False.elim h
      atomicOnly := fun _ _ _ _ _ _ _ _ h ↦ False.elim h
      keep := fun _ _ _ _ _ _ _ _ _ h ↦ False.elim h
      stable := fun _ _ _ _ _ _ _ _ _ h ↦ False.elim h
      done := fun _ _ _ _ _ _ h ↦ False.elim h }⟩

/-- **The window's claims are linearizable, and the sink's code realizes their steps** for the calls whose stacks are
off `Bad`, the initializer's call split: the second branch of `SinkAdmissible` at `transform`'s arguments `a` (the block
log of `a` and `T`, the rows of the lane), with `SinkStepsRealizedOnce Bad` in place of `SinkStepsRealized`. `W` are the
`Once` words. What the sink writes of the job's bytes is off `Ro`. -/
def SinkAdmissibleOnceTo [Kraken.Labels] (StpS : MachineState → Prop) (Bad Ro : BitVec 64 → Prop) (exe : Executable) (rt : Runtime) (Ss T : Nat)
    (a : TransformArgs) (j : SinkJob) (J : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat)) : Prop :=
  let k := a.blockLog T
  let blk := blockRows a.N a.start a.numNtts k a.lane
  let Pre := j.Ready a.firstRow a.windowRows k blk
  let n := a.windowRows / 2 ^ k
  ∃ (Loc : Type) (steps : Claim → List (DataMem × Loc → DataMem × Loc)) (l0 : Claim → Loc)
    (L : DataMem → List (BitVec 64 × Nat)) (W : BitVec 64 → Prop),
    Linearizable Pre j.Same steps l0 (claimEff (a.blockEff j k)) T ∧
    ReadySteps Pre j.Inv l0 (a.claimReady j k) steps n ∧ (∀ d, AlignedWords (L d)) ∧
    SinkStepsRealizedOnceTo StpS Bad Ro exe rt Ss a.sink j J H T n a.firstRow k blk L W steps l0 Pre j.Same

/-- `SinkAdmissibleOnceTo` with each stop entry as a stop. -/
abbrev SinkAdmissibleOnce [Kraken.Labels] := SinkAdmissibleOnceTo AtStop

/-- **The read-only bytes that the code of `transform`'s dispatches reads**: with two threads or more the words that a
worker's start only reads (`ThreadRo`), and the `call` slots of `transform`'s vtables. -/
def dispatchRo [Kraken.Labels] (T : Nat) (q : BitVec 64) : Prop :=
  (2 ≤ T ∧ ThreadRo q) ∨ ∃ v ∈ transformVtables, InRange (addrOf v.1 + BitVec.ofNat 64 vtableCall) 8 q

/-- **What a dispatch of `transform` needs of its entry `m`** and `TransformPre` does not say, `S` its bytes of stack:

- `scr`: no worker's scratch, its line with it, is on the stack;
- `vt`: with two threads or more, the `call` slot of each vtable of `transform` is off all that the call and the pool's
  threads write: the runtime's memory, the stack, the scratches, the source's record, the pool's memory, `LateMem`. -/
structure DispatchOff [Kraken.Labels] (S : Nat) (σ : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches)
    (m : MachineData) : Prop where
  scr : ∀ q, InRegions (sc.regions T) q → ¬ scratchRet m S q
  vt : 2 ≤ T → ∀ v ∈ transformVtables, ∀ q, InRange (addrOf v.1 + BitVec.ofNat 64 vtableCall) 8 q →
    ¬ σ.own q ∧ ¬ scratchRet m S q ∧ ¬ InRegions (sc.regions T) q ∧ ¬ InRange (reg m .r8) 32 q ∧
      ¬ PoolMem pool wp T m.dmem q ∧ ¬ LateMem σ T sc.tbs q

/-- **What a dispatch of the sink's claims needs of the entry `m`** and `TransformPre` does not say, for the job `j`
with its bytes `J` and its heap `H`:

- `cells`: no byte of a worker's `SCRATCH` cell is in the job's `Fresh`;
- `slot`: the `call` slot of the sink's vtable is off the stack, none of the runtime's, in no GOT slot, in no worker's
  scratch, none of the pool's bytes, and in no block of the job's heap or of its `Fresh`;
- `slotArgs`: that slot is not in the window's words, and not in the source's record;
- `window`: no `call` slot of a vtable of `transform` is in the window's words;
- `result`, `source`: the result and the source's record, which `transform` writes, are not of the job, and not of its
  `Fresh`;
- `inputs`: the table, `transform`'s read-only tables and `SCRATCH`'s `tls_index`, which the claims read, are not of the
  job, and not of its `Fresh`;
- `got`: no GOT slot of the runtime's is of its `Fresh`. -/
structure JobOff [Kraken.Labels] (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (a : TransformArgs) (j : SinkJob) (J : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat)) (m : MachineData) :
    Prop where
  cells : ∀ i < T, ∀ q, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q → ¬ j.Fresh q
  slot : ∀ q, InRange (a.sink.vtable + BitVec.ofNat 64 vtableCall) 8 q → ¬ scratchRet m S q ∧ ¬ σ.own q ∧
    GotApart q 1 ∧ ¬ InRegions (sc.regions T) q ∧
      ¬ (DispatchReads pool wp T cell m.dmem q ∨ WorkerMem σ wp T sc.tbs m.dmem q) ∧ ¬ HeapAt H m.dmem q ∧ ¬ j.Fresh q
  slotArgs : ∀ q, InRange (a.sink.vtable + BitVec.ofNat 64 vtableCall) 8 q →
    ¬ InRange a.w (8 * (a.windowRows * a.numNtts)) q ∧ ¬ InRange (reg m .r8) 32 q
  window : ∀ v ∈ transformVtables, ∀ q, InRange (addrOf v.1 + BitVec.ofNat 64 vtableCall) 8 q →
    ¬ InRange a.w (8 * (a.windowRows * a.numNtts)) q
  result : ∀ q, InRange (reg m .rdi) 48 q → ¬ JobByte J H m.dmem q ∧ ¬ j.Fresh q
  source : ∀ q, InRange (reg m .r8) 32 q → ¬ JobByte J H m.dmem q ∧ ¬ j.Fresh q
  inputs : ∀ ev tb, NttAt m.dmem (reg m .rsi) ev tb a.N → ∀ q,
    InRegions (nttRegions (reg m .rsi) ev tb a.N ++ ProverAsm.Statement.tableRegions transformTables ++
      [(addrOf scratchTlsIndexLabel, 16)]) q → ¬ JobByte J H m.dmem q ∧ ¬ j.Fresh q
  got : ∀ l ∈ runtimeSyms, ∀ q, InRange (gotAddr l) 8 q → ¬ j.Fresh q

/-- **The sink's job against `IN_TASK`**, the dispatcher's byte `it`, which `transform` sets while a job runs:

- `slot`: the `call` slot of the sink's vtable is not of the job's bytes `J` (`JobOff.slot` has its heap);
- `slotIt`: that slot does not hold `it`;
- `inTask`: `it` is not of the job, and not of its `Fresh`;
- `clear`: `it` is `0`. -/
structure InTaskOff (it : BitVec 64) (a : TransformArgs) (j : SinkJob) (J : BitVec 64 → Prop)
    (H : DataMem → List (BitVec 64 × Nat)) (m : MachineData) : Prop where
  slot : ∀ q, InRange (a.sink.vtable + BitVec.ofNat 64 vtableCall) 8 q → ¬ J q
  slotIt : ∀ q, InRange (a.sink.vtable + BitVec.ofNat 64 vtableCall) 8 q → q ≠ it
  inTask : ¬ JobByte J H m.dmem it ∧ ¬ j.Fresh it
  clear : m.dmem.get? it = some 0

/-- **`TransformPre` for a sink with a split initializer**: `transform`'s stack is off `Bad` and off the job's `Fresh`,
the job's bytes are off what the pool's code uses, `TransformPre` holds at some stack `Ss'` of the sink, and the sink's
code is realized at the real `Ss` (`SinkAdmissibleOnce`).

`TransformPre` does not say these facts of the job's bytes, and the pool needs them (`TrampOk.job`, `TrampOk.fix`):

- no byte of the job, its heap with it, is one that a worker's start writes (`LateMem`);
- no byte of the job's heap is one that a dispatch reads, or in `dispatchRo`;
- the same three facts for the job's `Fresh`: a block that the sink puts in the job's heap lies there, and the contract
  of the sink does not say that the block was not live at the dispatch's entry;
- two memories that `Same` relates are the same off the job's bytes, `Fresh` and the scratches' cells;
- the scratches are off the stack, and the vtables off all that is written (`DispatchOff`);
- the scratches' cells, the sink's vtable, the result, the source's record and what the claims read against the job
  (`JobOff`);
- the dispatcher's `IN_TASK` byte is `0`, off the job and off the sink's vtable (`InTaskOff`);
- the stack argument, `IN_TASK`'s byte and the read-only data are off all that the call may write (`CallerMem`);
- no byte of the job that the sink writes is in `dispatchRo` (`SinkWrites`). The job's bytes also hold the GOT slot of
  `__errno_location`, which is in `ThreadRo`, so this is false for the whole job.

`TransformPre` does not say that the stack is off `Fresh`. The pool needs it: a block that a call of the sink puts in
the job's heap lies in `Fresh`, and it must be off the claims' stacks (`TrampOk.job`).

`TransformPre` reads `Ss'` only in `SinkAdmissible`, so a proof of `TransformSpecOnce` gets from it the clauses that do
not speak of the sink's stack, and nothing about the real `Ss`. In particular `Ss'` can be so large that its steps say
nothing of the sink's code. About the real `Ss` the proof gets three things:

- `transform`'s own stack is there: `RtPre` with its `S` bytes (`StackOk`), as in `TransformPre`;
- the sink's contract for a call alone, `SinkSpec rt Ss`, a premise of `TransformSpecOnce`;
- the sink's code between the threads, `SinkAdmissibleOnce` at `Ss`.

No clause bounds `Ss` against `S`, here or in `TransformPre`. That bound is a premise of the proof of the contract. -/
def TransformPreOnceTo [Kraken.Labels] (StpS : MachineState → Prop) (Bad : BitVec 64 → Prop) (exe : Executable) (rt : Runtime) (S Ss : Nat)
    (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (a : TransformArgs) (j : SinkJob)
    (J : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat)) (m : MachineData) : Prop :=
  (∀ q, scratchRet m S q → ¬ Bad q ∧ ¬ j.Fresh q) ∧
    (∀ q, JobByte J H m.dmem q → ¬ (2 ≤ T ∧ LateMem σ T sc.tbs q)) ∧
    (∀ q, HeapAt H m.dmem q → ¬ DispatchReads pool wp T cell m.dmem q ∧ ¬ dispatchRo T q) ∧
    (∀ q, j.Fresh q → ¬ DispatchReads pool wp T cell m.dmem q ∧ ¬ dispatchRo T q ∧
      ¬ (2 ≤ T ∧ LateMem σ T sc.tbs q)) ∧
    (∀ d d', j.Same d d' → ∀ q, ¬ J q → ¬ j.Fresh q →
      ¬ (∃ i < T, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q) → d.get? q = d'.get? q) ∧
    DispatchOff S σ T pool wp sc m ∧ JobOff S σ T pool wp cell sc a j J H m ∧
    InTaskOff (sc.tbs 0 + addrOf inTaskDtpoffLabel) a j J H m ∧
    (∃ Ss', TransformPre exe rt S Ss' σ T pool wp cell sc a j J H m) ∧
    SinkAdmissibleOnceTo StpS Bad (dispatchRo T) exe rt Ss T a j J H ∧
    CallerMem S σ T pool wp cell sc a (sc.tbs 0 + addrOf inTaskDtpoffLabel) m

/-- `TransformPreOnceTo` with each stop entry as a stop. -/
abbrev TransformPreOnce [Kraken.Labels] := TransformPreOnceTo AtStop

/-- **The plan that an encode returns** in its result at `res`, for `T` threads: `deep_start`, `max_g`, and the defer
flag, which is set if the deep layers are some but not all of them. -/
def ExactPlanAt (T : Nat) (a : TransformArgs) (res : BitVec 64) (d : DataMem) : Prop :=
  let deep := planDeepStart T a.N a.numNtts a.start
  UsizeAt d (off res 24) deep ∧ UsizeAt d (off res 32) (planFit (2 ^ 17) a.numNtts) ∧
    BytesAt d (off res 40) [if 0 < deep ∧ deep < a.N then 1 else 0]

/-- **`transform`'s contract for a sink with a split initializer**: from `TransformPreOnce Bad` to `TransformPost`, and
at the return the hole left alone and the exact plan. `Bad` must be inside the hole for it, as the pool keeps the claims' stacks off the
hole (`Placed.new`) or in the stack of `drain`. -/
def TransformSpecOnce [Host] (Bad : BitVec 64 → Prop) (rt : Runtime) (S Ss : Nat) (cell tb : BitVec 64) (off : Nat) :
    Prop :=
  ∀ σ T pool wp (sc : Scratches) a (j : SinkJob) J H, sc.tbs 0 = tb → sc.off = off →
    SinkSpec rt Ss a.sink j J H →
    j.Steps → j.Composes J H → (∀ p, InRange a.w (8 * (a.windowRows * a.numNtts)) p → ¬ j.Fresh p) →
    SpecOrStop (Kraken.label! transformLabel) (TransformPreOnce Bad Host.exe rt S Ss σ T pool wp cell sc a j J H)
      fun m m' ↦ TransformPost rt S σ T pool wp cell sc a j H m m' ∧ HoleKept m m' ∧ ExactPlanAt T a (reg m .rdi) m'.dmem

end

#guard_axioms sinkStepsRealized_model

end ProverAsm.Contract.Commit
