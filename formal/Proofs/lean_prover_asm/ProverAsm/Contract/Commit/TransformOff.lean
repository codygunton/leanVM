module

public import Bridge.ProverAsm.Statement.Commit.X64
import ProverAsm.Heavy

/-!
# `transform`'s contract for sink calls whose stacks are off a set of bytes

`SinkCodeSteps.start` admits a call of the sink whose stack holds bytes where the job's model keeps its heap. Two such
calls can make `excl` false (`sinkCodeSteps_stack_conflict`, `Keep/SinkConflict.lean`). Here is a contract of
`transform` that asks less of the sink: its calls have stacks off the set `Bad`. For the Merkle sink `Bad` is
the hole (`InHole`), where the model's flags are.

- `SinkCodeStepsOff Bad`: `SinkCodeSteps`, but `start` has one more premise, the call's stack is off `Bad`. The other
  fields are the trusted ones: they read of the job only `Fresh`, so `SinkCodeSteps` at a job with no `Pre`
  (`SinkJob.noStart`) is these fields and an empty `start`.
- `SinkAdmissibleOff Bad`: the part of `SinkAdmissible` that speaks of the claims' steps, with `SinkCodeStepsOff Bad`.
- `TransformPreOff Bad`: `transform`'s own stack is off `Bad`, and `TransformPre`, or `TransformPre` with the sink's
  code realized by `SinkCodeStepsOff Bad`.
- `TransformSpecOff Bad`: `TransformSpec` with this precondition.

`transformSpec_of_off`: the contract for the empty `Bad` gives `TransformSpec`, with its trusted text. No proof of
`TransformSpecOff` is here: it is `transform`'s own obligation, and it is open. `Bad` must be inside the hole for it, as
the pool keeps the claims' stacks off the hole (`Placed.new`) or in the stack of `drain`.

`TransformPre` reads the sink's stack `Ss` only in the sink's code steps. At `Ss = 2 ^ 64` no call starts, so there the
steps say nothing of the code (`SinkStepsRealizedOff.noCall`). So a caller that has only `SinkCodeStepsOff` proves the
other clauses of `TransformPre` at that `Ss`, by the theorems for each `Ss`.

Not here: the owner of the `OnceLock`'s bytes, on which `SinkCodeSteps.excl` is false for two calls that could both
allocate. A second change of the fields has its place in `SinkCodeStepsOff`.
-/

namespace ProverAsm.Contract.Commit

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

/-- The job `j` with no block ready: no call of it starts. -/
def _root_.ProverAsm.Statement.Commit.X64.SinkJob.noStart (j : SinkJob) : SinkJob :=
  { j with Pre := fun _ _ _ ↦ False }

/-! ## The sink's steps -/

/-- **`SinkCodeSteps` for the calls whose stacks are off `Bad`**: its fields but `start`, and `start` with the premise
that no byte of the call's stack and return address is in `Bad`. -/
def SinkCodeStepsOff [Kraken.Labels] (Bad : BitVec 64 → Prop) (exe : Executable) (rt : Runtime) (S : Nat) (sink : Sink)
    (j : SinkJob) (J : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat)) (T n first k : Nat) (blk : Nat → List K)
    (L : DataMem → List (BitVec 64 × Nat)) (O : List (BitVec 64 × Nat)) {Loc : Type}
    (steps : Claim → List (DataMem × Loc → DataMem × Loc))
    (bsteps : Claim → Nat → List (DataMem × Loc → DataMem × Loc)) (l0 : Claim → Loc)
    (Pre : DataMem → Prop) (Same : DataMem → DataMem → Prop)
    (Rep : DataMem → DataMem × (Claim → Loc) → Prop) (Bl : Claim → Nat → Loc → Prop)
    (Rd Wr : Claim → Nat → RtState → MachineData → Nat → DataMem × (Claim → Loc) → BitVec 64 → Prop)
    (segs : Claim → Nat → List (List (DataMem × Loc → DataMem × Loc)))
    (At : Claim → Nat → RtState → MachineData → Nat → MachineState → DataMem × (Claim → Loc) → Prop) : Prop :=
  SinkCodeSteps exe rt S sink j.noStart J H T n first k blk L O steps bsteps l0 Pre Same Rep Bl Rd Wr segs At ∧
    ∀ c i σ m0 s, ClaimOf T n c → c.start ≤ i → i < c.stop →
      SinkCallAt rt S sink J H σ (first + i * 2 ^ k) (blk (first + i * 2 ^ k)) m0 →
      RtFresh j σ m0.dmem → (∀ q, scratchRet m0 S q → ¬ Bad q) →
      Rep m0.dmem s → Bl c i (s.2 c) → j.Inv s.1 → j.Pre (first + i * 2 ^ k) (blk (first + i * 2 ^ k)) s.1 →
      ¬ j.Done s.1 (first + i * 2 ^ k) → j.Fits k (first + i * 2 ^ k) (blk (first + i * 2 ^ k)).length s.1 →
      At c i σ m0 0 ⟨m0, sink.entry⟩ s

/-- `SinkStepsRealized` with `SinkCodeStepsOff`. -/
def SinkStepsRealizedOff [Kraken.Labels] (Bad : BitVec 64 → Prop) (exe : Executable) (rt : Runtime) (S : Nat)
    (sink : Sink) (j : SinkJob) (J : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat)) (T n first k : Nat)
    (blk : Nat → List K) (L : DataMem → List (BitVec 64 × Nat)) (O : List (BitVec 64 × Nat)) {Loc : Type}
    (steps : Claim → List (DataMem × Loc → DataMem × Loc)) (l0 : Claim → Loc) (Pre : DataMem → Prop)
    (Same : DataMem → DataMem → Prop) : Prop :=
  ∃ bsteps Rep Bl Rd Wr segs At, SinkCodeStepsOff Bad exe rt S sink j J H T n first k blk L O steps bsteps l0 Pre
    Same Rep Bl Rd Wr segs At

section
variable [Kraken.Labels] {Bad : BitVec 64 → Prop} {exe : Executable} {rt : Runtime} {S : Nat} {sink : Sink}
  {j : SinkJob} {J : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)} {T n first k : Nat}
  {blk : Nat → List K} {L : DataMem → List (BitVec 64 × Nat)} {O : List (BitVec 64 × Nat)} {Loc : Type}
  {steps : Claim → List (DataMem × Loc → DataMem × Loc)} {l0 : Claim → Loc} {Pre : DataMem → Prop}
  {Same : DataMem → DataMem → Prop}

/-- The trusted steps are steps off each `Bad`. -/
theorem SinkStepsRealizedOff.of_all
    (h : SinkStepsRealized exe rt S sink j J H T n first k blk L O steps l0 Pre Same) :
    SinkStepsRealizedOff Bad exe rt S sink j J H T n first k blk L O steps l0 Pre Same := by
  obtain ⟨bsteps, Rep, Bl, Rd, Wr, segs, At, h⟩ := h
  exact ⟨bsteps, Rep, Bl, Rd, Wr, segs, At,
    { init := h.init, reads := h.reads, final := h.final, split := h.split, bl0 := h.bl0, flat := h.flat
      start := fun _ _ _ _ _ _ _ _ _ _ _ _ _ hp ↦ False.elim hp
      rep := h.rep, seg := h.seg, wrIn := h.wrIn, excl := h.excl, atomicOnly := h.atomicOnly, keep := h.keep
      stable := h.stable, done := h.done },
    fun c i σ m0 s h1 h2 h3 h4 h5 _ ↦ h.start c i σ m0 s h1 h2 h3 h4 h5⟩

/-- **With `2 ^ 64` bytes of stack no call starts**, so the steps off `Bad` give the trusted steps there: only the
model's fields are left. -/
theorem SinkStepsRealizedOff.noCall
    (h : SinkStepsRealizedOff Bad exe rt S sink j J H T n first k blk L O steps l0 Pre Same) :
    SinkStepsRealized exe rt (2 ^ 64) sink j J H T n first k blk L O steps l0 Pre Same := by
  obtain ⟨bsteps, Rep, Bl, _, _, segs, _, h, -⟩ := h
  exact ⟨bsteps, Rep, Bl, fun _ _ _ _ _ _ _ ↦ False, fun _ _ _ _ _ _ _ ↦ False, segs, fun _ _ _ _ _ _ _ ↦ False,
    { init := h.init, reads := h.reads, final := h.final, split := h.split, bl0 := h.bl0, flat := h.flat
      start := fun _ _ _ m0 _ _ _ _ hc ↦ absurd (rspOf m0).isLt (Nat.not_lt.mpr hc.1.1.1)
      rep := fun _ _ _ _ _ _ _ h ↦ False.elim h
      seg := fun _ _ _ _ _ _ _ _ _ h ↦ False.elim h
      wrIn := fun _ _ _ _ _ _ _ h ↦ False.elim h
      excl := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h ↦ False.elim h
      atomicOnly := fun _ _ _ _ _ _ _ _ h ↦ False.elim h
      keep := fun _ _ _ _ _ _ _ _ _ h ↦ False.elim h
      stable := fun _ _ _ _ _ _ _ _ _ h ↦ False.elim h
      done := fun _ _ _ _ _ _ h ↦ False.elim h }⟩

end

/-! ## `transform`'s contract -/

/-- **The window's claims are linearizable, and the sink's code realizes their steps for the calls whose stacks are off
`Bad`**: the second branch of `SinkAdmissible` at `transform`'s arguments `a` (the block log of `a` and `T`, the rows of
the lane), with `SinkStepsRealizedOff Bad` in place of `SinkStepsRealized`. -/
def SinkAdmissibleOff [Kraken.Labels] (Bad : BitVec 64 → Prop) (exe : Executable) (rt : Runtime) (Ss T : Nat)
    (a : TransformArgs) (j : SinkJob) (J : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat)) : Prop :=
  let k := a.blockLog T
  let blk := blockRows a.N a.start a.numNtts k a.lane
  let Pre := j.Ready a.firstRow a.windowRows k blk
  let n := a.windowRows / 2 ^ k
  ∃ (Loc : Type) (steps : Claim → List (DataMem × Loc → DataMem × Loc)) (l0 : Claim → Loc)
    (L : DataMem → List (BitVec 64 × Nat)) (O : List (BitVec 64 × Nat)),
    Linearizable Pre j.Same steps l0 (claimEff (a.blockEff j k)) T ∧
    ReadySteps Pre j.Inv l0 (a.claimReady j k) steps n ∧ (∀ d, AlignedWords (L d)) ∧ AlignedWords O ∧
    SinkStepsRealizedOff Bad exe rt Ss a.sink j J H T n a.firstRow k blk L O steps l0 Pre j.Same

/-- **`TransformPre` with `transform`'s stack off `Bad`**, the sink's code realized as `TransformPre` asks, or only for
calls whose stacks are off `Bad` (`SinkAdmissibleOff`).

In the second case `TransformPre` holds at some `Ss'` that the caller chooses. `TransformPre` reads that number only in
`SinkAdmissible`, so a proof of `TransformSpecOff` gets from it the clauses that do not speak of the sink's stack, and
nothing about the real `Ss`. In particular `Ss'` can be so large that its steps say nothing of the sink's code. About
the real `Ss` the proof gets three things:

- `transform`'s own stack is there: `RtPre` with its `S` bytes (`StackOk`), as in `TransformPre`;
- the sink's contract for a call alone, `SinkSpec rt Ss`, a premise of `TransformSpecOff`;
- the sink's code between the threads, `SinkAdmissibleOff` at `Ss`.

No clause bounds `Ss` against `S`, here or in `TransformPre`. That bound is a premise of the proof of the contract. -/
def TransformPreOff [Kraken.Labels] (Bad : BitVec 64 → Prop) (exe : Executable) (rt : Runtime) (S Ss : Nat)
    (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (a : TransformArgs) (j : SinkJob)
    (J : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat)) (m : MachineData) : Prop :=
  (∀ q, scratchRet m S q → ¬ Bad q) ∧
    (TransformPre exe rt S Ss σ T pool wp cell sc a j J H m ∨
      (∃ Ss', TransformPre exe rt S Ss' σ T pool wp cell sc a j J H m) ∧ SinkAdmissibleOff Bad exe rt Ss T a j J H)

/-- **`transform`'s contract for sink calls whose stacks are off `Bad`**: `TransformSpec` from `TransformPreOff Bad`. -/
def TransformSpecOff [Host] (Bad : BitVec 64 → Prop) (rt : Runtime) (S Ss : Nat) (cell tb : BitVec 64) (off : Nat) :
    Prop :=
  ∀ σ T pool wp (sc : Scratches) a (j : SinkJob) J H, sc.tbs 0 = tb → sc.off = off →
    SinkSpec rt Ss a.sink j J H →
    j.Steps → j.Composes J H → (∀ p, InRange a.w (8 * (a.windowRows * a.numNtts)) p → ¬ j.Fresh p) →
    SpecOrStop (Kraken.label! transformLabel) (TransformPreOff Bad Host.exe rt S Ss σ T pool wp cell sc a j J H)
      (TransformPost rt S σ T pool wp cell sc a j H)

/-- **The contract for the empty set is stronger than the trusted one**: `TransformSpec` follows. -/
theorem transformSpec_of_off [Host] {rt : Runtime} {S Ss : Nat} {cell tb : BitVec 64} {off : Nat}
    (h : TransformSpecOff (fun _ ↦ False) rt S Ss cell tb off) : TransformSpec rt S Ss cell tb off :=
  fun σ T pool wp sc a j J H h1 h2 h3 h4 h5 h6 m hm ↦
    h σ T pool wp sc a j J H h1 h2 h3 h4 h5 h6 m ⟨fun _ _ hq ↦ hq, .inl hm⟩

end

#guard_axioms SinkStepsRealizedOff.of_all
#guard_axioms SinkStepsRealizedOff.noCall
#guard_axioms transformSpec_of_off

end ProverAsm.Contract.Commit
