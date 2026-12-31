module

public import ProverAsm.Contract.Prove.ExecuteOnceShared
public import ProverAsm.Contract.Prove.PublishCut
public import ProverAsm.Contract.Prove.ReturnFact
public import ProverAsm.Contract.Prove.SegSerial
public import ProverAsm.Contract.Prove.SetupsSet
public import ProverAsm.Model.Segments.Stale.Faults
import ProverAsm.Heavy

/-!
# A run that fails: the serial walk's error, and `execute_with`'s result for it

- `FaultRun x program m e`: `execute_once`'s serial walk on `start`'s program fails with `e`;
- `faultRun e`: what a call of `execute_once` may give then: `None` if it has segments, or `e`. `faultRepr`: the lanes' `Vec` holds states that no caller reads, for the error drops it;
- `TopologyIfFrame`: what an error leaves of `TOPOLOGY`;
- `faultCallees e`: the model's callees with this result, `faultCallees_runs`: they are those of `faultRun`;
- **`FaultRun.seg_none`**, **`FaultRun.seg_code`**: a run with segments does not halt, and an error of it has the `pc` and the code of `e`.
-/

namespace ProverAsm.Contract.Prove

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover ProverAsm.Runtime NativeRustcX64
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Model.End
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (WalkState ExecError maxCells)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Segments (Walk Loops LoopsRows execInterp execDriver segMachine startMem run0)

@[expose] public section

/-- **The serial walk of `execute_once`** on `program` and the public input of `x` fails with `e`. -/
structure FaultRun (x : Input) (program : ProverAsm.Model.Shim.Program) (m : ProverAsm.Model.Execute.Mem GPow) (e : ExecError) : Prop where
  frame : (onePlan program).mainFrame < maxCells
  start : startMem GPow (onePlan program) (x.input.word0, x.input.word1) = .ok m
  walk : Walk (execInterp (onePlan program)) .never (m, run0 (onePlan program), #[]) (.error e)

/-- **`execute_once` on `program` and the public input of `x` fails with `e`**: its serial walk fails, or the main frame is too large, which it tests before the walk. -/
def RunFails (x : Input) (program : ProverAsm.Model.Shim.Program) (e : ExecError) : Prop :=
  (∃ m, FaultRun x program m e) ∨ maxCells ≤ (onePlan program).mainFrame ∧ e = ⟨0, .outOfMemory⟩

/-- **`TOPOLOGY` is set, unless the main frame of `program` is too large**: `execute_once` returns that error before it counts the threads. -/
def TopologyIfFrame [Kraken.Labels] (program : ProverAsm.Model.Shim.Program) (d : DataMem) : Prop := (onePlan program).mainFrame < maxCells → TopologySet d

/-- The results of a call for a run that fails with `e`, with any lanes. -/
def faultRunAny {Block : Type} (e : ExecError) : OnceRel RunTrace Block := fun _ seg o _ ↦ (seg = true ∧ o = .ok none) ∨ o = .error e

/-- **The results of a call for a run that fails with `e`**: `None` if it has segments, or `e`. The lanes are the empty list: with an error nobody reads them. -/
def faultRun {Block : Type} (e : ExecError) : OnceRel RunTrace Block := fun _ seg o ks ↦ ((seg = true ∧ o = .ok none) ∨ o = .error e) ∧ ks = ⟨[]⟩

/-- **The representation where the run fails**: no run is in memory, and the lanes' buffer is not null and is aligned, with no word on its states. -/
def faultRepr (Block : Type) : ExecRepr RunTrace Block where
  execAt _ _ _ _ := False
  execAt_move h _ _ := h
  lanesAt _ p _ _ := p ≠ 0 ∧ p.toNat % 8 = 0
  lanesAt_frame h _ := h
  lanesAt_ptr h := h

/-- **The model's callees for a run that fails**: `execute_with` gives `e`. The others are of no use here: the error comes before them. -/
def faultCallees {Block : Type} (e : ExecError) : Callees (EntryTypes RunTrace Block) where
  logBytecode p := p.decoded.prog.length.log2
  logMemLen m := m.len.log2
  rowCounts _ := []
  executeWith _ _ _ := (.error e, ⟨[]⟩)
  layoutOf _ _ _ := ⟨[], [], [], [], ⟨0, 0⟩, [], []⟩
  build _ _ _ _ := ⟨#[], ([], []), ⟨[], [], [], [], ⟨0, 0⟩, [], []⟩, 0, ⟨⟨0, 0⟩, 0⟩⟩
  committedSize _ := 0
  columns _ := []
  whirCommit _ _ _ _ := []
  oodSample _ _ := pure ⟨0, [], 0⟩
  proveBalance _ _ _ _ _ _ _ := pure ⟨[], [], []⟩
  tableSumcheck _ _ := pure []
  inputWeights _ := #[]
  fromCommitted _ _ _ := ⟨⟨0, 0⟩, [], 0, none⟩
  witnessProve _ _ _ := pure ⟨[], []⟩
  writeCommitted _ _ := #[]
  openBatch _ _ _ _ _ := pure ()
  errorString _ := ""

end

public section

/-- `faultCallees` meets the relation of the run that fails. -/
theorem faultCallees_runs {Block : Type} (e : ExecError) (x : Input) (p : ProverAsm.Model.Shim.Program) : OnceRuns (faultCallees (Block := Block) e) (faultRun e) x p where
  ok := by rintro e' ks' ⟨⟨-, h⟩ | h, -⟩ <;> cases h
  err := by
    rintro e' ks' ⟨⟨-, h⟩ | h, rfl⟩ <;> cases h
    rfl
  rerunOk := by rintro e' ks' ks0 - ⟨⟨h, -⟩ | h, -⟩ <;> cases h
  rerunErr := by
    rintro e' ks' ks0 - ⟨⟨h, -⟩ | h, rfl⟩ <;> cases h
    rfl
  serial := by rintro ks' ⟨⟨h, -⟩ | h, -⟩ <;> cases h

/-- `TopologyIfFrame` depends on the shared bytes only. -/
theorem keeps_topologyIfFrame [Kraken.Labels] (V : ExecVocab) (program : ProverAsm.Model.Shim.Program) : V.Keeps (TopologyIfFrame program) :=
  fun _ _ _ _ h hs ↦ imp_congr_right fun _ ↦ V.keeps_topology h hs

/-- `post_fault` for the result `None`. -/
theorem post_fault_none [Kraken.Labels] {Block : Type} {V : ExecVocab} {e : ExecError} {rt : Runtime} {S : Nat} {σ : RtState} {H : BitVec 64 → Prop} {program : ProverAsm.Model.Shim.Program} {seg : Bool}
    {m m' : MachineData} (h : ExecuteOncePost V (OnceRel.none (faultRunAny (Block := Block) e)) (runRepr Block) rt S σ H program seg m m') :
    ExecuteOncePost V (OnceRel.none (faultRun e)) (faultRepr Block) rt S σ H program seg m m' := by
  obtain ⟨σ', H', hS, o, ks', ebl, kbl, ⟨hR, rfl⟩, ⟨h1, h2, h3, h4⟩, hO, hs, ht⟩ := h
  exact ⟨σ', H', hS, _, ⟨[]⟩, ebl, kbl, ⟨⟨hR, rfl⟩, rfl⟩, ⟨h1, h2, (runRepr Block).lanesAt_ptr h3, h4⟩, hO, hs, ht⟩

/-- **A return with any lanes is one with none**, for the caller that reads none. -/
theorem post_fault [Kraken.Labels] {Block : Type} {V : ExecVocab} {e : ExecError} {rt : Runtime} {S : Nat} {σ : RtState} {H : BitVec 64 → Prop} {program : ProverAsm.Model.Shim.Program} {seg : Bool}
    {m m' : MachineData} (h : ExecuteOncePost V (faultRunAny (Block := Block) e) (runRepr Block) rt S σ H program seg m m') :
    ExecuteOncePost V (faultRun e) (faultRepr Block) rt S σ H program seg m m' := by
  obtain ⟨σ', H', hS, o, ks', ebl, kbl, hR, ⟨h1, h2, h3, h4⟩, hO, hs, ht⟩ := h
  refine ⟨σ', H', hS, o, ⟨[]⟩, ebl, kbl, ⟨hR, rfl⟩, ⟨h1, h2, (runRepr Block).lanesAt_ptr h3, h4⟩, hO, ?_, ht⟩
  rcases hR with ⟨-, rfl⟩ | rfl <;> exact hs

variable {x : Input} {program : ProverAsm.Model.Shim.Program} {m : ProverAsm.Model.Execute.Mem GPow} {e : ExecError}

private theorem FaultRun.good (hv : ValidInput x) (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (h : FaultRun x program m e) :
    (onePlan program).prog.size + 1 < ProverAsm.Model.Execute.maxIndex ∧ ProverAsm.Model.Segments.Stale.Good m ∧ m.g.Inv ∧ ProverAsm.Model.Segments.Stale.RunOk (run0 (onePlan program)) ∧
      Nonempty Exec.Ctx := by
  have h1 := (prog_size hv hsp).2.2
  obtain ⟨hG, hI, hR⟩ := ProverAsm.Model.Segments.Stale.start_good h1 h.frame h.start
  refine ⟨?_, hG, hI, hR, ?_⟩
  · have h2 : ProverAsm.Model.Execute.maxIndex = 2 ^ 30 := rfl
    omega
  · obtain ⟨hgood, henc, -⟩ := hsp.context hv
    obtain ⟨C, -⟩ := ProverAsm.Model.Execute.ctxOf_ok ProverAsm.Model.Execute.gInj hgood henc program.decoded.witness
    exact ⟨C⟩

/-- **A run with segments does not halt** where the serial walk fails. -/
theorem FaultRun.seg_none (h : FaultRun x program m e) (hv : ValidInput x) (hsp : ProverX64V3Clmul.Shim.StartProgram x program) {threads : Nat} {y : WalkState GPow}
    {rows : List ProverAsm.Model.Trace.CountRow} : ¬ LoopsRows (onePlan program) x.prog threads (m, run0 (onePlan program), #[]) y rows := by
  obtain ⟨hsz, hG, hI, hR, ⟨C⟩⟩ := h.good hv hsp
  exact ProverAsm.Model.Segments.Stale.loops_none hsz x.prog C hG hI hR h.walk

/-- **An error of a run with segments is the serial walk's.** -/
theorem FaultRun.seg_code (h : FaultRun x program m e) (hv : ValidInput x) (hsp : ProverX64V3Clmul.Shim.StartProgram x program) {threads : Nat} {err : ExecError}
    (h' : Loops (execDriver (onePlan program)) (segMachine (onePlan program)) threads (m, run0 (onePlan program), #[]) (.error err)) : err.pc = e.pc ∧ err.fault.code = e.fault.code := by
  obtain ⟨hsz, hG, hI, hR, ⟨C⟩⟩ := h.good hv hsp
  exact ProverAsm.Model.Segments.Stale.loops_code hsz x.prog C h' hG hI hR h.walk

end

end ProverAsm.Contract.Prove

#guard_axioms ProverAsm.Contract.Prove.post_fault
#guard_axioms ProverAsm.Contract.Prove.keeps_topologyIfFrame
#guard_axioms ProverAsm.Contract.Prove.FaultRun.seg_none
#guard_axioms ProverAsm.Contract.Prove.FaultRun.seg_code
