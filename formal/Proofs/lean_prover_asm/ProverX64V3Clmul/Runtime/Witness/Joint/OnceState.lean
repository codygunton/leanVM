import ProverX64V3Clmul.Runtime.Witness.Joint.ExecuteOnce
import ProverX64V3Clmul.Execute.ExecOnce.PublishThroughOnce
import ProverX64V3Clmul.Runtime.TraceBack

/-!
# P.08: a run reaches `execute_once`'s call with its precondition

`once_closed` and `once_in` are contracts: they say something of a state that meets `ExecuteOncePre`. Here is one, on
`ColdLib.host2` (`Joint/ExecuteOnce.lean`).

**`p08_once_state`**: an execution starts at `cpu::prove`'s call by the C entry, and comes to the call of `execute_once` with
its precondition. **This state is reached by a run**, with no stop on the way: the two calls before it get no memory from the
runtime. The start of the run is built (`CallerCall.mQ`). From the reached state both theorems hold: the run returns with the
postcondition, or it comes to a stop entry.

For P.08's `p08AppendCountFixup` no pre-state is shown (`Joint/AfterJoin.lean`).
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.CallerCall ProverAsm.Witness.CallerProgram
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.End.Repr (shimShape)
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (joinStop_ok)

attribute [local instance high] instLabelsOfHost

section
variable [Host] {k ks ke km Sw kp cd T : Nat} {σ : RtState} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl Lw : List ProverAsm.Model.End.HeapBlock}
  {tb : BitVec 64} {off : Nat} {H : BitVec 64 → Prop} {m : MachineData} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}

/-- **`execute_once`'s contract in the call** (`once_closed`). -/
theorem ExecPremises.onceClosed (E : ExecPremises k ks ke km Sw σ x program bl tb off T H m m1 y es) :
    ExecuteOnceSharedIn AtStop (publishVocab tb off σ m m.dmem) (ProverAsm.Model.End.Repr.shimRepr.only (· = program)) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩)
      (pagedRepr Unit) ((wrt 1312).withBudget 1312) (8000 + segRunFrame + frameSize) x (fun q ↦ callMine T m q ∨ HeldMem σ H q) σ m :=
  once_closed E.once E.seg E.spread E.code E.segCode E.extra E.start E.loaded E.made E.valid E.serial E.runtime E.df E.env (Nat.le_refl _) E.worker (by decide)
    (fun st h ↦ joinStop_ok.1 st h) cold_atStop ProverX64V3Clmul.Pool.FinishCall.atStop_ok

/-- **From the call of `cpu::prove` to that of `execute_once`**, with its precondition. -/
theorem to_once_call {rt : Runtime} (P : CallPremises shimShape (wrt 1312) T Sw kp cd σ x program bl tb off H m Lw) (E : ExecPremises k ks ke km Sw σ x program bl tb off T H m m1 y es)
    (hmc : ∀ S, MemcpySpec rt S) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Kraken.label! executeOnceLabel ∧
      ExecuteOncePre (publishVocab tb off σ m m.dmem) (fun q ↦ callMine T m q ∨ HeldMem σ H q) σ m (ProverAsm.Model.End.Repr.shimRepr.only (· = program)) ((wrt 1312).withBudget 1312)
        (8000 + segRunFrame + frameSize) σ H x program bl true st.data) ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩ := by
  let _ := shimShape
  have hT : 1312 + 128448 ≤ T := Nat.le_trans (Nat.le_max_left _ _) P.stack
  obtain ⟨_, hw⟩ := (PlacedCode.runCode P.list P.more P.execution).executeWith
  exact (publish_through_once (Sc := T - 1024) P.prove hw E.start P.call.shared P.call.tables E.onceClosed (hmc _) (by
    show 8000 + 5136 + 2896 + 672 ≤ T - 1024
    omega) (by omega)).mono fun _ ⟨_, _, h1, h2, _⟩ ↦ ⟨h1.pc, h2⟩

end

/-- `memcpy` meets its contract on `host2` at each stack. -/
theorem memcpy2 {rt : Runtime} (S : Nat) : @MemcpySpec ProverAsm.Witness.ColdLib.host2 rt S := by
  let _ : Host := ProverAsm.Witness.ColdLib.host2
  obtain ⟨_, hp⟩ := ProverAsm.Witness.ColdLib.cold_placed
  obtain ⟨_, _, h1, h2⟩ := hp.libc
  obtain ⟨_, h3⟩ := hp.memcpy
  obtain ⟨_, h4⟩ := hp.memset
  exact (cContracts (B := 0) (S := S) h1 h2 h3 h4).memcpy

/-- **P.08 (`once_closed`, `once_in`): a reached state meets their precondition.** The execution `t` starts at `cpu::prove`'s call; at `j` it is at `execute_once`'s call. From there the run
returns with the postcondition or comes to a stop entry (`once_closed`). -/
theorem p08_once_state : ∃ (_ : Host) (k ks ke km Sw : Nat) (σ : RtState) (x : ProverAsm.Statement.Input) (program : ProverAsm.Model.Shim.Program) (bl : List ProverAsm.Model.End.HeapBlock)
    (tb : BitVec 64) (off T : Nat) (H : BitVec 64 → Prop) (m : MachineData) (m1 : ProverAsm.Model.Execute.Mem GPow) (y : WalkState GPow) (es : List ProverAsm.Model.Trace.Emit)
    (t : Nat → MachineState) (j : Nat),
    ExecPremises k ks ke km Sw σ x program bl tb off T H m m1 y es ∧
      ProverX64V3Clmul.DispKit.Trace t ∧ t 0 = ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩ ∧ (t j).pc = Kraken.label! executeOnceLabel ∧
      ExecuteOncePre (publishVocab tb off σ m m.dmem) (fun q ↦ callMine T m q ∨ HeldMem σ H q) σ m (ProverAsm.Model.End.Repr.shimRepr.only (· = program)) ((wrt 1312).withBudget 1312)
        (8000 + segRunFrame + frameSize) σ H x program bl true (t j).data ∧
      Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf (t j).data ∧ rspOf st.data = rspOf (t j).data + 8#64 ∧
        ExecuteOncePost (publishVocab tb off σ m m.dmem) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedRepr Unit) ((wrt 1312).withBudget 1312) (8000 + segRunFrame + frameSize) σ H
          program true (t j).data st.data) ∨ AtStop st) (t j) := by
  let _ : Host := ProverAsm.Witness.ColdLib.host2
  obtain ⟨_⟩ := ProverAsm.Witness.WarmProve.end_exists
  obtain ⟨kp, cd, Sw, P, -⟩ := call_premises shaped_shim
  obtain ⟨k, ks, ke, km, m1, y, es, E⟩ := exec_premises_of P
  obtain ⟨t, ht, h0⟩ := ProverX64V3Clmul.DispKit.trace_exists ⟨_, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩
  obtain ⟨j, -, hpc, hpre⟩ := (to_once_call P E memcpy2).along_trace ht h0
  have h := E.onceClosed _ _ _ _ _ _ hpre
  rw [← hpc] at h
  exact ⟨_, k, ks, ke, km, Sw, _, _, _, _, _, _, _, _, _, m1, y, es, t, j, E, ht, h0, hpc, hpre, h⟩

#guard_axioms p08_once_state

end ProverX64V3Clmul.Runtime.Witness.Joint
