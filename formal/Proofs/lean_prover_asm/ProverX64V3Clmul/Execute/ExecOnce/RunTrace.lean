module

public import ProverX64V3Clmul.Execute.ExecOnce.StopFrom
public import ProverX64V3Clmul.Execute.ExecOnce.ProveRun
public import ProverX64V3Clmul.Execute.ExecOnce.RowsTrace
import ProverAsm.Heavy

/-!
# One call of Prove on each given execution, where the system may refuse random bytes (x86-64)

`Trace t'` is one modeled execution and `Refused` a set of places in it, as in `RowsTrace`. **`prove_run_trace`**: each execution from Prove's entry has a place `k` with `RunOut`, on a list of states of a run to `t' k`, or a place `k` in `Refused`.
**`prove_run_ends_trace`**: the same with the ends of the two setups and the way in which a stop in `segments::run` is told.

The list is some list of states to `t' k`, as in `prove_run`. `Refused` speaks of this execution.

**Open**: `StartOnTrace`, and the premises of `prove_run` but the contract of `start`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open LeanVM LeanVM.Prover LeanVM.Semantics NativeRustcX64 ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open NativeRustc.ElfWitness (FlatSec Sizes)
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Model.End (EntryTypes ReplayFacts)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Orch (Callees)
open ProverX64V3Clmul.DispKit (SetupsEnd Steps Trace runs_steps)
open scoped List

public section

variable [Host] {t' : Nat → MachineState} {Refused : Nat → Prop} {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k0 ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}

/-- **`prove_run_ends` on each execution**: a place `k` with `RunOut`, or in `Refused`. -/
theorem prove_run_ends_trace {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} {W Et Ep : MachineState → Prop}
    -- How much is said of a stop in `segments::run`.
    (hmd : md.Ok x.adv)
    -- The ends of the two setups.
    (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st) (hN : SetupsEnd Et Ep b.rt tb off)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k0) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `t` is one execution from Prove's entry. `hstart`: `start`'s contract at the call that Prove makes, on `t`. It allows a refusal.
    (ht : Trace t') (hbase : (t' 0).data.fsBase = Host.tp) (h0 : t' 0 = ⟨b.m0, Host.addrOf b.k⟩) (hstart : StartOnTrace t' Refused shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    ∃ k, (∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l (t' k) ∧ RunOut md W Et Ep LayoutCause C₀ b tb off cd S k0 ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l)) ∨ Refused k := by
  have := I.cellEq
  subst this
  refine entry_on_start hp L I ht hbase h0 hstart (fun _ h ↦ .inr h) (fun k h ↦ .inl ?_) fun r hr hs ↦ ?_
  · obtain ⟨l, hl⟩ := runs_steps (h0 ▸ ht.runs (Nat.zero_le k))
    exact ⟨_, hl, runOut_of_passes hl hv hex ⟨_, .cons_cons _ (List.sublist_append_right l _), .inl h⟩ B⟩
  · exact (run_of_started hasAlloc_cause (C₀ := C₀) hmd hW hEt hEp (fun _ ↦ hN) hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hex Rp hparts hr hs).mono fun _ h ↦ later_end fun _ e ↦ .inl (e ▸ h)

/-- **`prove_run` on each execution**: a place `k` with `RunOut`, or in `Refused`. -/
theorem prove_run_trace
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k0) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `t` is one execution from Prove's entry. `hstart`: `start`'s contract at the call that Prove makes, on `t`. It allows a refusal.
    (ht : Trace t') (hbase : (t' 0).data.fsBase = Host.tp) (h0 : t' 0 = ⟨b.m0, Host.addrOf b.k⟩) (hstart : StartOnTrace t' Refused shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    ∃ k, (∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l (t' k) ∧ RunOut .any (StopFrom b tb off) (TopologyInitEnd AtStop) (PoolStops b tb off) LayoutCause C₀ b tb off cd S k0 ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l)) ∨ Refused k :=
  prove_run_ends_trace (md := .any) trivial StopOrPool.of_stop StopOrPool.of_topology StopOrPool.of_pool .wide hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ ht hbase h0 hstart hex Rp hparts

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_run_ends_trace
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_run_trace
