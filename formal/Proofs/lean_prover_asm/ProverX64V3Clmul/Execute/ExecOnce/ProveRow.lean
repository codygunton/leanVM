module

public import ProverX64V3Clmul.Execute.ExecOnce.CallRow
public import ProverX64V3Clmul.Execute.ExecOnce.ExecutionPath
import ProverX64V3Clmul.Execute.ExecOnce.ProveRunOwn
import ProverAsm.Contract.Prove.PublishCaller
import ProverAsm.Contract.Prove.RunLibs
import ProverAsm.Heavy

/-!
# The calls of `cpu::prove` that Prove's C entry makes, in one given execution, with the build's pool (x86-64)

**`prove_call_row`**: `CallRow` for each call that Prove makes on `r`, at a rate that is taken; `prove_execution_path` says when there is one. `prove_call_row_ends` is for any ends that the setups' contracts allow.

**Not said**: what `CallRow.lean` does not say.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement (ValidInput)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverAsm.Model.End (HeapBlock ReplayFacts)
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.DispKit (OrOff SetupsEnd Trace TopoOwn PoolOwn PoolSet)
open scoped List

public section

variable [Host] {r : Nat → MachineState} {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {tb : BitVec 64} {off Sw S Sc kp ke k ks kw c : Nat} {Block : Type} {Et Ep : MachineState → Prop} {Hm : DataMem → BitVec 64 → Prop} {X : Nat → Nat → Prop}
  {Y : Nat → RtState → BitVec 64 → List (BitVec 64 × Nat) → BuildArgs → (BitVec 64 → Prop) → Prop} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}

/-- **For any ends of the setups** that their contracts allow (`hN`): each call of `cpu::prove` that Prove makes on `r` from its C entry, at a rate that is taken, with the executor's path and the pools from one 23. A setup of `PoolSet` is one that `r` calls; it is not said that it is before the place where the pool is seen. -/
theorem prove_call_row_ends {cell : BitVec 64} {R M : BitVec 64 → Prop} {t : Option GPowHdr} {i : Nat}
    (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp)
    (hk : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hkw : Placed ExecuteMem.code kw)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input.
    (I : LegalCall b x R tb cell off M t) (hv : ValidInput x)
    -- `r` is one execution from Prove's entry.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩)
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- The ends of the two setups that are allowed: `Et` for `TOPOLOGY`'s, `Ep` for `POOL`'s, or a state that is at no place of `r`.
    (hN : SetupsEnd (OrOff Et r) (OrOff Ep r) b.rt tb off)
    -- A call of `cpu::prove` on `r`, at a rate that is taken.
    (Q : CallPlace r b tb off R M t x i c σ program bl m) (hρ : x.RateOk) :
    CallRow r Block Et Ep (PoolSet r b.rt tb off m.dmem) kp ke k ks kw b tb off S (callMem tb M t) (ProveBack r b tb off M t x) (PoolStartRow Ep r b ke tb off x) x σ program bl m c := by
  obtain rfl := I.cellEq
  have C := Q.known
  refine call_row hf (fun _ ↦ hN) hl hm hke hkp hk hks hkw L E B hge h1 h2 h3 hv hρ hr hbase Q.entry (fun n _ ↦ h0 ▸ hr.runs (Nat.zero_le n)) C.1.pre.2.1 C.1 (publish_start C.1.pre C.1.shared C.2.1 hρ L.path) C.2.2.1 Q.tables
    (fun {f m1 y es} hser hne hU h ↦ ?_) (fun {f m1 y es ex} hser hread hx hlarge h ↦ ?_) (fun {f pc ft e} hx hal hex h ↦ ?_)
    hrep fun _ hz h hR hM ↦ (poolStart_of_known (runCode hl hm hke) B hr hbase hz h hR hM).setup (runCode hl hm hke) B hr hbase (fun _ ↦ hN) |>.row
  · obtain ⟨n, hfn, hs, back⟩ := (prove_late_return hl hp L hxo B I hρ C h).along_trace hr hbase rfl
    have h17 := hs.1.elim (·.2) fun h ↦ absurd (Array.toList_eq_nil_iff.1 h.1) hne
    exact ⟨n, hfn, back (.unwritten hρ hU h17 hs.2), h17⟩
  · obtain ⟨n, hfn, hs, back⟩ := (prove_late_return hl hp L hxo B I hρ C h).along_trace hr hbase rfl
    have h18 := hs.1.elim (fun h ↦ absurd (Array.toList_eq_nil_iff.2 hread) h.1) (·.2.2)
    obtain ⟨Rp, hparts⟩ := hrep ex hx
    exact ⟨n, hfn, back (.stack hρ hx (hlarge.proof_none hv C.1.made hser hx Rp hparts) h18 hs.2), h18⟩
  · obtain ⟨n, hfn, hs, back⟩ := (prove_fault_return (Block := Block) hl hp L hxo B I hρ C h).along_trace hr hbase rfl
    refine ⟨n, hfn, back ?_, hs.1⟩
    by_cases hU : x.ReadsUnwritten
    · exact .after hρ hU (by rw [hs.1]; exact ⟨hal.1, hal.2.1⟩) hs.2
    · obtain ⟨g1, rfl⟩ := hex hU
      exact .fault hρ hx g1 hs.1 hs.2

/-- **Each call of `cpu::prove` that Prove makes on `r` from its C entry**, at a rate that is taken. A stop in a setup has its call on `r`. A setup of `PoolSet` is one that `r` calls; it is not said that it is before the place where the pool is seen. -/
theorem prove_call_row {cell : BitVec 64} {R M : BitVec 64 → Prop} {t : Option GPowHdr} {i : Nat}
    (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp)
    (hk : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hkw : Placed ExecuteMem.code kw)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input.
    (I : LegalCall b x R tb cell off M t) (hv : ValidInput x)
    -- `r` is one execution from Prove's entry.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩)
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- A call of `cpu::prove` on `r`, at a rate that is taken.
    (Q : CallPlace r b tb off R M t x i c σ program bl m) (hρ : x.RateOk) :
    CallRow r Block (TopoOwn r b.rt tb) (PoolOwn r b.rt tb off) (PoolSet r b.rt tb off m.dmem) kp ke k ks kw b tb off S (callMem tb M t) (ProveBack r b tb off M t x) (PoolStartRow (PoolOwn r b.rt tb off) r b ke tb off x) x σ program bl m c :=
  prove_call_row_ends hf hl hm hp hke hkp hk hks hkw L E hxo B hge h1 h2 h3 I hv hr hbase h0 hrep (by obtain rfl := I.cellEq; exact setupsEnd_run hr hbase B) Q hρ

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_call_row_ends
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_call_row
