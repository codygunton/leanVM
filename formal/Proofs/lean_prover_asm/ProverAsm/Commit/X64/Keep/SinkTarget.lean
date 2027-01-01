import ProverAsm.Commit.X64.Keep.SinkCallees
import ProverAsm.Heavy

/-!
# C2.07: the sink of `commit_keeping`, with its callees

The premises on the state are checked on real runs; `Runtime.Witness.Joint` shows those on the host together. No example of a state inside the call is proved here.
-/

namespace Deployment.C2.Target

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Model.Keccak ProverAsm.Statement.Keccak ProverX64V3Clmul
open ProverAsm.Commit.X64.Keep ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit

/-- **C2.07: the concurrent calls of the sink.** At the commitment's call, with the sink's code placed and the contracts of `calloc`, `memset` and `memcpy`, the sink meets `KeepSink`: each block that a claim gives to it is
absorbed by the steps of the model, while other claims may be in the middle of a block, with the atomic steps and the begin, the wait and the publication of `Once` among them. And the function that the sink's vtable names at
byte 40 is the placed trampoline. That the transform's call meets the premises of `KeepSink` is C5.04. -/
def C207Sink [Host] (rt : Runtime) (S S0 Ss : Nat) (σ : RtState) (T : Nat)
    (pool wp cell : BitVec 64) (sc : Scratches) (msg : List K) (m : MachineData) : Prop :=
  ProverAsm.Commit.X64.Absorb.CodePlaced ProverAsm.Commit.X64.Absorb.absorbCode →
  CallocSpec rt S0 → MemsetSpec rt S0 → MemcpySpec rt S0 → rt.budget ≤ S0 →
  ProverAsm.Commit.X64.Absorb.absorbStack S0 ≤ Ss →
  CommitPre rt S σ T pool wp cell sc proveCommitLoc msg m → 8 ≤ S → ReadImage m →
  KeepSink rt Ss 4 σ T pool wp cell sc msg m ∧
  ∃ k, Placed Whir.Closure0Closure0.code k ∧
    (keepSink m).entry = Host.addrOf k ∧
    VtableSlotAt m.dmem (keepSink m).vtable 40 (Host.addrOf k)

theorem C207Sink_holds [Host] {rt S S0 Ss σ T pool wp cell sc msg m} : C207Sink rt S S0 Ss σ T pool wp cell sc msg m := by
  intro hk hc hms hmc hb hSs h hS hR
  refine ⟨ProverAsm.Commit.X64.Keep.keepSink_placed hk hc hms hmc hb hSs h hS hR, ?_⟩
  obtain ⟨k, hp⟩ := hk Whir.Closure0Closure0.code (by simp [ProverAsm.Commit.X64.Absorb.absorbCode])
  have hl : Kraken.label! ProverAsm.Commit.X64.Keep.Sink.closureLabel = Host.addrOf k := hp.label (j := 0) rfl
  have hv := h.2.2.2.2.2.2.2.1 (ProverAsm.Statement.Commit.X64.commitSinkVtableLabel, _) (List.mem_append_left _ (List.mem_singleton.2 rfl))
  exact ⟨k, hp, hl, hl ▸ hv⟩

#guard_axioms C207Sink_holds

end Deployment.C2.Target
