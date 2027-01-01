import ProverAsm.Commit.X64.Keep.SinkCallees
import ProverAsm.Heavy

/-!
# C2.07: the real sink of the commitment, with concurrent claims
-/

namespace Deployment.C2

open NativeRustcX64 ProverAsm.Runtime LeanVM.Parameters
open ProverAsm.Commit.X64.Keep ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

/-- **C2.07: the commitment's sink.** The sink is the closure that the commitment gives to `transform`: it jumps to `MerkleBuilder::absorb`, here with four lanes. With its code placed, from the start of the commitment (`CommitPre` at
directive 3267 of `prove_execution`), for every number of threads `T`:

- `KeepSink`: for each state where the windows' loop starts (`PinStart`), the code of the sink makes the steps of the published claims on each window, while other claims are in the middle of theirs (`WinRealizedOnce`): it is cut at each atomic
  access, and the start and the end of the `Once` initializer are steps of their own. Its other part, `SinkSpec`, is a call alone.
- The vtable of the sink has the closure's address in its `call` slot.

The contracts of `calloc`, `memset` and `memcpy` are premises. `transform`'s workers call the sink with `Ss` bytes of stack.

It is not stated here that a run comes to a state with `PinStart` and the context of the loop (`KeepCtx`), nor that each claim has `Ss` bytes: that is C5.04. -/
def C207Sink [Host] : Prop :=
  ∀ (rt : Runtime) (S S0 Ss : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (msg : List K) (m : MachineData),
    ProverAsm.Commit.X64.Absorb.CodePlaced ProverAsm.Commit.X64.Absorb.absorbCode →
    CallocSpec rt S0 → MemsetSpec rt S0 → MemcpySpec rt S0 → rt.budget ≤ S0 → ProverAsm.Commit.X64.Absorb.absorbStack S0 ≤ Ss →
    CommitPre rt S σ T pool wp cell sc proveCommitLoc msg m → 8 ≤ S → ReadImage m →
    KeepSink rt Ss 4 σ T pool wp cell sc msg m ∧
      ∃ k, Placed ProverX64V3Clmul.Whir.Closure0Closure0.code k ∧ (keepSink m).entry = Host.addrOf k ∧ VtableSlotAt m.dmem (keepSink m).vtable 40 (Host.addrOf k)

theorem C207Sink_holds [Host] : C207Sink := by
  intro rt S S0 Ss σ T pool wp cell sc msg m hk hc hms hmc hb hSs h hS hR
  refine ⟨keepSink_placed hk hc hms hmc hb hSs h hS hR, ?_⟩
  obtain ⟨k, hp⟩ := hk ProverX64V3Clmul.Whir.Closure0Closure0.code (by simp [ProverAsm.Commit.X64.Absorb.absorbCode])
  have hl : Kraken.label! Sink.closureLabel = Host.addrOf k := hp.label (j := 0) rfl
  have hv := h.2.2.2.2.2.2.2.1 (commitSinkVtableLabel, _) (List.mem_append_left _ (List.mem_singleton.2 rfl))
  exact ⟨k, hp, hl, hl ▸ hv⟩

#guard_axioms C207Sink_holds

end Deployment.C2

/-! ## The same, as the Wave 2 target text

The premises of the statement are arguments of `C207Sink`, not a quantifier: `Deployment.C2.Target.C207Sink` says the same of one state `m`. -/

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
