module

public import ProverX64V3Clmul.Shim.Drop.Trace.Spec
import ProverAsm.Heavy

/-!
# `drop_glue::<Trace>` leaves the hole alone (x86-64)

`DropTracePost` does not say it, and `prove_execution` needs it of the call at 2656: no byte of `[2^62, 2^63)` becomes
data memory. The walk of the drop carries the fact (`Done.hole`). `dropTrace_specH` gives the contract with it, and with
no stop, since the drop only frees.
-/

namespace ProverX64V3Clmul.Shim.Drop.Trace

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Layout

public section

/-- **`drop_glue::<Trace>`'s contract with the hole left alone**, and with no stop. -/
@[expose] def DropTraceSpecH [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! dropTraceLabel) (DropTracePre rt S σ) fun m m' ↦ DropTracePost rt S σ m m' ∧ HoleKept m m'

variable [Host] {k : Nat} {rt : Runtime} {S Sf : Nat}

/-- The drop with the hole left alone, for a `TCode` whose blocks run as `Facts` says. -/
theorem drop_specH {C : TCode} (hC : Facts C) (hp : Placed C.code k) (hdk : DfKept) (hfree : FreeSpec rt Sf)
    (hS : Sf + 48 ≤ S) (σ : RtState) :
    Spec (Kraken.label! C.entry) (DropTracePre rt S σ) fun m m' ↦ DropTracePost rt S σ m m' ∧ HoleKept m m' := by
  intro m0 h
  have hpre := DropCapPre.of h
  rw [hp.label hC.2.2.1]
  exact (walk_spec hC hp hdk hfree (by omega) (pre_of (by omega) hpre) (rowsOk_szM hpre)).mono fun st h ↦ by
    obtain ⟨hpc, hrsp, hpost⟩ := h.spec
    exact ⟨hpc, hrsp, post_of (by omega) hpre hpost, h.hole⟩

/-- **`drop_glue::<Trace>` meets `DropTraceSpecH`**, placed at `k`, with `free`'s contract for `Sf ≤ S - 48` bytes of
stack. -/
theorem dropTrace_specH (hp : Placed ProverX64V3Clmul.Execute.TraceTraceTrace.code k) (hdk : DfKept)
    (hfree : FreeSpec rt Sf) (hS : Sf + 48 ≤ S) : DropTraceSpecH rt S :=
  fun σ ↦ drop_specH (C := code1) facts1 hp hdk hfree hS σ

end

#guard_axioms dropTrace_specH

end ProverX64V3Clmul.Shim.Drop.Trace
