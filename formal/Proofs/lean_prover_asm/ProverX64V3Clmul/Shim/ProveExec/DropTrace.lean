module

public import ProverX64V3Clmul.Shim.Drop.Trace.Spec
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# `drop_glue::<Trace>`, which always returns and leaves the hole alone

`prove_execution` drops the run's trace at its early returns and after `build`. `DropTraceSpec`
(`Contract/Layout/Build.lean`) allows any stop and does not say that the hole stays (`HoleKept`), which every call of
`prove_execution` must. `DropTraceSpecH` says both, of the same call: the drop only frees, so it returns.
-/

namespace ProverX64V3Clmul.Shim.ProveExec

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverX64V3Clmul.Shim.Drop.Trace

@[expose] public section

/-- `DropTracePost` with the hole left alone. -/
def DropTracePostH [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m m' : MachineData) : Prop :=
  let bs := traceBlocks m.dmem (reg m .rdi)
  ∃ σ', RtPost rt S σ σ' (InRegions bs) m m' ∧ σ'.live = bs.foldl List.erase σ.live ∧ HoleKept m m' ∧ m'.df = false

/-- **`drop_glue::<Trace>` returns**, the runtime with the trace's blocks back, the hole left alone. -/
def DropTraceSpecH [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! dropTraceLabel) (DropTracePre rt S σ) (DropTracePostH rt S σ)

section
variable [Host] {k : Nat} {rt : Runtime} {S Sf : Nat}

/-- **`drop_glue::<Trace>` meets `DropTraceSpecH`**, placed at `k` as `Execute.TraceTraceTrace`. -/
theorem dropTrace_specH (hp : Placed ProverX64V3Clmul.Execute.TraceTraceTrace.code k) (hdk : DfKept)
    (hfree : FreeSpec rt Sf) (hS : Sf + 48 ≤ S) : DropTraceSpecH rt S := by
  intro σ m0 hpre
  have hC : Facts code1 := facts1
  have he : Kraken.label! dropTraceLabel = _ := hp.label hC.2.2.1
  rw [he]
  exact Eventually.bind (walk_spec hC hp hdk hfree (by omega) (pre_of (by omega) hpre) (rowsOk_szM hpre))
    fun st h ↦ by
      obtain ⟨hpc, hrsp, hpost⟩ := h.spec
      obtain ⟨σ', h1, h2, h3⟩ := post_of (by omega) hpre hpost
      exact .done _ ⟨hpc, hrsp, σ', h1, h2, h.hole, h3⟩

end

#guard_axioms dropTrace_specH

end

end ProverX64V3Clmul.Shim.ProveExec
