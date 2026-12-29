module

public import ProverX64V3Clmul.Execute.SegRun.Args.SpecDef
public import ProverX64V3Clmul.Execute.SegRun.Args.ContractG
public import ProverX64V3Clmul.Execute.SegRun.Args.Seeds.Contract

/-!
# `Prediction::args` on x86-64 meets its contract, with a failed allocation as its only stop

`args_spec_abort`: placed anywhere, with the seeds' `reserve_rehash` meeting its contract (`SeedsReserveSpec`, over `TablePostRel`),
`Prediction::args` returns as `ArgsPost` says or reaches a failed allocation (`ArgsSpecAbort`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Args

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Execute.PredictionArgs (code)

public section

variable [Host] {k : Nat}

/-- **`Prediction::args` meets its contract**, the seeds' `reserve_rehash` meeting its own. -/
theorem args_spec_abort (hp : Placed code k) {rt : Runtime} {S : Nat} (hre : SeedsReserveSpec rt S) : ArgsSpecAbort rt S :=
  fun σ p hc hd ha m0 h ↦ args_run (c := ⟨seqAbortCfg rt, rt, S, σ, p, hc, hd, ha, m0⟩) hp
    { h.toArgsPreG with
      rtE := rfl
      stkE := fun _ _ ↦ trivial
      outE := fun _ _ _ ↦ ⟨trivial, trivial⟩
      predE := fun _ _ _ ↦ trivial
      argsE := fun _ _ _ ↦ trivial
      tableE := fun _ _ _ ↦ trivial
      constsE := fun _ _ _ _ _ ↦ trivial
      thaw := fun _ _ _ _ h ↦ h } (seqAbortCfg_acc rt) (hre.for h.hole)

#guard_axioms args_spec_abort

end

end ProverX64V3Clmul.Execute.SegRun.Args
