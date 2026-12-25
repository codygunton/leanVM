module

public import ProverX64V3Clmul.Execute.SegRun.Args.EntryStep
public import ProverX64V3Clmul.Execute.SegRun.Args.FinishStep
public import ProverX64V3Clmul.Execute.SegRun.Args.MirrorStep
public import ProverX64V3Clmul.Execute.SegRun.Args.PowStep
public import ProverX64V3Clmul.Execute.SegRun.Args.SpecialStep

/-!
# `Prediction::args` on x86-64 meets its contract

`args_spec`: placed anywhere, with the seeds' `reserve_rehash` meeting its contract (`SeedsRehashSpec`),
`Prediction::args` returns as `ArgsPost` says or stops (`ArgsSpec`). The proof walks the table of cuts (`node`, `fact`,
`heap`) by `Cfg.spec2`, each step lowering the measure `μ`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Args

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Execute.PredictionArgs (code)

public section

variable [Host] {k : Nat}

/-- **Every cut's step.** -/
theorem step (hp : Placed code k) {c : Call} (he : Entry c) (hre : SeedsRehashSpec c.rt c.S) (j : Nat)
    (g : Nat → BitVec 64) (st : MachineState)
    (hA : At2 k c.m0 frameSize (Out c) (heap c j) (node j) (fact c j) g st) : Goal k c j g st :=
  match j, hA with
  | 0, hA => entry_step he hp hre hA
  | 1, hA => rehashed_step he hp hA
  | 2, hA => head_step he hp hA
  | 3, hA => powMul_step he hp hA
  | 4, hA => powSq_step he hp hA
  | 5, hA => cell_step he hp hA
  | 6, hA => scaled_step he hp hA
  | 7, hA => group_step he hp hA
  | 8, hA => loaded_step he hp hA
  | 9, hA => hits_step he hp hA
  | 10, hA => special_step he hp hA
  | 11, hA => slot_step he hp hA
  | 12, hA => fixup_step he hp hA
  | 13, hA => insert_step he hp hA
  | 14, hA => mirror_step he hp hA
  | _ + 15, hA => finish_step he hp hA

/-- **`Prediction::args` meets its contract**, the seeds' `reserve_rehash` meeting its own. -/
theorem args_spec (hp : Placed code k) {rt : Runtime} {S : Nat} (hre : SeedsRehashSpec rt S) : ArgsSpec rt S := by
  intro σ p hc hd ha m0 hpre
  let c : Call := ⟨rt, S, σ, p, hc, hd, ha, m0⟩
  have he : Entry c := hpre
  rw [hp.label (j := 0) (by rfl), Nat.add_zero]
  exact Cfg.spec2 node (heap c) (fact c) (μ c) (step hp he hre) (j := 0) (entry_at he)

#guard_axioms args_spec

end

end ProverX64V3Clmul.Execute.SegRun.Args
