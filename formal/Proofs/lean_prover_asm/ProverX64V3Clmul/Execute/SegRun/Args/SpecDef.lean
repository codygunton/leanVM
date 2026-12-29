module

public import ProverX64V3Clmul.Execute.SegRun.Args.EntryStep
public import ProverX64V3Clmul.Execute.SegRun.Args.FinishStep
public import ProverX64V3Clmul.Execute.SegRun.Args.MirrorStep
public import ProverX64V3Clmul.Execute.SegRun.Args.PowStep
public import ProverX64V3Clmul.Execute.SegRun.Args.SpecialStep

/-!
# Part of `Spec` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Args.Spec`:
`args_run`, `step`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Args

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Execute.PredictionArgs (code)

public section

variable [Host] {k : Nat}

/-- **Every cut's step.** -/
theorem step (hp : Placed code k) {c : Call} (he : Entry c) (hr : c.ρ.Acc) (hre : SeedsReserveFor c.ρ (HoleKept c.m0) c.rt c.S) (j : Nat)
    (g : Nat → BitVec 64) (st : MachineState)
    (hA : AtC k c (heap c j) (node j) (fact c j) g st) : Goal k c j g st :=
  match j, hA with
  | 0, hA => entry_step he hr hp hre hA
  | 1, hA => rehashed_step he hr hp hA
  | 2, hA => head_step he hr hp hA
  | 3, hA => powMul_step he hr hp hA
  | 4, hA => powSq_step he hr hp hA
  | 5, hA => cell_step he hr hp hA
  | 6, hA => scaled_step he hr hp hA
  | 7, hA => group_step he hr hp hA
  | 8, hA => loaded_step he hr hp hA
  | 9, hA => hits_step he hr hp hA
  | 10, hA => special_step he hr hp hA
  | 11, hA => slot_step he hr hp hA
  | 12, hA => fixup_step he hr hp hA
  | 13, hA => insert_step he hr hp hA
  | 14, hA => mirror_step he hr hp hA
  | _ + 15, hA => finish_step he hr hp hA

/-- **From the entry to the return or a stop**, in the run `c.ρ`. -/
theorem args_run (hp : Placed code k) {c : Call} (he : Entry c) (hr : c.ρ.Acc) (hre : SeedsReserveFor c.ρ (HoleKept c.m0) c.rt c.S) :
    Eventually c.ρ.tr (fun st ↦ (st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧ ArgsPost c.rt c.S c.σ c.p c.m0 st.data) ∨ c.ρ.Stp st)
      ⟨c.m0, Kraken.label! ProverX64V3Clmul.Execute.PredictionArgs.entryLabel⟩ := by
  rw [hp.label (j := 0) (by rfl), Nat.add_zero]
  exact Cfg.spec2R node (heap c) (fact c) (μ c) (step hp he hr hre) (j := 0) (entry_at he)

end

end ProverX64V3Clmul.Execute.SegRun.Args
