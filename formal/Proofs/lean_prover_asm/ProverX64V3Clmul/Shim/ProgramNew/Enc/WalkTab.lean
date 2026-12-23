module

public import ProverX64V3Clmul.Shim.ProgramNew.Enc.Check
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Shim.ProgramNew.Enc.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Isa.ProgramNew

/-!
# The encode loop's walks: `TABLES` built and the calls of `g_pow`

From `tab j b` and each `aft j t` to the next call or the stores, and their leaves' checks.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Enc

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Isa.ProgramNew (code jumpTargets)
open ProverX64V3Clmul.Shim.ProgramNew

set_option Elab.async false

@[expose] public section

sym_walk wTab0 := run code jumpTargets encCuts (tab 0 false).i (tab 0 false).S
sym_walk wTab1 := run code jumpTargets encCuts (tab 1 false).i (tab 1 false).S
sym_walk wTab2 := run code jumpTargets encCuts (tab 2 false).i (tab 2 false).S
sym_walk wTab3 := run code jumpTargets encCuts (tab 3 false).i (tab 3 false).S
sym_walk wTab4 := run code jumpTargets encCuts (tab 4 false).i (tab 4 false).S
sym_walk wTab5 := run code jumpTargets encCuts (tab 5 false).i (tab 5 false).S
sym_walk wAft0_1 := run code jumpTargets encCuts (aft 0 1).i (aft 0 1).S
sym_walk wAft0_2 := run code jumpTargets encCuts (aft 0 2).i (aft 0 2).S
sym_walk wAft0_3 := run code jumpTargets encCuts (aft 0 3).i (aft 0 3).S
sym_walk wAft1_1 := run code jumpTargets encCuts (aft 1 1).i (aft 1 1).S
sym_walk wAft1_2 := run code jumpTargets encCuts (aft 1 2).i (aft 1 2).S
sym_walk wAft1_3 := run code jumpTargets encCuts (aft 1 3).i (aft 1 3).S
sym_walk wAft2_1 := run code jumpTargets encCuts (aft 2 1).i (aft 2 1).S
sym_walk wAft3_1 := run code jumpTargets encCuts (aft 3 1).i (aft 3 1).S
sym_walk wAft3_2 := run code jumpTargets encCuts (aft 3 2).i (aft 3 2).S
sym_walk wAft3_3 := run code jumpTargets encCuts (aft 3 3).i (aft 3 3).S
sym_walk wAft4_1 := run code jumpTargets encCuts (aft 4 1).i (aft 4 1).S
sym_walk wAft4_2 := run code jumpTargets encCuts (aft 4 2).i (aft 4 2).S
sym_walk wAft4_3 := run code jumpTargets encCuts (aft 4 3).i (aft 4 3).S
sym_walk wAft5_1 := run code jumpTargets encCuts (aft 5 1).i (aft 5 1).S
sym_walk wAft5_2 := run code jumpTargets encCuts (aft 5 2).i (aft 5 2).S
sym_walk wAft5_3 := run code jumpTargets encCuts (aft 5 3).i (aft 5 3).S
sym_walk wAft5_4 := run code jumpTargets encCuts (aft 5 4).i (aft 5 4).S
sym_walk wAft5_5 := run code jumpTargets encCuts (aft 5 5).i (aft 5 5).S
sym_walk wAft5_6 := run code jumpTargets encCuts (aft 5 6).i (aft 5 6).S
sym_walk wAft5_7 := run code jumpTargets encCuts (aft 5 7).i (aft 5 7).S
sym_walk wAft5_8 := run code jumpTargets encCuts (aft 5 8).i (aft 5 8).S
sym_walk wAft5_9 := run code jumpTargets encCuts (aft 5 9).i (aft 5 9).S
sym_walk wAft5_10 := run code jumpTargets encCuts (aft 5 10).i (aft 5 10).S

/-- **`TABLES` built.** -/
theorem tab_ok {j : Nat} (hj : j < 6) (b : Bool) :
    ∃ lv, run code jumpTargets encCuts (tab j b).i (tab j b).S = some lv ∧ lv.all (fun lf ↦ retOkB (tab j b) lf && tabLeafOk j lf) = true := by
  have hS : (tab j b).S = (tab j false).S := by cases b <;> rfl
  have hi : (tab j b).i = (tab j false).i := by cases b <;> rfl
  have hR : retOkB (tab j b) = retOkB (tab j false) := by cases b <;> rfl
  rw [hS, hi, hR]
  match j, hj with
  | 0, _ => exact ⟨_, wTab0, by decide +kernel⟩
  | 1, _ => exact ⟨_, wTab1, by decide +kernel⟩
  | 2, _ => exact ⟨_, wTab2, by decide +kernel⟩
  | 3, _ => exact ⟨_, wTab3, by decide +kernel⟩
  | 4, _ => exact ⟨_, wTab4, by decide +kernel⟩
  | 5, _ => exact ⟨_, wTab5, by decide +kernel⟩
  | _ + 6, h => exact absurd h (by omega)

/-- **After the calls of `g_pow`.** -/
theorem aft_ok {j t : Nat} (hj : j < 6) (ht1 : 1 ≤ t) (ht : t ≤ nCalls j) :
    ∃ lv, run code jumpTargets encCuts (aft j t).i (aft j t).S = some lv ∧ lv.all (fun lf ↦ retOkB (aft j t) lf && aftLeafOk j t lf) = true := by
  match j, t, hj, ht1, ht with
  | 0, 1, _, _, _ => exact ⟨_, wAft0_1, by decide +kernel⟩
  | 0, 2, _, _, _ => exact ⟨_, wAft0_2, by decide +kernel⟩
  | 0, 3, _, _, _ => exact ⟨_, wAft0_3, by decide +kernel⟩
  | 1, 1, _, _, _ => exact ⟨_, wAft1_1, by decide +kernel⟩
  | 1, 2, _, _, _ => exact ⟨_, wAft1_2, by decide +kernel⟩
  | 1, 3, _, _, _ => exact ⟨_, wAft1_3, by decide +kernel⟩
  | 2, 1, _, _, _ => exact ⟨_, wAft2_1, by decide +kernel⟩
  | 3, 1, _, _, _ => exact ⟨_, wAft3_1, by decide +kernel⟩
  | 3, 2, _, _, _ => exact ⟨_, wAft3_2, by decide +kernel⟩
  | 3, 3, _, _, _ => exact ⟨_, wAft3_3, by decide +kernel⟩
  | 4, 1, _, _, _ => exact ⟨_, wAft4_1, by decide +kernel⟩
  | 4, 2, _, _, _ => exact ⟨_, wAft4_2, by decide +kernel⟩
  | 4, 3, _, _, _ => exact ⟨_, wAft4_3, by decide +kernel⟩
  | 5, 1, _, _, _ => exact ⟨_, wAft5_1, by decide +kernel⟩
  | 5, 2, _, _, _ => exact ⟨_, wAft5_2, by decide +kernel⟩
  | 5, 3, _, _, _ => exact ⟨_, wAft5_3, by decide +kernel⟩
  | 5, 4, _, _, _ => exact ⟨_, wAft5_4, by decide +kernel⟩
  | 5, 5, _, _, _ => exact ⟨_, wAft5_5, by decide +kernel⟩
  | 5, 6, _, _, _ => exact ⟨_, wAft5_6, by decide +kernel⟩
  | 5, 7, _, _, _ => exact ⟨_, wAft5_7, by decide +kernel⟩
  | 5, 8, _, _, _ => exact ⟨_, wAft5_8, by decide +kernel⟩
  | 5, 9, _, _, _ => exact ⟨_, wAft5_9, by decide +kernel⟩
  | 5, 10, _, _, _ => exact ⟨_, wAft5_10, by decide +kernel⟩
  | 0, 0, _, h, _ | 1, 0, _, h, _ | 2, 0, _, h, _ | 3, 0, _, h, _ | 4, 0, _, h, _ | 5, 0, _, h, _ => exact absurd h (by decide)
  | 0, _ + 4, _, _, h | 1, _ + 4, _, _, h | 2, _ + 2, _, _, h | 3, _ + 4, _, _, h | 4, _ + 4, _, _, h | 5, _ + 11, _, _, h => exact absurd h (by simp [nCalls])
  | _ + 6, _, h, _, _ => exact absurd h (by omega)


end

end ProverX64V3Clmul.Shim.ProgramNew.Enc
