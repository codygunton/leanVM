module

public import ProverX64V3Clmul.Shim.ProgramNew.Enc.Check
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Shim.ProgramNew.Enc.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Isa.ProgramNew

/-!
# The encode loop's walks: the arms, the initializer's call and its return

From each arm (`arm j`), the initializer's call (`ini j`) and its return (`rin j`) to the next cuts, and their leaves' checks (`Check.lean`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Enc

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Isa.ProgramNew (code jumpTargets)
open ProverX64V3Clmul.Shim.ProgramNew

set_option Elab.async false

@[expose] public section

sym_walk wArm0 := run code jumpTargets encCuts (arm 0).i (arm 0).S
sym_walk wIni0 := run code jumpTargets encCuts (ini 0).i (ini 0).S
sym_walk wRin0 := run code jumpTargets encCuts (rin 0).i (rin 0).S
sym_walk wArm1 := run code jumpTargets encCuts (arm 1).i (arm 1).S
sym_walk wIni1 := run code jumpTargets encCuts (ini 1).i (ini 1).S
sym_walk wRin1 := run code jumpTargets encCuts (rin 1).i (rin 1).S
sym_walk wArm2 := run code jumpTargets encCuts (arm 2).i (arm 2).S
sym_walk wIni2 := run code jumpTargets encCuts (ini 2).i (ini 2).S
sym_walk wRin2 := run code jumpTargets encCuts (rin 2).i (rin 2).S
sym_walk wArm3 := run code jumpTargets encCuts (arm 3).i (arm 3).S
sym_walk wIni3 := run code jumpTargets encCuts (ini 3).i (ini 3).S
sym_walk wRin3 := run code jumpTargets encCuts (rin 3).i (rin 3).S
sym_walk wArm4 := run code jumpTargets encCuts (arm 4).i (arm 4).S
sym_walk wIni4 := run code jumpTargets encCuts (ini 4).i (ini 4).S
sym_walk wRin4 := run code jumpTargets encCuts (rin 4).i (rin 4).S
sym_walk wArm5 := run code jumpTargets encCuts (arm 5).i (arm 5).S
sym_walk wIni5 := run code jumpTargets encCuts (ini 5).i (ini 5).S
sym_walk wRin5 := run code jumpTargets encCuts (rin 5).i (rin 5).S


/-- **The arms' leaves.** -/
theorem arm_ok {j : Nat} (hj : j < 6) :
    ∃ lv, run code jumpTargets encCuts (arm j).i (arm j).S = some lv ∧ lv.all (fun lf ↦ retOkB (arm j) lf && armLeafOk j lf) = true := by
  match j, hj with
  | 0, _ => exact ⟨_, wArm0, by decide +kernel⟩
  | 1, _ => exact ⟨_, wArm1, by decide +kernel⟩
  | 2, _ => exact ⟨_, wArm2, by decide +kernel⟩
  | 3, _ => exact ⟨_, wArm3, by decide +kernel⟩
  | 4, _ => exact ⟨_, wArm4, by decide +kernel⟩
  | 5, _ => exact ⟨_, wArm5, by decide +kernel⟩
  | _ + 6, h => exact absurd h (by omega)

/-- **The initializer's calls.** -/
theorem ini_ok {j : Nat} (hj : j < 6) :
    ∃ lv, run code jumpTargets encCuts (ini j).i (ini j).S = some lv ∧ lv.all (fun lf ↦ retOkB (ini j) lf && iniLeafOk j lf) = true := by
  match j, hj with
  | 0, _ => exact ⟨_, wIni0, by decide +kernel⟩
  | 1, _ => exact ⟨_, wIni1, by decide +kernel⟩
  | 2, _ => exact ⟨_, wIni2, by decide +kernel⟩
  | 3, _ => exact ⟨_, wIni3, by decide +kernel⟩
  | 4, _ => exact ⟨_, wIni4, by decide +kernel⟩
  | 5, _ => exact ⟨_, wIni5, by decide +kernel⟩
  | _ + 6, h => exact absurd h (by omega)

/-- **The initializer's returns.** -/
theorem rin_ok {j : Nat} (hj : j < 6) :
    ∃ lv, run code jumpTargets encCuts (rin j).i (rin j).S = some lv ∧ lv.all (fun lf ↦ retOkB (rin j) lf && rinLeafOk j lf) = true := by
  match j, hj with
  | 0, _ => exact ⟨_, wRin0, by decide +kernel⟩
  | 1, _ => exact ⟨_, wRin1, by decide +kernel⟩
  | 2, _ => exact ⟨_, wRin2, by decide +kernel⟩
  | 3, _ => exact ⟨_, wRin3, by decide +kernel⟩
  | 4, _ => exact ⟨_, wRin4, by decide +kernel⟩
  | 5, _ => exact ⟨_, wRin5, by decide +kernel⟩
  | _ + 6, h => exact absurd h (by omega)

end

end ProverX64V3Clmul.Shim.ProgramNew.Enc
