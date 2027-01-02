module

public import ProverX64V3Clmul.KeccakGkr.RowsSums.Cuts12
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenRowsAndSumsClosure12
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Vals
public import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.KeccakGkr.RowsSums.Cuts12
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenRowsAndSumsClosure12
import ProverAsm.Heavy

/-!
# `Closure12`'s pair of rows: its walks and its values (x86-64)

`e697` has the terms of the rows' and the sums' words.
-/

namespace ProverX64V3Clmul.KeccakGkr.RowsSums.C12

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.KeccakGkr.OpenRowsAndSumsClosure12

set_option Elab.async false

sym_walk_shared w188 := run OpenRowsAndSumsClosure12.code (jumpTable OpenRowsAndSumsClosure12.code) cuts c188.i c188.S
sym_walk_shared w215 := run OpenRowsAndSumsClosure12.code (jumpTable OpenRowsAndSumsClosure12.code) cuts c215.i c215.S
sym_walk_shared w240 := run OpenRowsAndSumsClosure12.code (jumpTable OpenRowsAndSumsClosure12.code) cuts c240.i c240.S
sym_walk_shared w289 := run OpenRowsAndSumsClosure12.code (jumpTable OpenRowsAndSumsClosure12.code) cuts c289.i c289.S
sym_walk_shared w317 := run OpenRowsAndSumsClosure12.code (jumpTable OpenRowsAndSumsClosure12.code) cuts c317.i c317.S
sym_walk_shared w331 := run OpenRowsAndSumsClosure12.code (jumpTable OpenRowsAndSumsClosure12.code) cuts c331.i c331.S
sym_walk_shared w360 := run OpenRowsAndSumsClosure12.code (jumpTable OpenRowsAndSumsClosure12.code) cuts c360.i c360.S
sym_walk_shared w380 := run OpenRowsAndSumsClosure12.code (jumpTable OpenRowsAndSumsClosure12.code) cuts c380.i c380.S
sym_walk_shared w414 := run OpenRowsAndSumsClosure12.code (jumpTable OpenRowsAndSumsClosure12.code) cuts c414.i c414.S
sym_walk_shared w442 := run OpenRowsAndSumsClosure12.code (jumpTable OpenRowsAndSumsClosure12.code) cuts c442.i c442.S
sym_walk_shared w461 := run OpenRowsAndSumsClosure12.code (jumpTable OpenRowsAndSumsClosure12.code) cuts c461.i c461.S
sym_walk_shared w565 := run OpenRowsAndSumsClosure12.code (jumpTable OpenRowsAndSumsClosure12.code) cuts c565.i c565.S
sym_walk_shared w633 := run OpenRowsAndSumsClosure12.code (jumpTable OpenRowsAndSumsClosure12.code) cuts c633.i c633.S

public section

@[expose] section

/-- The edges of a pair's code. -/
noncomputable def pairSteps : List TabStep := [
  (nm215, mkσ c215 w188.S0, gs215),
  (nm240, mkσ c240 w215.S0, gs240),
  (nm289, mkσ c289 w240.S0, gs289),
  (nm317, mkσ c317 w289.S0, gs317),
  (nm331, mkσ c331 w317.S0, gs331),
  (nm360, mkσ c360 w331.S0, gs360),
  (nm380, mkσ c380 w360.S0, gs380),
  (nm414, mkσ c414 w380.S0, gs414),
  (nm442, mkσ c442 w414.S0, gs442),
  (nm461, mkσ c461 w442.S0, gs461),
  (nm565, mkσ c565 w461.S0, gs565),
  (nm633, mkσ c633 w565.S0, gs633),
  (nm697, mkσ c697 w633.S0, gs697)]

/-- The tables at its cuts. -/
noncomputable def e188 : Tab := tabAt D pairSteps [] 0
noncomputable def e215 : Tab := tabAt D pairSteps [] 1
noncomputable def e240 : Tab := tabAt D pairSteps [] 2
noncomputable def e289 : Tab := tabAt D pairSteps [] 3
noncomputable def e317 : Tab := tabAt D pairSteps [] 4
noncomputable def e331 : Tab := tabAt D pairSteps [] 5
noncomputable def e360 : Tab := tabAt D pairSteps [] 6
noncomputable def e380 : Tab := tabAt D pairSteps [] 7
noncomputable def e414 : Tab := tabAt D pairSteps [] 8
noncomputable def e442 : Tab := tabAt D pairSteps [] 9
noncomputable def e461 : Tab := tabAt D pairSteps [] 10
noncomputable def e565 : Tab := tabAt D pairSteps [] 11
noncomputable def e633 : Tab := tabAt D pairSteps [] 12
noncomputable def e697 : Tab := tabAt D pairSteps [] 13

/-- The rows' names. -/
def names2 : List (List Nat) := [[24, 3, 5, 28], [25, 4, 6, 29]]
/-- The ghosts of the rows' words and of the sums' at `c697` (in the registers and the frame), and of the row's at `c932`. -/
def gr697 (i : Nat) : Nat :=
  [212, 213, 214, 109, 110, 111, 115, 116, 117, 215, 216, 217, 218, 219, 220, 112, 113, 114, 118, 119, 120, 221, 222, 223].getD i 0
def ga697 (i : Nat) : Nat := [200, 201, 202, 204, 205, 206, 203, 207, 208, 209, 210, 211].getD i 0

end

/-- **The tables are there, and the last one's words are the rows' and the sums'.** -/
theorem pairTabs : tabs D (fun e ↦ outC D e names2 gr697 ga697 && outC D e names2 gr697 (224 + ·)) pairSteps [] = true := by
  decide +kernel

theorem pairTabs_end : (outC D e697 names2 gr697 ga697 && outC D e697 names2 gr697 (224 + ·)) = true := by
  have h := tabs_end pairTabs 13 rfl
  exact h

theorem s215 : stageOk D nm215 gs215 c188 c215 22 w188.S0 limP limF e188 e215 = true :=
  stageOk_of (by decide +kernel) (tabs_at pairTabs 0 (by decide))

theorem s240 : stageOk D nm240 gs240 c215 c240 22 w215.S0 limP limF e215 e240 = true :=
  stageOk_of (by decide +kernel) (tabs_at pairTabs 1 (by decide))

theorem s289 : stageOk D nm289 gs289 c240 c289 22 w240.S0 limP limF e240 e289 = true :=
  stageOk_of (by decide +kernel) (tabs_at pairTabs 2 (by decide))

theorem s317 : stageOk D nm317 gs317 c289 c317 22 w289.S0 limP limF e289 e317 = true :=
  stageOk_of (by decide +kernel) (tabs_at pairTabs 3 (by decide))

theorem s331 : stageOk D nm331 gs331 c317 c331 22 w317.S0 limP limF e317 e331 = true :=
  stageOk_of (by decide +kernel) (tabs_at pairTabs 4 (by decide))

theorem s360 : stageOk D nm360 gs360 c331 c360 22 w331.S0 limP limF e331 e360 = true :=
  stageOk_of (by decide +kernel) (tabs_at pairTabs 5 (by decide))

theorem s380 : stageOk D nm380 gs380 c360 c380 22 w360.S0 limP limF e360 e380 = true :=
  stageOk_of (by decide +kernel) (tabs_at pairTabs 6 (by decide))

theorem s414 : stageOk D nm414 gs414 c380 c414 22 w380.S0 limP limF e380 e414 = true :=
  stageOk_of (by decide +kernel) (tabs_at pairTabs 7 (by decide))

theorem s442 : stageOk D nm442 gs442 c414 c442 22 w414.S0 limP limF e414 e442 = true :=
  stageOk_of (by decide +kernel) (tabs_at pairTabs 8 (by decide))

theorem s461 : stageOk D nm461 gs461 c442 c461 22 w442.S0 limP limF e442 e461 = true :=
  stageOk_of (by decide +kernel) (tabs_at pairTabs 9 (by decide))

theorem s565 : stageOk D nm565 gs565 c461 c565 22 w461.S0 limP limF e461 e565 = true :=
  stageOk_of (by decide +kernel) (tabs_at pairTabs 10 (by decide))

theorem s633 : stageOk D nm633 gs633 c565 c633 22 w565.S0 limP limF e565 e633 = true :=
  stageOk_of (by decide +kernel) (tabs_at pairTabs 11 (by decide))

theorem s697 : stageOk D nm697 gs697 c633 c697 22 w633.S0 limP limF e633 e697 = true :=
  stageOk_of (by decide +kernel) (tabs_at pairTabs 12 (by decide))

end

end ProverX64V3Clmul.KeccakGkr.RowsSums.C12
