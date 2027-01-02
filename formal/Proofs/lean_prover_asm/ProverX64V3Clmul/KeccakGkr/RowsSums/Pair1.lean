module

public import ProverX64V3Clmul.KeccakGkr.RowsSums.Cuts1
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenRowsAndSumsClosure1
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Vals
public import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.KeccakGkr.RowsSums.Cuts1
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenRowsAndSumsClosure1
import ProverAsm.Heavy

/-!
# `Closure1`'s pair of rows: its walks and its values (x86-64)

`e774` has the terms of the rows' and the sums' words.
-/

namespace ProverX64V3Clmul.KeccakGkr.RowsSums.C1

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.KeccakGkr.OpenRowsAndSumsClosure1

set_option Elab.async false

sym_walk_shared w164 := run OpenRowsAndSumsClosure1.code (jumpTable OpenRowsAndSumsClosure1.code) cuts c164.i c164.S
sym_walk_shared w201 := run OpenRowsAndSumsClosure1.code (jumpTable OpenRowsAndSumsClosure1.code) cuts c201.i c201.S
sym_walk_shared w245 := run OpenRowsAndSumsClosure1.code (jumpTable OpenRowsAndSumsClosure1.code) cuts c245.i c245.S
sym_walk_shared w283 := run OpenRowsAndSumsClosure1.code (jumpTable OpenRowsAndSumsClosure1.code) cuts c283.i c283.S
sym_walk_shared w319 := run OpenRowsAndSumsClosure1.code (jumpTable OpenRowsAndSumsClosure1.code) cuts c319.i c319.S
sym_walk_shared w355 := run OpenRowsAndSumsClosure1.code (jumpTable OpenRowsAndSumsClosure1.code) cuts c355.i c355.S
sym_walk_shared w396 := run OpenRowsAndSumsClosure1.code (jumpTable OpenRowsAndSumsClosure1.code) cuts c396.i c396.S
sym_walk_shared w453 := run OpenRowsAndSumsClosure1.code (jumpTable OpenRowsAndSumsClosure1.code) cuts c453.i c453.S
sym_walk_shared w551 := run OpenRowsAndSumsClosure1.code (jumpTable OpenRowsAndSumsClosure1.code) cuts c551.i c551.S
sym_walk_shared w681 := run OpenRowsAndSumsClosure1.code (jumpTable OpenRowsAndSumsClosure1.code) cuts c681.i c681.S

public section

@[expose] section

/-- The edges of a pair's code. -/
noncomputable def pairSteps : List TabStep := [
  (nm201, mkσ c201 w164.S0, gs201),
  (nm245, mkσ c245 w201.S0, gs245),
  (nm283, mkσ c283 w245.S0, gs283),
  (nm319, mkσ c319 w283.S0, gs319),
  (nm355, mkσ c355 w319.S0, gs355),
  (nm396, mkσ c396 w355.S0, gs396),
  (nm453, mkσ c453 w396.S0, gs453),
  (nm551, mkσ c551 w453.S0, gs551),
  (nm681, mkσ c681 w551.S0, gs681),
  (nm774, mkσ c774 w681.S0, gs774)]

/-- The tables at its cuts. -/
noncomputable def e164 : Tab := tabAt D pairSteps [] 0
noncomputable def e201 : Tab := tabAt D pairSteps [] 1
noncomputable def e245 : Tab := tabAt D pairSteps [] 2
noncomputable def e283 : Tab := tabAt D pairSteps [] 3
noncomputable def e319 : Tab := tabAt D pairSteps [] 4
noncomputable def e355 : Tab := tabAt D pairSteps [] 5
noncomputable def e396 : Tab := tabAt D pairSteps [] 6
noncomputable def e453 : Tab := tabAt D pairSteps [] 7
noncomputable def e551 : Tab := tabAt D pairSteps [] 8
noncomputable def e681 : Tab := tabAt D pairSteps [] 9
noncomputable def e774 : Tab := tabAt D pairSteps [] 10

/-- The rows' names. -/
def names2 : List (List Nat) := [[24, 25, 26, 27], [28, 29, 30, 31]]
/-- The ghosts of the sums' words at `c774`, in the registers and the frame: for the next pair, and past the pairs. -/
def ga774 (i : Nat) : Nat := [200, 203, 201, 204, 205, 206, 202, 207, 208, 209, 210, 211].getD i 0
def gx774 (i : Nat) : Nat := [200, 203, 201, 204, 205, 206, 202, 207, 212, 213, 214, 215].getD i 0

end

/-- **The tables are there, and the last one's words are the rows' and the sums'.** -/
theorem pairTabs : tabs D (fun e ↦ outC D e names2 (216 + ·) ga774 &&
    outC D e names2 (216 + ·) gx774 &&
    outC D e names2 (216 + ·) (240 + ·)) pairSteps [] = true := by
  decide +kernel

theorem pairTabs_end : (outC D e774 names2 (216 + ·) ga774 &&
    outC D e774 names2 (216 + ·) gx774 &&
    outC D e774 names2 (216 + ·) (240 + ·)) = true := by
  have h := tabs_end pairTabs 10 rfl
  exact h

theorem s201 : stageOk D nm201 gs201 c164 c201 15 w164.S0 limP limF e164 e201 = true :=
  stageOk_of (by decide +kernel) (tabs_at pairTabs 0 (by decide))

theorem s245 : stageOk D nm245 gs245 c201 c245 15 w201.S0 limP limF e201 e245 = true :=
  stageOk_of (by decide +kernel) (tabs_at pairTabs 1 (by decide))

theorem s283 : stageOk D nm283 gs283 c245 c283 15 w245.S0 limP limF e245 e283 = true :=
  stageOk_of (by decide +kernel) (tabs_at pairTabs 2 (by decide))

theorem s319 : stageOk D nm319 gs319 c283 c319 15 w283.S0 limP limF e283 e319 = true :=
  stageOk_of (by decide +kernel) (tabs_at pairTabs 3 (by decide))

theorem s355 : stageOk D nm355 gs355 c319 c355 15 w319.S0 limP limF e319 e355 = true :=
  stageOk_of (by decide +kernel) (tabs_at pairTabs 4 (by decide))

theorem s396 : stageOk D nm396 gs396 c355 c396 15 w355.S0 limP limF e355 e396 = true :=
  stageOk_of (by decide +kernel) (tabs_at pairTabs 5 (by decide))

theorem s453 : stageOk D nm453 gs453 c396 c453 15 w396.S0 limP limF e396 e453 = true :=
  stageOk_of (by decide +kernel) (tabs_at pairTabs 6 (by decide))

theorem s551 : stageOk D nm551 gs551 c453 c551 15 w453.S0 limP limF e453 e551 = true :=
  stageOk_of (by decide +kernel) (tabs_at pairTabs 7 (by decide))

theorem s681 : stageOk D nm681 gs681 c551 c681 15 w551.S0 limP limF e551 e681 = true :=
  stageOk_of (by decide +kernel) (tabs_at pairTabs 8 (by decide))

theorem s774 : stageOk D nm774 gs774 c681 c774 15 w681.S0 limP limF e681 e774 = true :=
  stageOk_of (by decide +kernel) (tabs_at pairTabs 9 (by decide))

end

end ProverX64V3Clmul.KeccakGkr.RowsSums.C1
