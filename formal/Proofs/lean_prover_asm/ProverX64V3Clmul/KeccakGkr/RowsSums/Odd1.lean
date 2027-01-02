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
# `Closure1`'s last single row: its walks and its values (x86-64)

`e1028` has the terms of the row's words.
-/

namespace ProverX64V3Clmul.KeccakGkr.RowsSums.C1

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.KeccakGkr.OpenRowsAndSumsClosure1

set_option Elab.async false

sym_walk_shared w813 := run OpenRowsAndSumsClosure1.code (jumpTable OpenRowsAndSumsClosure1.code) cuts c813.i c813.S
sym_walk_shared w850 := run OpenRowsAndSumsClosure1.code (jumpTable OpenRowsAndSumsClosure1.code) cuts c850.i c850.S
sym_walk_shared w896 := run OpenRowsAndSumsClosure1.code (jumpTable OpenRowsAndSumsClosure1.code) cuts c896.i c896.S
sym_walk_shared w945 := run OpenRowsAndSumsClosure1.code (jumpTable OpenRowsAndSumsClosure1.code) cuts c945.i c945.S
sym_walk_shared w978 := run OpenRowsAndSumsClosure1.code (jumpTable OpenRowsAndSumsClosure1.code) cuts c978.i c978.S

public section

@[expose] section

/-- The edges of the last single row's code. -/
noncomputable def oddSteps : List TabStep := [
  (nm850, mkσ c850 w813.S0, gs850),
  (nm896, mkσ c896 w850.S0, gs896),
  (nm945, mkσ c945 w896.S0, gs945),
  (nm978, mkσ c978 w945.S0, gs978),
  (nm1028, mkσ c1028 w978.S0, gs1028)]

/-- The tables at its cuts. -/
noncomputable def e813 : Tab := tabAt D oddSteps [] 0
noncomputable def e850 : Tab := tabAt D oddSteps [] 1
noncomputable def e896 : Tab := tabAt D oddSteps [] 2
noncomputable def e945 : Tab := tabAt D oddSteps [] 3
noncomputable def e978 : Tab := tabAt D oddSteps [] 4
noncomputable def e1028 : Tab := tabAt D oddSteps [] 5

end

/-- **The tables are there, and the last one's words are the rows' and the sums'.** -/
theorem oddTabs : tabs D (fun e ↦ outC D e [[24, 25, 26, 27]] (200 + ·) id) oddSteps [] = true := by
  decide +kernel

theorem oddTabs_end : (outC D e1028 [[24, 25, 26, 27]] (200 + ·) id) = true := by
  have h := tabs_end oddTabs 5 rfl
  exact h

theorem s850 : stageOk D nm850 gs850 c813 c850 15 w813.S0 limO limF e813 e850 = true :=
  stageOk_of (by decide +kernel) (tabs_at oddTabs 0 (by decide))

theorem s896 : stageOk D nm896 gs896 c850 c896 15 w850.S0 limO limF e850 e896 = true :=
  stageOk_of (by decide +kernel) (tabs_at oddTabs 1 (by decide))

theorem s945 : stageOk D nm945 gs945 c896 c945 15 w896.S0 limO limF e896 e945 = true :=
  stageOk_of (by decide +kernel) (tabs_at oddTabs 2 (by decide))

theorem s978 : stageOk D nm978 gs978 c945 c978 15 w945.S0 limO limF e945 e978 = true :=
  stageOk_of (by decide +kernel) (tabs_at oddTabs 3 (by decide))

theorem s1028 : stageOk D nm1028 gs1028 c978 c1028 15 w978.S0 limO limF e978 e1028 = true :=
  stageOk_of (by decide +kernel) (tabs_at oddTabs 4 (by decide))

end

end ProverX64V3Clmul.KeccakGkr.RowsSums.C1
