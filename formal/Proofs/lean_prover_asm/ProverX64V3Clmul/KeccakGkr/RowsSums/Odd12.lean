module

public import ProverX64V3Clmul.KeccakGkr.RowsSums.Cuts12
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenRowsAndSumsClosure12
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Vals
public import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.KeccakGkr.RowsSums.Cuts12
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenRowsAndSumsClosure12

/-!
# `Closure12`'s last single row: its walks and its values (x86-64)

`e932` has the terms of the row's words.
-/

namespace ProverX64V3Clmul.KeccakGkr.RowsSums.C12

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.KeccakGkr.OpenRowsAndSumsClosure12

set_option Elab.async false

sym_walk_shared w751 := run OpenRowsAndSumsClosure12.code (jumpTable OpenRowsAndSumsClosure12.code) cuts c751.i c751.S
sym_walk_shared w809 := run OpenRowsAndSumsClosure12.code (jumpTable OpenRowsAndSumsClosure12.code) cuts c809.i c809.S
sym_walk_shared w850 := run OpenRowsAndSumsClosure12.code (jumpTable OpenRowsAndSumsClosure12.code) cuts c850.i c850.S
sym_walk_shared w858 := run OpenRowsAndSumsClosure12.code (jumpTable OpenRowsAndSumsClosure12.code) cuts c858.i c858.S
sym_walk_shared w877 := run OpenRowsAndSumsClosure12.code (jumpTable OpenRowsAndSumsClosure12.code) cuts c877.i c877.S
sym_walk_shared w922 := run OpenRowsAndSumsClosure12.code (jumpTable OpenRowsAndSumsClosure12.code) cuts c922.i c922.S

public section

@[expose] section

/-- The edges of the last single row's code. -/
noncomputable def oddSteps : List TabStep := [
  (nm809, mkσ c809 w751.S0, gs809),
  (nm850, mkσ c850 w809.S0, gs850),
  (nm858, mkσ c858 w850.S0, gs858),
  (nm877, mkσ c877 w858.S0, gs877),
  (nm922, mkσ c922 w877.S0, gs922),
  (nm932, mkσ c932 w922.S0, gs932)]

/-- The tables at its cuts. -/
noncomputable def e751 : Tab := tabAt D oddSteps [] 0
noncomputable def e809 : Tab := tabAt D oddSteps [] 1
noncomputable def e850 : Tab := tabAt D oddSteps [] 2
noncomputable def e858 : Tab := tabAt D oddSteps [] 3
noncomputable def e877 : Tab := tabAt D oddSteps [] 4
noncomputable def e922 : Tab := tabAt D oddSteps [] 5
noncomputable def e932 : Tab := tabAt D oddSteps [] 6

def gr932 (i : Nat) : Nat := [200, 201, 202, 109, 110, 111, 115, 116, 117, 203, 204, 205].getD i 0

end

/-- **The tables are there, and the last one's words are the rows' and the sums'.** -/
theorem oddTabs : tabs D (fun e ↦ outC D e [[24, 3, 5, 28]] gr932 id) oddSteps [] = true := by
  decide +kernel

theorem oddTabs_end : (outC D e932 [[24, 3, 5, 28]] gr932 id) = true := by
  have h := tabs_end oddTabs 6 rfl
  exact h

theorem s809 : stageOk D nm809 gs809 c751 c809 22 w751.S0 limO limF e751 e809 = true :=
  stageOk_of (by decide +kernel) (tabs_at oddTabs 0 (by decide))

theorem s850 : stageOk D nm850 gs850 c809 c850 22 w809.S0 limO limF e809 e850 = true :=
  stageOk_of (by decide +kernel) (tabs_at oddTabs 1 (by decide))

theorem s858 : stageOk D nm858 gs858 c850 c858 22 w850.S0 limO limF e850 e858 = true :=
  stageOk_of (by decide +kernel) (tabs_at oddTabs 2 (by decide))

theorem s877 : stageOk D nm877 gs877 c858 c877 22 w858.S0 limO limF e858 e877 = true :=
  stageOk_of (by decide +kernel) (tabs_at oddTabs 3 (by decide))

theorem s922 : stageOk D nm922 gs922 c877 c922 22 w877.S0 limO limF e877 e922 = true :=
  stageOk_of (by decide +kernel) (tabs_at oddTabs 4 (by decide))

theorem s932 : stageOk D nm932 gs932 c922 c932 22 w922.S0 limO limF e922 e932 = true :=
  stageOk_of (by decide +kernel) (tabs_at oddTabs 5 (by decide))

end

end ProverX64V3Clmul.KeccakGkr.RowsSums.C12
