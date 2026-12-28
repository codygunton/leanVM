module

public import ProverX64V3Clmul.KeccakGkr.RowsSums.Cuts12
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenRowsAndSumsClosure12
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

rows_tab e751 := some []
rows_tab e809 := tabOf OpenRowsAndSumsClosure12.code cuts D nm809 gs809 c751 c809 e751
rows_tab e850 := tabOf OpenRowsAndSumsClosure12.code cuts D nm850 gs850 c809 c850 e809
rows_tab e858 := tabOf OpenRowsAndSumsClosure12.code cuts D nm858 gs858 c850 c858 e850
rows_tab e877 := tabOf OpenRowsAndSumsClosure12.code cuts D nm877 gs877 c858 c877 e858
rows_tab e922 := tabOf OpenRowsAndSumsClosure12.code cuts D nm922 gs922 c877 c922 e877
rows_tab e932 := tabOf OpenRowsAndSumsClosure12.code cuts D nm932 gs932 c922 c932 e922

theorem s809 : stageOk D nm809 gs809 c751 c809 22 w751.S0 limO limF e751 e809 = true := by decide +kernel

theorem s850 : stageOk D nm850 gs850 c809 c850 22 w809.S0 limO limF e809 e850 = true := by decide +kernel

theorem s858 : stageOk D nm858 gs858 c850 c858 22 w850.S0 limO limF e850 e858 = true := by decide +kernel

theorem s877 : stageOk D nm877 gs877 c858 c877 22 w858.S0 limO limF e858 e877 = true := by decide +kernel

theorem s922 : stageOk D nm922 gs922 c877 c922 22 w877.S0 limO limF e877 e922 = true := by decide +kernel

theorem s932 : stageOk D nm932 gs932 c922 c932 22 w922.S0 limO limF e922 e932 = true := by decide +kernel

end

end ProverX64V3Clmul.KeccakGkr.RowsSums.C12
