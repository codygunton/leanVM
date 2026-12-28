module

public import ProverX64V3Clmul.KeccakGkr.RowsSums.Cuts1
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenRowsAndSumsClosure1
public import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.KeccakGkr.RowsSums.Cuts1
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenRowsAndSumsClosure1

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

rows_tab e813 := some []
rows_tab e850 := tabOf OpenRowsAndSumsClosure1.code cuts D nm850 gs850 c813 c850 e813
rows_tab e896 := tabOf OpenRowsAndSumsClosure1.code cuts D nm896 gs896 c850 c896 e850
rows_tab e945 := tabOf OpenRowsAndSumsClosure1.code cuts D nm945 gs945 c896 c945 e896
rows_tab e978 := tabOf OpenRowsAndSumsClosure1.code cuts D nm978 gs978 c945 c978 e945
rows_tab e1028 := tabOf OpenRowsAndSumsClosure1.code cuts D nm1028 gs1028 c978 c1028 e978

theorem s850 : stageOk D nm850 gs850 c813 c850 15 w813.S0 limO limF e813 e850 = true := by decide +kernel

theorem s896 : stageOk D nm896 gs896 c850 c896 15 w850.S0 limO limF e850 e896 = true := by decide +kernel

theorem s945 : stageOk D nm945 gs945 c896 c945 15 w896.S0 limO limF e896 e945 = true := by decide +kernel

theorem s978 : stageOk D nm978 gs978 c945 c978 15 w945.S0 limO limF e945 e978 = true := by decide +kernel

theorem s1028 : stageOk D nm1028 gs1028 c978 c1028 15 w978.S0 limO limF e978 e1028 = true := by decide +kernel

end

end ProverX64V3Clmul.KeccakGkr.RowsSums.C1
