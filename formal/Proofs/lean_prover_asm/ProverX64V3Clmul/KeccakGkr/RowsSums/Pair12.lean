module

public import ProverX64V3Clmul.KeccakGkr.RowsSums.Cuts12
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenRowsAndSumsClosure12
public import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.KeccakGkr.RowsSums.Cuts12
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenRowsAndSumsClosure12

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

rows_tab e188 := some []
rows_tab e215 := tabOf OpenRowsAndSumsClosure12.code cuts D nm215 gs215 c188 c215 e188
rows_tab e240 := tabOf OpenRowsAndSumsClosure12.code cuts D nm240 gs240 c215 c240 e215
rows_tab e289 := tabOf OpenRowsAndSumsClosure12.code cuts D nm289 gs289 c240 c289 e240
rows_tab e317 := tabOf OpenRowsAndSumsClosure12.code cuts D nm317 gs317 c289 c317 e289
rows_tab e331 := tabOf OpenRowsAndSumsClosure12.code cuts D nm331 gs331 c317 c331 e317
rows_tab e360 := tabOf OpenRowsAndSumsClosure12.code cuts D nm360 gs360 c331 c360 e331
rows_tab e380 := tabOf OpenRowsAndSumsClosure12.code cuts D nm380 gs380 c360 c380 e360
rows_tab e414 := tabOf OpenRowsAndSumsClosure12.code cuts D nm414 gs414 c380 c414 e380
rows_tab e442 := tabOf OpenRowsAndSumsClosure12.code cuts D nm442 gs442 c414 c442 e414
rows_tab e461 := tabOf OpenRowsAndSumsClosure12.code cuts D nm461 gs461 c442 c461 e442
rows_tab e565 := tabOf OpenRowsAndSumsClosure12.code cuts D nm565 gs565 c461 c565 e461
rows_tab e633 := tabOf OpenRowsAndSumsClosure12.code cuts D nm633 gs633 c565 c633 e565
rows_tab e697 := tabOf OpenRowsAndSumsClosure12.code cuts D nm697 gs697 c633 c697 e633

theorem s215 : stageOk D nm215 gs215 c188 c215 22 w188.S0 limP limF e188 e215 = true := by decide +kernel

theorem s240 : stageOk D nm240 gs240 c215 c240 22 w215.S0 limP limF e215 e240 = true := by decide +kernel

theorem s289 : stageOk D nm289 gs289 c240 c289 22 w240.S0 limP limF e240 e289 = true := by decide +kernel

theorem s317 : stageOk D nm317 gs317 c289 c317 22 w289.S0 limP limF e289 e317 = true := by decide +kernel

theorem s331 : stageOk D nm331 gs331 c317 c331 22 w317.S0 limP limF e317 e331 = true := by decide +kernel

theorem s360 : stageOk D nm360 gs360 c331 c360 22 w331.S0 limP limF e331 e360 = true := by decide +kernel

theorem s380 : stageOk D nm380 gs380 c360 c380 22 w360.S0 limP limF e360 e380 = true := by decide +kernel

theorem s414 : stageOk D nm414 gs414 c380 c414 22 w380.S0 limP limF e380 e414 = true := by decide +kernel

theorem s442 : stageOk D nm442 gs442 c414 c442 22 w414.S0 limP limF e414 e442 = true := by decide +kernel

theorem s461 : stageOk D nm461 gs461 c442 c461 22 w442.S0 limP limF e442 e461 = true := by decide +kernel

theorem s565 : stageOk D nm565 gs565 c461 c565 22 w461.S0 limP limF e461 e565 = true := by decide +kernel

theorem s633 : stageOk D nm633 gs633 c565 c633 22 w565.S0 limP limF e565 e633 = true := by decide +kernel

theorem s697 : stageOk D nm697 gs697 c633 c697 22 w633.S0 limP limF e633 e697 = true := by decide +kernel

end

end ProverX64V3Clmul.KeccakGkr.RowsSums.C12
