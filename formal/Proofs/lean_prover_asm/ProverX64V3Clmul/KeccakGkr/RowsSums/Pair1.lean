module

public import ProverX64V3Clmul.KeccakGkr.RowsSums.Cuts1
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenRowsAndSumsClosure1
public import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.KeccakGkr.RowsSums.Cuts1
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenRowsAndSumsClosure1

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

rows_tab e164 := some []
rows_tab e201 := tabOf OpenRowsAndSumsClosure1.code cuts D nm201 gs201 c164 c201 e164
rows_tab e245 := tabOf OpenRowsAndSumsClosure1.code cuts D nm245 gs245 c201 c245 e201
rows_tab e283 := tabOf OpenRowsAndSumsClosure1.code cuts D nm283 gs283 c245 c283 e245
rows_tab e319 := tabOf OpenRowsAndSumsClosure1.code cuts D nm319 gs319 c283 c319 e283
rows_tab e355 := tabOf OpenRowsAndSumsClosure1.code cuts D nm355 gs355 c319 c355 e319
rows_tab e396 := tabOf OpenRowsAndSumsClosure1.code cuts D nm396 gs396 c355 c396 e355
rows_tab e453 := tabOf OpenRowsAndSumsClosure1.code cuts D nm453 gs453 c396 c453 e396
rows_tab e551 := tabOf OpenRowsAndSumsClosure1.code cuts D nm551 gs551 c453 c551 e453
rows_tab e681 := tabOf OpenRowsAndSumsClosure1.code cuts D nm681 gs681 c551 c681 e551
rows_tab e774 := tabOf OpenRowsAndSumsClosure1.code cuts D nm774 gs774 c681 c774 e681

theorem s201 : stageOk D nm201 gs201 c164 c201 15 w164.S0 limP limF e164 e201 = true := by decide +kernel

theorem s245 : stageOk D nm245 gs245 c201 c245 15 w201.S0 limP limF e201 e245 = true := by decide +kernel

theorem s283 : stageOk D nm283 gs283 c245 c283 15 w245.S0 limP limF e245 e283 = true := by decide +kernel

theorem s319 : stageOk D nm319 gs319 c283 c319 15 w283.S0 limP limF e283 e319 = true := by decide +kernel

theorem s355 : stageOk D nm355 gs355 c319 c355 15 w319.S0 limP limF e319 e355 = true := by decide +kernel

theorem s396 : stageOk D nm396 gs396 c355 c396 15 w355.S0 limP limF e355 e396 = true := by decide +kernel

theorem s453 : stageOk D nm453 gs453 c396 c453 15 w396.S0 limP limF e396 e453 = true := by decide +kernel

theorem s551 : stageOk D nm551 gs551 c453 c551 15 w453.S0 limP limF e453 e551 = true := by decide +kernel

theorem s681 : stageOk D nm681 gs681 c551 c681 15 w551.S0 limP limF e551 e681 = true := by decide +kernel

theorem s774 : stageOk D nm774 gs774 c681 c774 15 w681.S0 limP limF e681 e774 = true := by decide +kernel

end

end ProverX64V3Clmul.KeccakGkr.RowsSums.C1
