module

public import ProverX64V3Clmul.Shim.ProgramNew.Err.Cuts
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Commit.X64.Finish.Kit
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Shim.ProgramNew.Err.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Isa.ProgramNew

namespace ProverX64V3Clmul.Shim.ProgramNew.Err

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

sym_walk wErr := run code jt cuts err.i err.S

sym_walk wErrD := run code jt cuts errD.i errD.S

sym_walk wErr87 := run code jt cuts err87.i err87.S

sym_walk wErrF := run code jt cuts errF.i errF.S

/-! ## The leaves' checks -/

open ProverAsm.Commit.X64.Finish (tailOk)

/-- The leaves' writes: the call's return address and the slot's two words. -/
abbrev limC : List (Nat × Nat × Nat) := [(0, 0, 8), (1, 0, 16)]

theorem chkErr : callOk2 [] [] [] err errD 11 wErr.S0 limC [] [] = true := by decide +kernel
theorem covErr : (err.dirty ++ limC ++ []).all (covered [] [] err errD) = true := by decide +kernel
theorem wrErr : writesWithin wErr.S0 limC = true := by decide +kernel
theorem rdiErr : wErr.S0.reg .rdi = some (.ptr 2 0) := by decide +kernel
theorem rspErr : wErr.S0.reg .rsp = some (.ptr 0 0) := by decide +kernel

theorem exitD : exitOk fsz errD.toCut wErrD.S0 (.var 16) [] = true := by decide +kernel
theorem wrD0 : writesWithin wErrD.S0 [] = true := by decide +kernel
theorem tailD : tailOk fsz errD.toCut wErrD.S1 [] = true := by decide +kernel
theorem wrD1 : writesWithin wErrD.S1 [] = true := by decide +kernel
theorem rdiD : wErrD.S1.reg .rdi = some (.var 31) := by decide +kernel

theorem chk87 : callOk2 [] [] [] err87 errF 11 wErr87.S1 limC [] [] = true := by decide +kernel
theorem cov87 : (err87.dirty ++ limC ++ []).all (covered [] [] err87 errF) = true := by
  decide +kernel
theorem wr87 : writesWithin wErr87.S1 limC = true := by decide +kernel
theorem rdi87 : wErr87.S1.reg .rdi = some (.var 31) := by decide +kernel
theorem rsp87 : wErr87.S1.reg .rsp = some (.ptr 0 0) := by decide +kernel

theorem tailF : tailOk fsz errF.toCut wErrF.S0 [] = true := by decide +kernel
theorem wrF : writesWithin wErrF.S0 [] = true := by decide +kernel
theorem rdiF : wErrF.S0.reg .rdi = some (.ptr 2 0) := by decide +kernel

end

end ProverX64V3Clmul.Shim.ProgramNew.Err
