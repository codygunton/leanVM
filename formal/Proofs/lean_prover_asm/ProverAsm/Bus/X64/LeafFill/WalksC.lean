module

public import ProverAsm.Bus.X64.LeafFill.Edges
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Call2
public meta import ProverAsm.Bus.X64.LeafFill.Edges
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafBlockFill

/-!
# `LeafBlock::fill`: the walks and their edges, the rest of the rows

A walk from each cut (`w…`), and the checks of its leaves' edges (`e…`) and values (`v…`).
-/

namespace ProverAsm.Bus.X64.LeafFill

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Field.Lanes
open ProverX64V3Clmul.Bus.LeafBlockFill (code)

set_option Elab.async false

sym_walk_shared wG5 := run code jt cuts gp5.h.i gp5.h.S
sym_walk wFr := run code jt cuts fr.i fr.S
sym_walk wFd := run code jt cuts fd.i fd.S
sym_walk wSh := run code jt cuts sh.i sh.S
sym_walk wUt := run code jt cuts ut.i ut.S
sym_walk_shared wUp := run code jt cuts up.i up.S
sym_walk wUc := run code jt cuts uc.i uc.S
sym_walk wUk := run code jt cuts uk.i uk.S
sym_walk_shared wUv := run code jt cuts uv.i uv.S
sym_walk wEx := run code jt cuts ex2.i ex2.S

public section

theorem eG5Ne : eOk (sG5X (.var 50)) gp5.h ex [] 8 [] wG5.S0 [] = true := by decide +kernel
theorem eG5No : eOk (sG5X (accP)) gp5.h ex [] 8 [] wG5.S2 [] = true := by decide +kernel
theorem eG5Te : eOk (sTurn (.var 50)) gp5.h gp5.h [] 8 [] wG5.S1 [] = true := by decide +kernel
theorem eG5To : eOk (sTurn (accP)) gp5.h gp5.h [] 8 [] wG5.S3 [] = true := by decide +kernel
theorem eFrD : eOk ([]) fr fd [] 8 [] wFr.S0 [] = true := by decide +kernel
theorem eFdX : eOk (sFdX) fd ex [] 8 [] wFd.S0 [] = true := by decide +kernel
theorem eExS : eOk (sEx) ex2 sh [] 8 [] wEx.S0 [] = true := by decide +kernel
theorem eFdP : eOk (sFdP) fd gp5.h [] 8 [] wFd.S1 [] = true := by decide +kernel
theorem eShT1 : eOk (sShT1) sh ut [.out, .rd] 8 [] wSh.S1 [] = true := by decide +kernel
theorem eShV1 : eOk (skip ++ sU0) sh uv [.out] 8 [] wSh.S2 [] = true := by decide +kernel
theorem eShV0 : eOk (sU0) sh uv [.out] 8 [] wSh.S4 [] = true := by decide +kernel
theorem eShT0 : eOk (sShT0) sh ut [.out, .rd] 8 [] wSh.S5 [] = true := by decide +kernel
theorem eUtC : eOk (sUtC) ut uc [.out, .rd, .rd] 9 [] wUt.S0 [] = true := by decide +kernel
theorem eUtK : eOk (sUtK) ut uk [.out] 9 [] wUt.S1 [] = true := by decide +kernel
theorem eUtP : eOk (sUtP) ut up [.out, .rd, .rd, .rd, .rd, .rd] 10 [] wUt.S1 [] = true := by decide +kernel
theorem eUpK : eOk (sUpK) up uk [.out] 9 [] wUp.S4 [] = true := by decide +kernel
theorem eUcK : eOk (sUcK) uc uk [.out] 9 [] wUc.S2 [] = true := by decide +kernel
theorem eUkV : eOk (sUacc) uk uv [.out] 9 [] wUk.S0 [] = true := by decide +kernel
theorem eUkT : eOk (sUkT) uk ut [.out, .rd] 9 [] wUk.S1 [] = true := by decide +kernel
theorem eUvS0 : eOk (sUvS) uv sh [] 8 [] wUv.S0 [(8, 0, 24)] = true := by decide +kernel
theorem eUvS1 : eOk (sUvS) uv sh [] 8 [] wUv.S1 [(8, 0, 24)] = true := by decide +kernel
theorem cFr : callOk2 [] [] [] fr fd 8 wFr.S1 [(0, 0, 320)] [] [] = true := by decide +kernel
theorem rFr : wFr.S1.reg .rdi = some (.var 38) ∧ wFr.S1.reg .rsp = some (.ptr 0 0) := by decide +kernel
theorem xSh0 : exitOk 320 sh.toCut wSh.S0 (.var 16) [(0, 0, 320)] = true := by decide +kernel
theorem xSh3 : exitOk 320 sh.toCut wSh.S3 (.var 16) [(0, 0, 320)] = true := by decide +kernel
theorem rSh : wSh.S0.reg .rax = some (.var 3) ∧ wSh.S0.reg .rdx = some (.var 2) ∧ wSh.S3.reg .rax = some (.var 3) ∧ wSh.S3.reg .rdx = some (.var 2) := by decide +kernel
theorem vUvN : rowOk wUv.S0 false = true := by decide +kernel
theorem vUvO : rowOk wUv.S1 true = true := by decide +kernel

end

end ProverAsm.Bus.X64.LeafFill
