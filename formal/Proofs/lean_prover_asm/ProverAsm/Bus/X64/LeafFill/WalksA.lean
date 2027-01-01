module

public import ProverAsm.Bus.X64.LeafFill.Edges
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Call2
public meta import ProverAsm.Bus.X64.LeafFill.Edges
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafBlockFill

/-!
# `LeafBlock::fill`: the walks and their edges, the ones and the powers

A walk from each cut (`w…`), and the checks of its leaves' edges (`e…`) and values (`v…`).
-/

namespace ProverAsm.Bus.X64.LeafFill

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Field.Lanes
open ProverX64V3Clmul.Bus.LeafBlockFill (code)

set_option Elab.async false

sym_walk wEntry := run code jt cuts entry.i entry.S
sym_walk wOnes := run code jt cuts ones.i ones.S
sym_walk wOd := run code jt cuts od.i od.S
sym_walk_shared wG1 := run code jt cuts gp1.h.i gp1.h.S
sym_walk_shared wG2 := run code jt cuts gp2.h.i gp2.h.S
sym_walk_shared wG3 := run code jt cuts gp3.h.i gp3.h.S
sym_walk_shared wG4 := run code jt cuts gp4.h.i gp4.h.S
sym_walk wPw := run code jt cuts pw.i pw.S

public section

theorem eEnt0 : eOk (sEnt0) entry od [] 8 [] wEntry.S0 [] = true := by decide +kernel
theorem eEnt1 : eOk (sEnt1) entry ones [.out] 8 [] wEntry.S1 [] = true := by decide +kernel
theorem eOnes1 : eOk (sOnes) ones ones [.out] 8 [] wOnes.S0 [(8, 0, 24)] = true := by decide +kernel
theorem eOnes0 : eOk ([]) ones od [] 8 [] wOnes.S0 [(8, 0, 24)] = true := by decide +kernel
theorem eOd2 : eOk (sPow (.lit 1) ++ [(54, .lit 1)]) od gp2.h [] 8 [] wOd.S0 [] = true := by decide +kernel
theorem eOd1 : eOk (sPow (.var 4)) od gp1.h [] 8 [] wOd.S1 [] = true := by decide +kernel
theorem eG1Ne : eOk (sPow (zPlus 1) ++ [(54, .var 50)]) gp1.h gp2.h [] 8 [] wG1.S1 [] = true := by decide +kernel
theorem eG1Te : eOk (sTurn (.var 50)) gp1.h gp1.h [] 8 [] wG1.S2 [] = true := by decide +kernel
theorem eG1No : eOk (sPow (zPlus 1) ++ [(54, accP)]) gp1.h gp2.h [] 8 [] wG1.S4 [] = true := by decide +kernel
theorem eG1To : eOk (sTurn (accP)) gp1.h gp1.h [] 8 [] wG1.S5 [] = true := by decide +kernel
theorem eG2Ne : eOk (sPow (zPlus 2) ++ [(55, .var 50)]) gp2.h gp3.h [] 8 [] wG2.S1 [] = true := by decide +kernel
theorem eG2Te : eOk (sTurn (.var 50)) gp2.h gp2.h [] 8 [] wG2.S2 [] = true := by decide +kernel
theorem eG2No : eOk (sPow (zPlus 2) ++ [(55, accP)]) gp2.h gp3.h [] 8 [] wG2.S4 [] = true := by decide +kernel
theorem eG2To : eOk (sTurn (accP)) gp2.h gp2.h [] 8 [] wG2.S5 [] = true := by decide +kernel
theorem eG3Ne : eOk (sPow (zPlus 3) ++ [(56, .var 50)]) gp3.h gp4.h [] 8 [] wG3.S1 [] = true := by decide +kernel
theorem eG3Te : eOk (sTurn (.var 50)) gp3.h gp3.h [] 8 [] wG3.S2 [] = true := by decide +kernel
theorem eG3No : eOk (sPow (zPlus 3) ++ [(56, accP)]) gp3.h gp4.h [] 8 [] wG3.S4 [] = true := by decide +kernel
theorem eG3To : eOk (sTurn (accP)) gp3.h gp3.h [] 8 [] wG3.S5 [] = true := by decide +kernel
theorem eG4Ne : eOk ([(57, .var 50)]) gp4.h pw [] 8 [] wG4.S0 [] = true := by decide +kernel
theorem eG4No : eOk ([(57, accP)]) gp4.h pw [] 8 [] wG4.S1 [] = true := by decide +kernel
theorem eG4Te : eOk (sTurn (.var 50)) gp4.h gp4.h [] 8 [] wG4.S0 [] = true := by decide +kernel
theorem eG4To : eOk (sTurn (accP)) gp4.h gp4.h [] 8 [] wG4.S1 [] = true := by decide +kernel
theorem ePwD : eOk (sCd0) pw cd [] 8 [] wPw.S0 [] = true := by decide +kernel
theorem vOnes : wordIn wOnes.S0 8 0 = some (.lit 1) ∧ wordIn wOnes.S0 8 8 = some (.lit 0) ∧ wordIn wOnes.S0 8 16 = some (.lit 0) := by decide +kernel
theorem cPw : callOk2 sCall [(.rax, 34)] [(0, 64, 38)] pw am 8 wPw.S3 [(0, 0, 320)] [(0, 64, 72)] [] = true := by decide +kernel
theorem rPw : wPw.S3.reg .rdi = some (.ptr 0 64) ∧ wPw.S3.reg .rsi = some (.lit 32) ∧ wPw.S3.reg .rdx = some (tri (shlL (.load 1 16 8) 5)) ∧ wPw.S3.reg .rsp = some (.ptr 0 0) := by decide +kernel

end

end ProverAsm.Bus.X64.LeafFill
