module

public import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.RowWalks
public meta import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.RowWalks
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverPartClosure1
import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# A task's head and end, run by the symbolic executor (x86-64)
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.Buckets

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.ProverPartClosure1

@[expose] public section

/-- At `84`: the frame; the closure's words, the layer, the witness, the slot. -/
def tskT : Tp where
  f0 := 320
  sz := [24, 32, 88, 72]
  ro := [1, 2, 3, 4]
  regs := [(.rdx, .lit 1)]
  aliases := [(.reg .r13, 1, 0), (.load 1 0 8, 2, 0), (.load 2 24 8, 3, 0), (.reg .rbx, 4, 0)]

/-- After the division, RAX the quotient: the frame; the layer, the round. -/
def rndT : Tp where
  f0 := 320
  sz := [32, 8]
  ro := [1, 2]
  aliases := [(.reg .rcx, 1, 0), (adS (.load 1 8 8) (.bin .mul .W64 (.reg .rax) (.lit 8)), 2, 0)]

/-- At the call of `Witness::layer`: the word that takes the return address. -/
def callS : SState := initRo [] [8] [(.rsp, .ptr 0 8)] [] [] []

/-- At `1863`: the frame's first words. -/
def smT2 : Tp where
  f0 := 320

/-- At `124`: the slot. -/
def sltT : Tp where
  f0 := 32
  sz := [72]
  ro := [1]
  aliases := [(.reg .rbx, 1, 0)]

end

set_option Elab.async false

sym_walk wTsk := runZ code jumps [104, 112, 1966] 0 84 tskT.tpl.S
sym_walk wR64 := runZ code jumps [123, 1961] 0 105 rndT.tpl.S
sym_walk wR32 := runZ code jumps [123, 1961] 0 113 rndT.tpl.S
sym_walk wLay := run code jumps [] 123 callS
sym_walk wSlt := runZ code jumps [128] 0 124 sltT.tpl.S
sym_walk wFin := runZ code jumps [84, 1869] 0 1863 smT2.tpl.S

public section

#print wTsk
#print wR64
#print wR32
#print wLay
#print wSlt
#print wFin
#eval (wTsk.S0.regs)
#eval (wTsk.S1.regs, wTsk.S1.mem)
#eval (wTsk.S2.regs, wTsk.S2.mem)
#eval (wR64.S0.regs, wR64.S0.mem)
#eval (wR64.S1.regs, wR64.S1.mem)
#eval (wR32.S1.regs, wR32.S1.mem)
#eval (wLay.S0.regs, wLay.S0.mem)
#eval (wSlt.S0.regs, wSlt.S0.mem)
#eval (wFin.S0.regs, wFin.S0.mem)

end

end ProverX64V3Clmul.KeccakGkr.Layer.Buckets
