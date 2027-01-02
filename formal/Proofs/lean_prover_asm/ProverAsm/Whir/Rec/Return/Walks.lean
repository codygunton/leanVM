module

public import ProverAsm.Whir.Rec.Weights.FreeOpt
import ProverAsm.Heavy
public meta import ProverAsm.Whir.Rec.Kit.Frame
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Elf.X64.Sym.Cfg.Got
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis

/-!
# The return: the walks (x86-64)

All ends of the recursive prover go to block `_1381` (directive 8215): the end of the last level (from 8187), and the ends where no nonce was found (7890, 8212). From there the code frees a buffer where its
capacity is not 0, block by block, and returns with BPL in AL.
-/

namespace ProverAsm.Whir.Rec.Return

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Weights
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

@[expose] public section

/-- The targets of the jumps on the way. -/
def jtR : List (Nat × Nat) := [(7892, 7895), (7897, 7900), (7902, 7905), (7908, 7911), (7910, 7916), (7913, 7916), (7918, 7921), (7923, 8215), (8190, 10085), (8192, 8195), (8197, 8200), (8202, 8205), (8207, 8210),
  (8218, 8243), (8220, 8223), (8225, 8228), (8230, 8233), (8232, 8238), (8235, 8238), (8240, 8243), (8246, 8271), (8248, 8251), (8253, 8256), (8258, 8261), (8260, 8266), (8263, 8266), (8268, 8271), (8273, 8276),
  (8278, 8288), (8280, 8283), (8285, 8288), (8290, 8293)]

def cutsR : List Nat := [7895, 7900, 7905, 7911, 7916, 7921, 8195, 8200, 8205, 8210, 8215, 8219, 8223, 8228, 8233, 8238, 8243, 8247, 8251, 8256, 8261, 8266, 8271, 8276, 8279, 8283, 8288, 8293]

/-- The buffers in the order of the code: the test, the capacity's word, the address's word, the next directive. -/
def freesR : List (Nat × Nat × Nat × Nat) := [(7890, 2104, 2112, 7895), (7895, 2760, 2768, 7900), (7900, 2784, 2792, 7905), (7911, 2736, 2744, 7916), (7916, 2808, 2816, 7921),
  (8195, 48, 96, 8200), (8200, 40, 176, 8205), (8205, 136, 144, 8210),
  (8219, 1752, 1760, 8223), (8223, 1776, 1784, 8228), (8233, 1728, 1736, 8238), (8238, 1800, 1808, 8243), (8247, 912, 816, 8251), (8251, 896, 824, 8256), (8261, 592, 808, 8266), (8266, 904, 208, 8271),
  (8271, 448, 664, 8276), (8279, 184, 464, 8283), (8283, 496, 504, 8288), (8288, 688, 696, 8293)]

/-- A tag is read from word `o` (directives 7905, 8215, 8243). -/
def atT (i o : Nat) : Cut2 where
  i := i
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw o (.var 19)]

/-- The tag in RBX says whether the codeword keeps a buffer (directives 8228, 8256). -/
def atK (i : Nat) : Cut2 where
  i := i
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 19)]
  words := []

/-- A place where nothing is read (directives 7921, 8276). -/
def atN (i : Nat) : Cut2 where
  i := i
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8)]
  words := []
  ret := 8215

/-- **The return** (directive 8293): the registers to restore, ghosts 20 to 25, and the return address, 26. -/
def atR : Cut2 where
  i := 8293
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw 7768 (.var 20), fw 7776 (.var 21), fw 7784 (.var 22), fw 7792 (.var 23), fw 7800 (.var 24), fw 7808 (.var 25), fw 7816 (.var 26)]

sym_walk wT0 := run code jtR cutsR (atT 7905 2688).i (atT 7905 2688).S
sym_walk wT1 := run code jtR cutsR (atT 8215 1680).i (atT 8215 1680).S
sym_walk wT2 := run code jtR cutsR (atT 8243 72).i (atT 8243 72).S
sym_walk wK1 := run code jtR cutsR (atK 8228).i (atK 8228).S
sym_walk wK2 := run code jtR cutsR (atK 8256).i (atK 8256).S
sym_walk wB := run code jtR cutsR (atN 7921).i (atN 7921).S
sym_walk wP := run code jtR cutsR (atN 8276).i (atN 8276).S
sym_walk wS0 := run code jtR cutsR (atN 8210).i (atN 8210).S
sym_walk wS1 := run code jtR cutsR (atN 8212).i (atN 8212).S
sym_walk wR := run code jtR cutsR atR.i atR.S

end

theorem freesR_ok : freesR.all (freeOk jtR cutsR) = true := by decide +kernel

end ProverAsm.Whir.Rec.Return
