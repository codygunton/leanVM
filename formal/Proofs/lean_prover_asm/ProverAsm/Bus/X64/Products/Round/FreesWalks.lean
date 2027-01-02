module

public import ProverAsm.Bus.X64.Products.Kit.Walk
public import Elf.X64.Got
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith
public meta import ProverAsm.Bus.X64.Products.Kit.Walk
public meta import Elf.X64.Got
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# The end of a round of `prove_products_with`: the walks

From directive 8474 the code frees the three buffers of the weights, each where its capacity is not zero, loads R13 again, and goes to the next round's head (5159).
-/

namespace ProverAsm.Bus.X64.Products.Round

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Kit
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code)

set_option Elab.async false

@[expose] public section

/-- **The free of a buffer** at directive `i`, its capacity at `o` of the frame and its address after it. Region 1 is the GOT slot of `free`, at ghost 18; RBP is ghost 19. -/
def freeCut (i o ret : Nat) : Cut2 where
  i := i
  rs := [(17, 3080), (18, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 19)]
  words := [⟨1, 0, 8, .label "free"⟩, fw o (.var 20), fw (o + 8) (.var 21)]
  labels := [(gotLabel "free", 1)]
  ro := [1]
  ret := ret

/-- **The round's end**: the next round at 2864 and the number of rounds at 2880. -/
def endCut : Cut2 where
  i := 8492
  rs := [(17, 3080)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 19)]
  words := [fw 2864 (.var 20), fw 2880 (.var 21)]

/-- The jumps of this stretch. -/
def jt : List (Nat × Nat) := [(8476, 8480), (8482, 8486), (8488, 8492), (8497, 5159), (8498, 2689)]

def cuts : List Nat := [8480, 8486, 8492, 5159, 2689]

sym_walk wLo := run code jt cuts (freeCut 8474 1728 8480).i (freeCut 8474 1728 8480).S
sym_walk wHi := run code jt cuts (freeCut 8480 1752 8486).i (freeCut 8480 1752 8486).S
sym_walk wLo8 := run code jt cuts (freeCut 8486 1776 8492).i (freeCut 8486 1776 8492).S
sym_walk wEnd := run code jt cuts endCut.i endCut.S

end

end ProverAsm.Bus.X64.Products.Round
