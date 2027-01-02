module

public import ProverAsm.Whir.Rec.Weights.FoldWalks
import ProverAsm.Heavy
public meta import ProverAsm.Whir.Rec.Kit.Frame
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Elf.X64.Sym.Cfg.Got
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis

/-!
# The end of a level: the walks (x86-64)

After the glue (directive 6511) the code frees a buffer where its capacity is not 0, eleven times (`atF`), moves the new commitment from `2688(%rsp)` to `1680(%rsp)`, and goes to the next level (2246).
-/

namespace ProverAsm.Whir.Rec.Weights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Rec.Kit
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

@[expose] public section

/-- The targets of the jumps on the way. -/
def jtT : List (Nat × Nat) := [(6512, 6515), (6517, 6520), (6522, 6525), (6528, 6553), (6530, 6533), (6535, 6538), (6540, 6543), (6542, 6548), (6545, 6548), (6550, 6553), (6567, 6571), (6573, 6577), (6579, 6583), (6585, 6589), (6599, 2246), (6600, 2453)]

def cutsT : List Nat := [6515, 6520, 6525, 6529, 6533, 6538, 6543, 6548, 6553, 6571, 6577, 6583, 6589, 2246, 2453]

/-- **A buffer is freed** where its capacity, the word at `c`, is not 0: its address is at `p`. The test is at directive `i`, the call returns to `r`. -/
def atF (i c p r : Nat) : Cut2 where
  i := i
  rs := [(17, 7832), (18, 8)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw c (.var 19), fw p (.var 20), ⟨1, 0, 8, .label "free"⟩]
  labels := [("free@GOTPCREL", 1)]
  ret := r

/-- The eleven buffers: the test, the capacity's word, the address's word, the next directive. -/
def frees : List (Nat × Nat × Nat × Nat) := [(6511, 136, 144, 6515), (6515, 3136, 3144, 6520), (6520, 3184, 3192, 6525), (6529, 1752, 1760, 6533), (6533, 1776, 1784, 6538), (6543, 1728, 1736, 6548), (6548, 1800, 1808, 6553),
  (6566, 80, 176, 6571), (6571, 192, 224, 6577), (6577, 2152, 2160, 6583), (6583, 1856, 1864, 6589)]

/-- The opened commitment's tag is read (directive 6525). -/
def atTag : Cut2 where
  i := 6525
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw 1680 (.var 19)]

/-- The tag says whether the codeword keeps a buffer (directive 6538). -/
def atKind : Cut2 where
  i := 6538
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 19)]
  words := []

/-- The new commitment moves (directive 6553): 176 bytes, from `2688` to `1680`. -/
def atMove : Cut2 where
  i := 6553
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8)]
  words := (List.range 22).map fun j ↦ fw (2688 + 8 * j) (.var (20 + j))

/-- The next level (directive 6589). -/
def atNext : Cut2 where
  i := 6589
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw 2576 (.var 19), fw 88 (.var 20)]

sym_walk wF1 := run code jtT cutsT (atF 6511 136 144 6515).i (atF 6511 136 144 6515).S
sym_walk wTag := run code jtT cutsT atTag.i atTag.S
sym_walk wKind := run code jtT cutsT atKind.i atKind.S
sym_walk wMove := run code jtT (6566 :: cutsT) atMove.i atMove.S
sym_walk wNext := run code jtT cutsT atNext.i atNext.S

end

end ProverAsm.Whir.Rec.Weights
