module

public import ProverAsm.Bus.X64.Products.Two.Cuts
public import ProverAsm.Bus.X64.Products.FoldWord

/-!
# The last round's fold: the odd row (5897 to 6056)

A tree with one row stored has its four values folded against the identity: each is `v + (v + 1) * c`. `oddW` has the twelve words that the code stores.
-/

namespace ProverAsm.Bus.X64.Products.Round.Last

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.FoldWord
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- **The odd row at 5658**, of the tree `t`. Region 1 has its four values, whose limbs are ghosts 25 to 36; region 2 is the new block; regions 3 and 4 are the constant one and the reduction's table. The challenge's limbs are
ghosts 22 to 24. -/
def odd (t : Nat) : Cut2 where
  i := 5658
  rs := [(17, frameSize), (18, 96), (19, 96), (20, 32), (21, 32)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 0 ((1808 + 104 * t + 8 : Nat) : Int)), (.r12, .ptr 2 0), (.r13, .lit 576460752303423488), (.r14, .lit 0), (.r15, .lit 4)]
  words := [fw 40 (.lit 4), fw (1808 + 104 * t + 8) (.ptr 1 0), fw (1808 + 104 * t + 16) (.lit 4), fw 1216 (.var 22), fw 1224 (.var 23), fw 1232 (.var 24)] ++ ((List.range 12).map fun i ↦ ⟨1, 8 * i, 8, .var (25 + i)⟩) ++
    [⟨3, 0, 8, .lit 1⟩, ⟨4, 0, 8, .lit ProverAsm.Field.Lanes.tab0⟩, ⟨4, 8, 8, .lit ProverAsm.Field.Lanes.tab1⟩, ⟨4, 16, 8, .lit ProverAsm.Field.Lanes.tab0⟩, ⟨4, 24, 8, .lit ProverAsm.Field.Lanes.tab1⟩]
  labels := [(".LCPI384_8", 3), (".LCPI384_5", 4)]
  bounds := [alignFact 4 32]
  ro := [1, 3, 4]

end

end ProverAsm.Bus.X64.Products.Round.Last
