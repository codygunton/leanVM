module

public import ProverAsm.Bus.X64.Products.Kit.Frame
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith
public meta import ProverAsm.Bus.X64.Products.Kit.Frame
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# The roots of `prove_products_with` (1207 to 1457): the walks besides the two inlined `add_scalar`

- `atRoots` (1207): the three trees' levels are built. The code copies their `Vec`s, reads each tree's root and asserts that the first two are equal; it comes to the first root's count (1272).
- `atThird` (1308): between the two: the third root's limbs are loaded.
- `atLast` (1344): after the two: the walk's values and the words that no step changes are written; it comes to the head of the steps (1457).
-/

namespace ProverAsm.Bus.X64.Products.Roots

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Kit
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- The `n` words from `o` of the frame are the ghosts from `g`. -/
def run8 (o g n : Nat) : List Write := (List.range n).map fun i ↦ fw (o + 8 * i) (.var (g + i))

/-- **The levels are built.** Regions 1 to 3 are the `Vec`s of the trees' last levels, 4 to 6 their first elements, 7 the `ProverState`. Ghosts: 26 the depth, 27 three times it, 28 to 36 the three `Vec`s of levels,
37 to 45 the limbs of the roots, 46 to 48 the lengths of the last levels. -/
def atRoots : Cut2 where
  i := 1207
  rs := [(17, frameSize), (18, 24), (19, 24), (20, 24), (21, 24), (22, 24), (23, 24), (24, 288)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 25), (.r15, .lit 576460752303423488)]
  words := [⟨1, 8, 8, .ptr 4 0⟩, ⟨2, 8, 8, .ptr 5 0⟩, ⟨3, 8, 8, .ptr 6 0⟩, ⟨1, 16, 8, .var 46⟩, ⟨2, 16, 8, .var 47⟩, ⟨3, 16, 8, .var 48⟩, ⟨4, 0, 8, .var 37⟩, ⟨4, 8, 8, .var 38⟩, ⟨4, 16, 8, .var 39⟩,
    ⟨5, 0, 8, .var 40⟩, ⟨5, 8, 8, .var 41⟩, ⟨5, 16, 8, .var 42⟩, ⟨6, 0, 8, .var 43⟩, ⟨6, 8, 8, .var 44⟩, ⟨6, 16, 8, .var 45⟩, ⟨7, 0, 8, .lit 0⟩, fw 64 (.ptr 7 0), fw 120 (.var 26), fw 576 (.var 27)] ++ run8 672 28 9
  aliases := [(.bin .add .W64 (.var 29) (.bin .mul .W64 (.var 27) (.lit 8)), 1, 0), (.bin .add .W64 (.var 32) (.bin .mul .W64 (.var 27) (.lit 8)), 2, 0),
    (.bin .add .W64 (.var 35) (.bin .mul .W64 (.var 27) (.lit 8)), 3, 0)]
  bounds := ([2624, 2656, 2720].map fun o ↦ alignFactAt 0 (o + 8) 32) ++ [672, 720].map fun o ↦ alignFactAt 0 (o + 8) 16
  ro := [1, 2, 3, 4, 5, 6, 7]

/-- **Between the two**: the third root's limbs are at 2768. -/
def atThird : Cut2 where
  i := 1308
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r13, .lit 576460752303423488), (.rcx, .var 19)]
  words := run8 2768 20 3

/-- **After the two**: ghosts 20 to 28 are the limbs of the three roots, 29 the number of the first tree's stored leaves, 30 the depth, 31 to 36 the lengths and addresses of the three copies of the runs. -/
def atLast : Cut2 where
  i := 1344
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r13, .lit 576460752303423488), (.rdx, .var 19)]
  words := run8 2720 20 9 ++ [fw 328 (.var 29), fw 120 (.var 30), fw 1208 (.var 31), fw 1200 (.var 32), fw 2304 (.var 33), fw 1720 (.var 34), fw 480 (.var 35), fw 632 (.var 36),
    fw 2608 (.lit 384307168202282326)]
  bounds := [2720, 2752, 2944, 2976].map fun o ↦ alignFactAt 0 (o + 8) 32

def cuts : List Nat := [1272, 1311, 1358, 1457, 8805, 8811, 9052, 9055]

sym_walk wRoots := run code jumpTargets cuts atRoots.i atRoots.S
sym_walk wThird := run code jumpTargets cuts atThird.i atThird.S
sym_walk wLast := run code jumpTargets cuts atLast.i atLast.S

end

end ProverAsm.Bus.X64.Products.Roots
