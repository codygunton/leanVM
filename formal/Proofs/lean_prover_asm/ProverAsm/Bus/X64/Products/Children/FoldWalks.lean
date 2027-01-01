module

public import ProverAsm.Bus.X64.Products.Cuts
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Bus.X64.Products.FoldWord
public meta import ProverAsm.Bus.X64.Products.Cuts
public meta import ProverAsm.Bus.X64.Products.FoldWord
public meta import Elf.X64.Sym.WalkCmd

/-!
# The children's fold: its walks (x86-64)

From 2829 to 2998. The code has the two challenges at 1472 and 672, and folds each tree's four children at them into the three values at 2944. A turn of its loop is two walks: up to 2950 the two folds at the first challenge,
and from there the fold of their results at the second.
-/

namespace ProverAsm.Bus.X64.Products.Children

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Bus.X64.ProductsInto.Kernel (xo)
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- The word `o(%rsp)` of a template: region `0` starts 8 bytes below RSP. -/
abbrev fw (o : Nat) (v : Sym) : Write := ⟨0, o + 8, 8, v⟩

/-- The frame's offset `o` is a multiple of `n`. -/
abbrev al (o n : Nat) : Sym × Nat := alignFactAt 0 (o + 8) n

/-- The challenges' limbs: ghosts 20 to 22 the first's, 23 to 25 the second's. -/
def lowS (m : Nat) : Sym := .var (20 + m)
def highS (m : Nat) : Sym := .var (23 + m)

/-- A challenge in three vector registers: its limbs `0` and `1`, then `2` and `1 + 0`, then `2 + 0` and `2 + 1`. -/
def chalV (a b c : RegMm) (x : Nat → Sym) : List (RegMm × List Sym) := [(a, [x 0, x 1]), (b, [x 2, xo (x 1) (x 0)]), (c, [xo (x 2) (x 0), xo (x 2) (x 1)])]

/-- **After the draws (2829).** -/
def atC : Cut2 where
  i := 2829
  rs := [(17, 3080)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw 1472 (lowS 0), fw 1480 (lowS 1), fw 1488 (lowS 2), fw 672 (highS 0), fw 680 (highS 1), fw 688 (highS 2)]
  bounds := [al 1472 16, al 672 16]

/-- **The head of turn `t`.** Region 1 is the tree's row, its limbs the ghosts from 31 on; 30 is the number of its values. Region 2 is the table of the reduction. -/
def atF (t : Nat) : Cut2 where
  i := 2848
  rs := [(17, 3080), (18, 96), (19, 16)]
  regs := [(.rsp, .ptr 0 8), (.rax, .lit (16 + 104 * t)), (.rcx, .ptr 0 (2968 + 24 * t))]
  vregs := chalV .mm0 .mm1 .mm2 lowS ++ chalV .mm3 .mm4 .mm5 highS
  words := [fw (1816 + 104 * t) (.ptr 1 0), fw (1824 + 104 * t) (.var 30), ⟨2, 0, 8, .lit ProverAsm.Field.Lanes.tab0⟩, ⟨2, 8, 8, .lit ProverAsm.Field.Lanes.tab1⟩] ++
    (List.range 12).map fun j ↦ ⟨1, 8 * j, 8, .var (31 + j)⟩
  labels := [(".LCPI384_6", 2)]
  bounds := [alignFact 2 16]
  ro := [1, 2]

/-- **The middle of turn `t` (2950).** Ghosts 26 to 28: the fold of the row's first pair; 29, 30 and 31: that XOR the fold of the second pair. -/
def atG (t : Nat) : Cut2 where
  i := 2950
  rs := [(17, 3080)]
  regs := [(.rsp, .ptr 0 8), (.rax, .lit (16 + 104 * t)), (.rcx, .ptr 0 (2968 + 24 * t)), (.rdx, .var 28), (.r10, .var 31)]
  words := []
  vregs := chalV .mm0 .mm1 .mm2 lowS ++ chalV .mm3 .mm4 .mm5 highS ++ [(.mm6, [.var 26, .var 27]), (.mm7, [.var 29, .var 30]), (.mm15, ProverAsm.Field.Lanes.tabV)]

/-- The jumps' targets on the way. -/
def cutsF : List Nat := [2848, 2950, 2998, 8823]

sym_walk wC := run code jumpTargets cutsF atC.i atC.S
sym_walk wF0 := run code jumpTargets cutsF (atF 0).i (atF 0).S
sym_walk wF1 := run code jumpTargets cutsF (atF 1).i (atF 1).S
sym_walk wF2 := run code jumpTargets cutsF (atF 2).i (atF 2).S
sym_walk wG0 := run code jumpTargets cutsF (atG 0).i (atG 0).S
sym_walk wG1 := run code jumpTargets cutsF (atG 1).i (atG 1).S
sym_walk wG2 := run code jumpTargets cutsF (atG 2).i (atG 2).S

/-! ## The values -/

/-- Limb `m` of the sum of the row's values `i` and `i + 1`. -/
def rowS (i m : Nat) : Sym := xo (.var (31 + 3 * i + m)) (.var (34 + 3 * i + m))

/-- The three words of a value: two lanes of a vector register and a register. -/
def words3 (S : SState) (v : RegMm) (r : Reg64) : List Sym := (S.vreg v).getD [] ++ [(S.reg r).getD (.lit 0)]

/-- **The first half of a turn** leaves the fold of the first pair, and the sum of the two folds. -/
def halfOk (S : SState) : Bool :=
  let a := words3 S .mm6 .rdx; let b := words3 S .mm7 .r10
  a.length == 3 && b.length == 3 && (S.reg .r10).isSome && (S.reg .rdx).isSome &&
    (List.range 3).all fun k ↦ FoldWord.foldOk (a.getD k (.lit 0)) (31 + k) k lowS (rowS 0) && FoldWord.foldPlusOk (b.getD k (.lit 0)) (a.getD k (.lit 0)) (37 + k) k lowS (rowS 2)

/-- The word that the state has at offset `o` of the frame's region, if all its bytes are one word's. -/
def wordS (S : SState) (o : Nat) : Option Sym := match findWrite 0 o S.mem with
  | some (v, 0) => if (List.range 8).all fun i ↦ findWrite 0 (o + i) S.mem == some (v, i) then some v else none
  | _ => none

/-- **The second half of turn `t`** stores the fold of the two folds at the second challenge. -/
def turnOk (t : Nat) (S : SState) : Bool :=
  (List.range 3).all fun k ↦ match wordS S (2952 + 24 * t + 8 * k) with
    | some v => FoldWord.foldOk v (26 + k) k highS fun m ↦ .var (29 + m)
    | none => false

end

public section

theorem half0 : halfOk wF0.S1 = true := by decide +kernel
theorem half1 : halfOk wF1.S1 = true := by decide +kernel
theorem half2 : halfOk wF2.S1 = true := by decide +kernel
theorem turn0 : turnOk 0 wG0.S0 = true := by decide +kernel
theorem turn1 : turnOk 1 wG1.S0 = true := by decide +kernel
theorem turn2 : turnOk 2 wG2.S0 = true := by decide +kernel

end

end ProverAsm.Bus.X64.Products.Children
