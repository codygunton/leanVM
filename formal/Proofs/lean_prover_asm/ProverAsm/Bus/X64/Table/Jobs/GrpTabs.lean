module

public import ProverAsm.Bus.X64.Table.Jobs.Tabs
public import Bridge.ProverX64V3Clmul.Code.Bus.FoldAndMessageClosure0Closure1

/-!
# The job of `table_sumcheck::fold_and_message`: the block's sums, as tables

Where a block's two sums of products lie while the groups are added (`locA`, `locB`), and one group's stretch of code as a table of terms.
-/

namespace ProverAsm.Bus.X64.Table.Fold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.FieldE
open ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.KeccakGkr.RowsSums (Term den addT redT coefT)
open ProverX64V3Clmul.Bus.FoldAndMessageClosure0Closure1 (code)

@[expose] public section

/-- Four lanes in a register, or in the frame at RSP's offset `o`. -/
def vL (r : RegMm) (j : Nat) : Loc := .vr r j
def fL (o j : Nat) : Loc := .mem 0 (8 + o + 8 * j)

/-- The place of a word of a sum: `ls` its twelve registers, by half, coefficient, and parity of the lane. -/
def locOf (ls : List (Nat → Loc)) (l c : Nat) (h : Bool) : Loc := ls.getD (6 * (l / 4) + (2 * c + l % 2)) (fL 0) (2 * (l % 4 / 2) + h.toNat)

/-- The sum of the products of the lower rows (the upper ones if `at_one`). -/
def locA : Nat → Nat → Bool → Loc :=
  locOf [fL 288, fL 416, vL .mm1, fL 352, fL 320, fL 384, fL 448, fL 48, fL 80, fL 144, fL 112, fL 176]

/-- The sum of the products of the differences. -/
def locB : Nat → Nat → Bool → Loc :=
  locOf [fL 480, fL 544, fL 512, fL 576, fL 608, fL 640, vL .mm13, vL .mm9, vL .mm11, vL .mm4, vL .mm3, vL .mm2]

/-- A sum's words at their places, lane `l`'s words of coefficient `c` the terms `t l c`. -/
def sumTab (loc : Nat → Nat → Bool → Loc) (t : Nat → Nat → Bool → List Term) : Tab :=
  (List.range 8).flatMap fun l ↦ (List.range 3).flatMap fun c ↦ [false, true].map fun h ↦ (loc l c h, t l c h)

/-- The names of unreduced elements from `q` on: the low words, then the high ones. -/
def prodN (q l c : Nat) (h : Bool) : List Term := nmT (3 * (q + 8 * h.toNat + l) + c)

/-- **One group's stretch**: the two columns of the folded block below, and above; `one` whether the products are of the upper ones. -/
def gp (one : Bool) : Ph where
  sizes := [2088, 384, 384]
  ro := []
  regs := [(.rsp, .ptr 0 8)]
  bounds := [alignFact 1 32, alignFact 2 32]
  aliases := [(.bin .add .W64 (.reg .rcx) (.reg .r14), if one then 2 else 1, -192), (.bin .add .W64 (.reg .r10) (.reg .r14), 1, 352),
    (.bin .add .W64 (.reg .r13) (.reg .r14), 2, 352)]
  keep := [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]
  lim := [(0, 56, 216), (0, 296, 680), (0, 1384, 1544)]

def grpV : List RegMm := [.mm1, .mm2, .mm3, .mm4, .mm9, .mm11, .mm13]

/-- Lanes `l` of the columns below are the elements `l` and `8 + l`, above `16 + l` and `24 + l`; the sums' are from `32` and `48` on. -/
def grpT0 : Tab := vecTab 1 0 (·) ++ vecTab 1 192 (8 + ·) ++ vecTab 2 0 (16 + ·) ++ vecTab 2 192 (24 + ·) ++ sumTab locA (prodN 32) ++ sumTab locB (prodN 48)

def grpT1 (one : Bool) : Tab :=
  let o := if one then 16 else 0
  sumTab locA (fun l c h ↦ addT (prodN 32 l c h) (coefT h [o + l] [o + 8 + l] c)) ++
    sumTab locB (fun l c h ↦ addT (prodN 48 l c h) (coefT h [l, 16 + l] [8 + l, 24 + l] c))

def grpChain (one : Bool) : Option Tab := (gp one).segT code 1121 1324 grpV grpV ((grpT1 one).map (·.1)) grpT0

end

public theorem grpChain_ok (one : Bool) : (grpChain one).any (sameT · (grpT1 one)) = true := by cases one <;> decide +kernel

end ProverAsm.Bus.X64.Table.Fold
