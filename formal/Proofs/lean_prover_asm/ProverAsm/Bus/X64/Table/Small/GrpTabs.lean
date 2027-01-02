module

public import ProverAsm.Bus.X64.Table.Jobs.TailTabs
public import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckMessageSmall

/-!
# `table_sumcheck::message_small`: one group's products, as tables

Where the two sums of products lie while the groups are added (`locA`, `locB`), and the code from the loop's head to its counters as a table of terms.
-/

namespace ProverAsm.Bus.X64.Table.Small

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.FieldE
open ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.KeccakGkr.RowsSums (Term den addT redT coefT)
open ProverAsm.Bus.X64.Table.Fold (vL fL locOf sumTab prodN)

@[expose] public section

/-- The sum of the products of the lower rows (the upper ones if `at_one`). -/
def locA : Nat → Nat → Bool → Loc :=
  locOf [fL 176, fL 208, vL .mm7, fL 144, fL 80, fL 112, fL 464, fL 592, fL 432, fL 560, fL 496, fL 528]

/-- The sum of the products of the differences. -/
def locB : Nat → Nat → Bool → Loc :=
  locOf [fL 624, fL 688, fL 656, fL 720, vL .mm15, fL 0, vL .mm12, vL .mm9, vL .mm10, vL .mm5, vL .mm3, vL .mm0]

/-- The address `(r, RSI, 2)`. -/
def idx2 (r : Reg64) : Sym := .bin .add .W64 (.reg r) (.bin .mul .W64 (.reg .rsi) (.lit 2))

/-- **One group's stretch**: the group's two columns of the lower block (region `1`) and of the upper one (region `2`); `one` whether the first products are
of the upper ones. -/
def gp (one : Bool) : Ph where
  sizes := [1448, 384, 384]
  ro := []
  regs := [(.rsp, .ptr 0 8)]
  bounds := [alignFact 1 32, alignFact 2 32]
  aliases := [(idx2 .rcx, if one then 2 else 1, 352), (idx2 .r13, 1, 352), (idx2 .rbp, 2, 352)]
  keep := [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]
  lim := [(0, 8, 40), (0, 88, 248), (0, 440, 760), (0, 936, 968), (0, 1000, 1032), (0, 1128, 1288)]

def grpV : List RegMm := [.mm0, .mm3, .mm5, .mm7, .mm9, .mm10, .mm12, .mm15]

/-- Lanes `l` of the columns below are the elements `l` and `8 + l`, above `16 + l` and `24 + l`; the sums' are from `32` and `48` on. -/
def grpT0 : Tab := vecTab 1 0 (·) ++ vecTab 1 192 (8 + ·) ++ vecTab 2 0 (16 + ·) ++ vecTab 2 192 (24 + ·) ++ sumTab locA (prodN 32) ++ sumTab locB (prodN 48)

def grpT1 (one : Bool) : Tab :=
  let o := if one then 16 else 0
  sumTab locA (fun l c h ↦ addT (prodN 32 l c h) (coefT h [o + l] [o + 8 + l] c)) ++
    sumTab locB (fun l c h ↦ addT (prodN 48 l c h) (coefT h [l, 16 + l] [8 + l, 24 + l] c))

/-- The directives where a walk stops. -/
def cuts : List Nat := [30, 108, 126, 135, 182, 195, 201, 255, 268, 337, 545, 578, 1017, 1037, 1045, 1051, 1055, 1060, 1065]

end

end ProverAsm.Bus.X64.Table.Small
