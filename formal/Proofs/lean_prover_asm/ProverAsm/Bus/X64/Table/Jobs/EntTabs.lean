module

public import ProverAsm.Bus.X64.Table.Jobs.Goes
public import ProverAsm.Bus.X64.Table.Jobs.HeadTask
public import Bridge.ProverX64V3Clmul.Code.Bus.ExpandClosure2

/-!
# `entries` of `table_sumcheck::expand`: its stretches, as checks

`entries` (`expand::{closure#2}`) writes the state's vectors of one row block: the linear form's value, then each group's left value and the value of its right form. Its
two loops add products of an `F192x8` and an `F64x8` to a sum of eight unreduced elements that lies in twelve registers (`loc1`, `loc2`); each sum is then reduced and
stored. Every check here is a walk of the code between two cuts (`goesX`).
-/

namespace ProverAsm.Bus.X64.Table.Ent

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.FieldE
open ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.KeccakGkr.RowsSums (Term den addT prodT)
open ProverAsm.Bus.X64.Table.Fold
open ProverX64V3Clmul.Bus.ExpandClosure2 (code)

@[expose] public section

def tblE : Label := ".LCPI356_0"

/-- The linear form's sum, and a right form's. -/
def loc1 : Nat → Nat → Bool → Loc := locOf ([.mm0, .mm11, .mm9, .mm10, .mm7, .mm6, .mm5, .mm8, .mm3, .mm4, .mm1, .mm2].map vL)
def loc2 : Nat → Nat → Bool → Loc := locOf ([.mm11, .mm13, .mm10, .mm12, .mm7, .mm9, .mm6, .mm8, .mm4, .mm5, .mm2, .mm3].map vL)
def v1 : List RegMm := [.mm0, .mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7, .mm8, .mm9, .mm10, .mm11]
def v2 : List RegMm := [.mm2, .mm3, .mm4, .mm5, .mm6, .mm7, .mm8, .mm9, .mm10, .mm11, .mm12, .mm13]

/-- The reduction's table in a register. -/
def tab4 : List Nat := [ProverAsm.Field.Lanes.tab0, ProverAsm.Field.Lanes.tab1, ProverAsm.Field.Lanes.tab0, ProverAsm.Field.Lanes.tab1]
def vT : List (RegMm × List Nat) := [(.mm0, tab4)]
def keepT : List (Loc × Sym) := (List.range 4).map fun j ↦ (.vr .mm0 j, .lit (tab4.getD j 0))

def zeroT (loc : Nat → Nat → Bool → Loc) : Tab := sumTab loc fun _ _ _ ↦ []

/-- Eight words, each named as the first limb of an element. -/
def valTab (r q : Nat) : Tab := (List.range 8).map fun l ↦ (.mem r (8 * l), nmT (3 * (q + l)))

/-- The column of a term, and the address of its eight values. -/
def valS (r : Nat) : Sym := .bin .add .W64 (.reg .rsi) (.bin .shl .W64 (.load r 0 8) (.lit 6))

def colB (r : Nat) : SBool := .not (.cmp .ult .W64 (.load r 0 8) (.reg .rdx))

/-! ## The entry -/

/-- The closure's words from its second on, and the linear form's `Vec`. -/
def pe : Ph where
  sizes := [48, 24, 16]
  ro := [1, 2]
  regs := [(.rsp, .ptr 0 40), (.rdi, .ptr 1 (-8))]
  aliases := [(.load 1 0 8, 2, -8)]
  lim := [(0, 0, 40)]

def savedE : List (Reg64 × Nat) := [(.rbx, 0), (.r12, 8), (.r13, 16), (.r14, 24), (.r15, 32)]

def entOk (j : Nat) (z : Bool) : Bool :=
  goesX code pe [] [] v1 [27, 81, 374] 0 j [.rax, .r9, .r10, .rsp] ((.rsp, .ptr 0 0) :: (.r9, .load 2 8 8) :: if z then [] else [(.r10, .bin .add .W64 (.lit 224) (.load 2 0 8))])
    (savedE.map fun q ↦ (.mem 0 q.2, .reg q.1)) [] (zeroT loc1) [(zeroB (.reg .r8), true), (zeroB (.load 2 8 8), !z)]

/-! ## A term of a linear form -/

/-- The term, and the eight values of its column. `rp` is the code's pointer to the term. -/
def pm (rp : Reg64) : Ph where
  sizes := [48, 256, 64]
  ro := [1, 2]
  regs := [(.rsp, .ptr 0 0), (rp, .ptr 1 224)]
  bounds := [alignFact 1 32, alignFact 2 32]
  aliases := [(valS 1, 2, 0)]
  lim := []

def decS : Sym := .bin .sub .W64 (.reg .r9) (.lit 1)

def mixT0 (loc : Nat → Nat → Bool → Loc) : Tab := vecTab 1 64 (·) ++ valTab 2 8 ++ sumTab loc (prodN 16)
def mixT1 (loc : Nat → Nat → Bool → Loc) : Tab := sumTab loc fun l c h ↦ addT (prodN 16 l c h) (prodT h [3 * l + c] [3 * (8 + l)])

def mixOk (rp : Reg64) (vc : List (RegMm × List Nat)) (vl : List RegMm) (loc : Nat → Nat → Bool → Loc) (i e j : Nat) (b : Bool) : Bool :=
  goesX code (pm rp) vc vl (vl ++ vc.map (·.1)) [i, e, 349] i j [.rax, .r9, rp] [(.r9, decS), (rp, .ptr 1 480)] (if vc.isEmpty then [] else keepT) (mixT0 loc) (mixT1 loc) [(colB 1, true), (.not (.cmp .eq .W64 decS (.lit 0)), b)]

/-! ## The reductions -/

/-- The table and the vector that the sum is reduced into. -/
def pr1 : Ph where
  sizes := [48, 32, 192]
  ro := [1]
  labels := [(tblE, 1)]
  words := tblWords
  regs := [(.rsp, .ptr 0 0), (.rcx, .ptr 2 0)]
  bounds := [alignFact 1 32, alignFact 2 32]
  lim := [(2, 0, 192)]

def redT1 : Tab := vecTabT 2 0 fun l c ↦ redW (prodN 0 l c)

def outS (s : Sym) : Sym := .bin .add .W64 (.reg .rcx) (.bin .shl .W64 (.bin .add .W64 s (.bin .mul .W64 s (.lit 2))) (.lit 6))

def pr2 : Ph := { pr1 with regs := [(.rsp, .ptr 0 0)], aliases := [(outS (.reg .rdi), 2, 0)] }

def incS : Sym := .bin .add .W64 (.reg .r12) (.lit 1)

def red1Ok : Bool := goesX code pr1 [] v1 [.mm0] [149] 81 149 [] [] keepT (sumTab loc1 (prodN 0)) redT1 []
def red2Ok (j : Nat) (b : Bool) : Bool :=
  goesX code pr2 vT v2 [.mm0] [255, 341] 182 j [.rax, .r12] [(.r12, incS)] keepT (sumTab loc2 (prodN 0)) redT1 [(.cmp .eq .W64 incS (.reg .r10), b)]

/-! ## The groups -/

/-- The closure's words, the groups' slice and the right forms' `Vec`. -/
def pc : Ph where
  sizes := [48, 24, 16, 16]
  ro := [1, 2, 3]
  regs := [(.rsp, .ptr 0 0), (.rdi, .ptr 1 (-8))]
  aliases := [(.load 1 8 8, 2, -32), (.load 1 16 8, 3, -8)]
  lim := []

def minS : Sym := .ite (.cmp .ult .W64 (.load 3 8 8) (.load 2 8 8)) (.load 3 8 8) (.load 2 8 8)
def lastS : Sym := .bin .shr .W64 (.bin .sub .W64 (.ite (.not (.cmp .ult .W64 (.reg .r8) (.lit 3))) (.reg .r8) (.lit 2)) (.lit 1)) (.lit 1)

def ctlOk (j : Nat) (z : Bool) : Bool :=
  goesX code pc vT [] [.mm0] [255, 341] 149 j [.rax, .rbx, .rdi, .r9, .r10, .r11, .r12, .r14, .r15]
    (if z then [] else [(.r10, minS), (.r11, .load 2 0 8), (.rbx, .load 3 0 8), (.r14, .bin .shr .W64 (.reg .r8) (.lit 1)), (.r15, lastS), (.r12, .lit 0)]) keepT [] [] [(zeroB minS, !z)]

def oddS : Sym := .bin .add .W64 (.bin .mul .W64 (.reg .r12) (.lit 2)) (.lit 1)

/-- A group's left column, its right form's `Vec`, the column's eight values and the vector that they are written to. -/
def pl : Ph where
  sizes := [48, 8, 16, 64, 192]
  ro := [1, 2, 3]
  regs := [(.rsp, .ptr 0 0)]
  bounds := [alignFact 3 32, alignFact 4 32]
  aliases := [(.bin .add .W64 (.reg .r11) (.bin .shl .W64 (.reg .r12) (.lit 5)), 1, 0), (.bin .add .W64 (.reg .rbx) (.bin .mul .W64 (.bin .add .W64 (.reg .r12) (.bin .mul .W64 (.reg .r12) (.lit 2))) (.lit 8)), 2, -8),
    (valS 1, 3, 0), (outS oddS, 4, 0)]
  lim := [(4, 0, 192)]

def nextS : Sym := .bin .add .W64 (.lit 2) (.bin .add .W64 (.reg .r12) (.reg .r12))

def liftOk (j : Nat) (z : Bool) : Bool :=
  goesX code pl vT [] (.mm0 :: v2) [300, 182, 356, 362, 367] 255 j [.rax, .rdi, .r9, .r13] ([(.rdi, nextS), (.r9, .load 2 8 8)] ++ if z then [] else [(.r13, .bin .add .W64 (.lit 224) (.load 2 0 8))]) keepT
    (valTab 3 8) (vecTabT 4 0 (fun l c ↦ if c = 0 then nmT (3 * (8 + l)) else []) ++ zeroT loc2)
    [(.cmp .eq .W64 (.reg .r12) (.reg .r14), true), (colB 1, true), (.cmp .eq .W64 (.reg .r12) (.reg .r15), true), (zeroB (.load 2 8 8), !z)]

end

public section

theorem ent_ok : (entOk 27 false && entOk 81 true) = true := by decide +kernel
theorem mix1_ok : (mixOk .r10 [] v1 loc1 27 81 27 false && mixOk .r10 [] v1 loc1 27 81 81 true) = true := by decide +kernel
theorem mix2_ok : (mixOk .r13 vT v2 loc2 300 182 300 false && mixOk .r13 vT v2 loc2 300 182 182 true) = true := by decide +kernel
theorem red1_ok : red1Ok = true := by decide +kernel
theorem red2_ok : (red2Ok 255 true && red2Ok 341 false) = true := by decide +kernel
theorem ctl_ok : (ctlOk 255 false && ctlOk 341 true) = true := by decide +kernel
theorem lift_ok : (liftOk 300 false && liftOk 182 true) = true := by decide +kernel

end

end ProverAsm.Bus.X64.Table.Ent
