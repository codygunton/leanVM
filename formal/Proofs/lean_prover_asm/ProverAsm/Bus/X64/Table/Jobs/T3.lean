module

public import ProverAsm.Bus.X64.Table.Jobs.ExpKit
public import ProverAsm.Bus.X64.Table.Jobs.EntStep
public meta import ProverAsm.Bus.X64.Table.Jobs.ExpKit
public meta import ProverAsm.Bus.X64.Table.Jobs.EntStep
public meta import Bridge.ProverX64V3Clmul.Code.Bus.Closure6Closure0Closure1

/-!
# The job of `table_sumcheck::expand`: the block's message, as tables

For each group the code adds three mixed products to three sums: the lower half's, the upper half's, and that of the differences. The block's tail reduces the sums, adds the constant columns to
the first two, and multiplies the three by `eqr`'s elements into the worker's accumulators. `grpX_ok` and `tailX_ok` are the checks.
-/

namespace ProverAsm.Bus.X64.Table.Exp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.FieldE ProverAsm.Runtime
open ProverAsm.Statement.Commit (off)
open ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.KeccakGkr.RowsSums (Term den addT coefT prodT)
open ProverAsm.Bus.X64.Table.Fold
open ProverAsm.Bus.X64.Table.Ent (valTab)
open ProverX64V3Clmul.Bus

public meta section

def tblX : Label := ".LCPI355_0"

/-- Four lanes in the frame at RSP's offset `o`. -/
def xL (o j : Nat) : Loc := .mem 0 (32 + o + 8 * j)

def locP : Nat → Nat → Bool → Loc := locOf ([576, 224, 800, 192, 480, 768, 320, 352, 256, 96, 64, 288].map xL)
def locR : Nat → Nat → Bool → Loc := locOf ([1312, 608, 1248, 1280, 1184, 1216, 512, 544, 640, 448, 384, 416].map xL)
def locS : Nat → Nat → Bool → Loc := locOf [vL .mm15, vL .mm14, vL .mm13, vL .mm11, xL 832, vL .mm8, vL .mm7, vL .mm5, vL .mm4, vL .mm2, vL .mm1, xL 864]
def vS : List RegMm := [.mm1, .mm2, .mm4, .mm5, .mm7, .mm8, .mm11, .mm13, .mm14, .mm15]

/-- The frame's bytes that the groups' loop writes, and the whole message. -/
def sumL : List (Nat × Nat) := [(96, 160), (224, 704), (800, 928), (1056, 1184), (1216, 1888)]
def msgL : List (Nat × Nat) := [(96, 160), (224, 704), (800, 928), (992, 1888)]

/-! ## The start -/

/-- The form's groups. -/
def pz : Ph where
  sizes := [1920, 16]
  ro := [1]
  regs := [(.rsp, .ptr 0 32)]
  bounds := [alignFact 0 32]
  aliases := [(.load 0 200 8, 1, -32)]
  lim := sumL.map fun q ↦ (0, q)

def zeroX (j : Nat) (z : Bool) : Bool := goesX Closure6Closure0Closure1.code pz [] [] vS [414, 641] 363 j [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11]
  ((.r8, .load 0 88 8) :: if z then [] else [(.rdx, .load 1 0 8), (.rcx, .bin .shl .W64 (.load 1 8 8) (.lit 5)), (.rdi, .lit 2), (.r10, .lit 0), (.r9, .lit 0), (.rsi, .load 0 1184 8), (.r11, .load 0 1024 8)]) [] []
  (sumTab locP (fun _ _ _ ↦ []) ++ sumTab locR (fun _ _ _ ↦ []) ++ sumTab locS (fun _ _ _ ↦ [])) [(zeroB (.load 1 8 8), !z)]

/-! ## One group -/

def colS : Sym := .bin .shl .W64 (.load 5 0 8) (.lit 6)

/-- The group's two columns of both halves' vectors, its left column's values in both, and its number. -/
def pg : Ph where
  sizes := [1920, 192, 192, 64, 64, 8]
  ro := [5]
  regs := [(.rsp, .ptr 0 32)]
  bounds := [alignFact 0 32, alignFact 1 32, alignFact 2 32, alignFact 3 32, alignFact 4 32]
  aliases := [(.bin .add .W64 (.reg .r13) (.reg .r9), 1, 160), (.bin .add .W64 (.reg .r12) (.reg .r9), 2, 160), (.bin .add .W64 (.reg .rbx) colS, 3, 0), (.bin .add .W64 (.reg .r15) colS, 4, 0),
    (.bin .add .W64 (.reg .rdx) (.reg .r10), 5, 0)]
  lim := sumL.map fun q ↦ (0, q)

def grpX0 : Tab := vecTab 1 0 (·) ++ vecTab 2 0 (8 + ·) ++ valTab 3 16 ++ valTab 4 24 ++ sumTab locP (prodN 32) ++ sumTab locR (prodN 48) ++ sumTab locS (prodN 64)
def grpX1 : Tab := sumTab locP (fun l c h ↦ addT (prodN 32 l c h) (prodT h [3 * l + c] [3 * (16 + l)])) ++ sumTab locR (fun l c h ↦ addT (prodN 48 l c h) (prodT h [3 * (8 + l) + c] [3 * (24 + l)])) ++
  sumTab locS fun l c h ↦ addT (prodN 64 l c h) (prodT h [3 * l + c, 3 * (8 + l) + c] [3 * (16 + l), 3 * (24 + l)])

def incG : Sym := .bin .add .W64 (.lit 32) (.reg .r10)
def grpX (j : Nat) (b : Bool) : Bool := goesX Closure6Closure0Closure1.code pg [] vS vS [414, 641, 1397, 1403, 1408] 414 j [.rax, .rdi, .r9, .r10]
  [(.rdi, .bin .add .W64 (.lit 2) (.reg .rdi)), (.r9, .bin .add .W64 (.lit 384) (.reg .r9)), (.r10, incG)] [] grpX0 grpX1
  [(.not (.cmp .ult .W64 (.reg .rdi) (.reg .r8)), true), (.not (.cmp .ult .W64 (.load 5 0 8) (.reg .rsi)), true), (.not (.cmp .ult .W64 (.load 5 0 8) (.reg .r11)), true), (.not (.cmp .eq .W64 (.reg .rcx) incG), b)]

/-! ## The tail -/

/-- The reduction's table, the constant columns of both halves, the worker's accumulators and `eqr`'s eight elements. -/
def pt (regs : List (Reg64 × Sym)) (al : List (Sym × Nat × Int)) (L : List (Nat × Nat)) : Ph where
  sizes := [1920, 32, 192, 192, 1184, 192]
  ro := [1, 5]
  labels := [(tblX, 1)]
  words := tblWords
  regs := (.rsp, .ptr 0 32) :: regs
  bounds := [alignFact 0 32, alignFact 1 32, alignFact 2 32, alignFact 3 32, alignFact 4 32]
  aliases := al
  lim := L.map (fun q ↦ (0, q)) ++ [(4, 32, 1184)]

def tripS : Sym := .bin .add .W64 (.reg .rdi) (.bin .mul .W64 (.reg .rdi) (.lit 2))
def pt0 : Ph := pt [] [(.load 0 992 8, 2, 0), (.bin .add .W64 (.load 0 752 8) (.bin .mul .W64 tripS (.lit 8)), 5, 0)] sumL
def pt1 : Ph := pt [(.rsi, .ptr 2 0)] [(.load 0 72 8, 4, 0), (.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.reg .rax) (.lit 8)), 5, 0)] msgL
def pt2 : Ph := pt [(.rcx, .ptr 4 0)] [(.load 0 784 8, 3, 0)] msgL
def pt3 : Ph := pt [(.rcx, .ptr 4 0), (.rax, .ptr 3 0)] [] msgL

/-- The elements by name: the constant columns from `0` and `8`, the three sums from `16`, `32` and `48`, `eqr` from `64`, the factors from `72`, `80` and `88`, the accumulators from `96`, `112`
and `128`. -/
def tailX0 : Tab := vecTab 2 0 (·) ++ vecTab 3 0 (8 + ·) ++ sumTab locP (prodN 16) ++ sumTab locR (prodN 32) ++ sumTab locS (prodN 48) ++ ((List.range 24).map fun i ↦ (.mem 5 (8 * i), nmT (3 * 64 + i))) ++
  prodTab 4 32 (prodN 96) ++ prodTab 4 416 (prodN 112) ++ prodTab 4 800 (prodN 128)

def tailXD (i : Nat) : List Term :=
  let l := i / 3 % 8
  let c := i % 3
  if i / 24 = 9 then nmT (3 * l + c) ++ redW (prodN 16 l c) else if i / 24 = 10 then nmT (3 * (8 + l) + c) ++ redW (prodN 32 l c) else if i / 24 = 11 then redW (prodN 48 l c) else nmT i

def tailXC : List Loc := (allMm.flatMap fun r ↦ (List.range 4).map (.vr r ·)) ++ (msgL.flatMap fun q ↦ (List.range ((q.2 - q.1) / 8)).map fun i ↦ .mem 0 (q.1 + 8 * i)) ++
  (vecTab 2 0 (·) ++ vecTab 3 0 (·)).map (·.1) ++ ((List.range 24).map fun i ↦ .mem 5 (8 * i)) ++ (List.range 144).map fun i ↦ .mem 4 (32 + 8 * i)

def accT (q f l c : Nat) (h : Bool) : List Term := addT (prodN q l c h) (coefT h [f + l] [64 + l] c)
def tailX1 : Tab := prodTab 4 32 (accT 96 72) ++ prodTab 4 416 (accT 112 80) ++ prodTab 4 800 (accT 128 88)

/-- The reduction's table, which the code keeps in a register. -/
def vT14 : List (RegMm × List Nat) := [(.mm14, Ent.tab4)]
def kT14 : List (Loc × Sym) := (List.range 4).map fun j ↦ (.vr .mm14 j, .lit (Ent.tab4.getD j 0))

/-- **A stretch without a branch**, with the table that it finds at its end. -/
def goesA (p : Ph) (vc : List (RegMm × List Nat)) (vl vl' : List RegMm) (i j : Nat) (ch : List Reg64) (regs : List (Reg64 × Sym)) (mem : List (Loc × Sym)) (cand : List Loc) (tab : Tab) : Option Tab :=
  match run Closure6Closure0Closure1.code (jumpTable Closure6Closure0Closure1.code) [j] i (Ph.SC p vc vl) with
  | some [⟨[], S, .at j'⟩] => if (decide (j' = j) && writesWithin S p.lim && sameRegs (p.S vl) S ch && regs.all (fun q ↦ decide (S.reg q.1 = some q.2)) &&
      mem.all (fun q ↦ decide (symAt S q.1 = some q.2)) && vl'.all (fun r ↦ match S.vreg r with | some ls => decide (ls.length ≤ 4) | none => false)) = true then some (tabAuto tab S cand) else none
  | _ => none

def tx0 : Option Tab := (goesA pt0 [] vS allMm 649 715 [.rax, .rdx, .rsi] [(.rsi, .load 0 992 8), (.rdx, .load 0 752 8), (.rax, tripS)] [] tailXC tailX0).bind (nameT tailXD (facT 72 0 [.mm14, .mm15, .mm5]))
def tx1 (t : Tab) : Option Tab := (goesA pt1 [] allMm allMm 715 856 [.rcx] [(.rcx, .load 0 72 8)] [] tailXC t).bind (nameT tailXD (facT 72 1 [.mm3, .mm4, .mm5]))
def tx2 (t : Tab) : Option Tab := (goesA pt2 [] allMm allMm 856 950 [.rax] [(.rax, .load 0 784 8)] [] tailXC t).bind (nameT tailXD (facT 80 0 [.mm4, .mm5, .mm6]))
def tx3 (t : Tab) : Option Tab := (goesA pt3 [] allMm allMm 950 1039 [] [] kT14 tailXC t).bind (nameT tailXD (facT 80 1 [.mm4, .mm1, .mm2]))
def tx4 (t : Tab) : Option Tab := (goesA pt3 vT14 allMm allMm 1039 1117 [] [] kT14 tailXC t).bind (nameT tailXD (facT 88 0 [.mm3, .mm4, .mm5]))
def tx5 (t : Tab) : Option Tab := (goesA pt3 vT14 allMm allMm 1117 1194 [] [] [] tailXC t).bind (nameT tailXD (facT 88 1 [.mm3, .mm4, .mm5]))
def tx6 (t : Tab) : Option Tab := goesA pt3 [] allMm [] 1194 1234 [] [] [] tailXC t
def tailX : Option Tab := (((((tx0.bind tx1).bind tx2).bind tx3).bind tx4).bind tx5).bind tx6

end


#eval tx0.isSome
#eval (tx0.bind tx1).isSome
#eval ((tx0.bind tx1).bind tx2).isSome
#eval (((tx0.bind tx1).bind tx2).bind tx3).isSome
#eval ((((tx0.bind tx1).bind tx2).bind tx3).bind tx4).isSome
#eval (((((tx0.bind tx1).bind tx2).bind tx3).bind tx4).bind tx5).isSome
#eval tailX.isSome
#eval tailX.any (sameT · tailX1)
end ProverAsm.Bus.X64.Table.Exp
