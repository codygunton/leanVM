module

public import ProverAsm.Bus.X64.LeafFill.Kit
public import ProverAsm.Bus.X64.LeafFill.Red

/-!
# `LeafBlock::fill`: what its walks' edges give

The ghosts at each edge (`s…`), and the checks of the values that a walk's leaf holds against their templates in `Red`: the lanes'
products (`prodOk`), a term added to the lanes' sums (`accOk`), the slots' words (`outOk`, `rowOk`).
-/

namespace ProverAsm.Bus.X64.LeafFill

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Field.Lanes
open ProverX64V3Clmul.Bus.LeafBlockFill (code)

set_option Elab.async false

@[expose] public section

def jt : List (Nat × Nat) := [(19, 32), (31, 26), (39, 90), (46, 71), (70, 84), (73, 48), (83, 48), (89, 139), (96, 121), (120, 134), (123, 98), (133, 98), (137, 220), (146, 171), (170, 184), (173, 148), (183, 148), (188, 191), (190, 224), (198, 276), (209, 278), (217, 282), (219, 284), (232, 257), (256, 270), (259, 234), (269, 234), (275, 199), (281, 290), (289, 882), (293, 334), (295, 298), (297, 323), (320, 304), (322, 334), (344, 603), (381, 417), (416, 603), (419, 508), (425, 570), (433, 470), (469, 515), (477, 496), (480, 454), (482, 871), (486, 902), (489, 874), (493, 435), (494, 902), (498, 868), (502, 902), (506, 454), (550, 383), (569, 383), (582, 886), (601, 579), (602, 515), (605, 609), (615, 661), (623, 648), (647, 665), (650, 625), (660, 625), (680, 693), (695, 775), (697, 826), (699, 789), (706, 720), (719, 771), (726, 759), (729, 708), (731, 844), (735, 854), (738, 858), (742, 864), (757, 708), (761, 838), (765, 850), (769, 708), (774, 793), (782, 826), (787, 700), (822, 682), (825, 682), (870, 877), (873, 877), (881, 908), (888, 894), (892, 877), (893, 899), (898, 877)]

end

@[expose] public section

/-! ## Values -/

/-- Lane `j` of a vector register. -/
def laneOf (S : SState) (r : RegMm) (j : Nat) : Sym := vlaneAt ((S.vreg r).getD []) j

/-- The word that a leaf wrote at byte `o` of region `r`, all 8 bytes of it. -/
def wordIn (S : SState) (r o : Nat) : Option Sym :=
  match findWrite r o S.mem with
  | some (v, 0) => if (List.range 8).all (fun t ↦ findWrite r (o + t) S.mem == some (v, t)) then some v else none
  | _ => none

/-- The rows that the code computes, `24 v`, `3 v`. -/
def realS : Sym := .ite (.not (.cmp .ult .W64 (.load 1 48 8) (.var 4))) (.bin .sub .W64 (.load 1 48 8) (.var 4)) (.lit 0)
def nS : Sym := .ite (.cmp .ult .W64 (.var 2) realS) (.var 2) realS
def x24 (v : Sym) : Sym := add (mulL v 8) (mulL (mulL v 8) 2)

/-- The accumulator's values in a turn of `g_pow`: the product at an odd exponent. -/
def accP : Sym := prodS (.var 50) (.var 51)

/-- The flag, `3 T` terms of 16 bytes, the rows done by the lanes, `g` times a power. -/
def flagS : Sym := .bin .and .W32 (.un .trunc .W32 (.load 1 80 8)) (.lit 1)
def tmEnd : Sym := add (.var 35) (shlL (tri (.var 36)) 4)
def doneS : Sym := .bin .and .W32 (.var 30) (.lit 4092)
def gS (v : Sym) : Sym := xo (.bin .and .W32 (.bin .sar .W64 v (.lit 63)) (.lit 27)) (add v v)

/-- The ghost of the low word of limb `c`'s sum in lane `l`; the next one is the high word's. -/
def acL (c l : Nat) : Nat := 90 + 8 * c + 4 * (l % 2) + 2 * (l / 2)

/-- Where a sum's register and lane hold that ghost. -/
def acReg (c l : Nat) : RegMm := ([[RegMm.mm11, .mm10], [.mm9, .mm8], [.mm7, .mm6]].getD c []).getD (l % 2) .mm0

/-! ## The ghosts at the edges -/

def sEnt0 : List (Nat × Sym) := [(30, nS)]
def sEnt1 : List (Nat × Sym) := [(30, nS), (31, x24 nS), (32, x24 (.var 2)), (33, add (.var 3) (x24 nS))]
def sOnes : List (Nat × Sym) := [(31, add (.lit 24) (.var 31)), (33, add (.var 33) (.lit 24))]

/-- `g_pow` from `1` at the exponent `e`. -/
def sPow (e : Sym) : List (Nat × Sym) := [(50, .lit 1), (51, .lit 2), (52, e), (53, .lit 0)]
/-- A turn of `g_pow`, the accumulator `v` after it. -/
def sTurn (v : Sym) : List (Nat × Sym) := [(50, v), (51, sqS (.var 51)), (52, expLo), (53, expHi)]
def zPlus (c : Nat) : Sym := if c = 1 then add (.var 4) (.lit 1) else add (.lit c) (.var 4)

def sCd0 : List (Nat × Sym) := [(35, .load 1 8 8), (36, .load 1 16 8), (38, .lit 32), (39, .lit 0)]
def sCall : List (Nat × Sym) :=
  [(35, .load 1 8 8), (36, .load 1 16 8), (37, tri (shlL (.load 1 16 8) 5))]
def sAm2 : List (Nat × Sym) :=
  [(39, .var 36), (40, .lit 0), (41, .bin .and .W64 (.lit 144115188075855870) (.var 36)), (42, .lit 80), (43, .var 35), (44, .var 38)]
def sAm1 : List (Nat × Sym) := [(39, .var 36), (40, .lit 0), (43, .var 35), (44, .var 38)]
def sCo22 : List (Nat × Sym) :=
  [(40, add (.lit 2) (.var 40)), (42, add (.lit 96) (.var 42)), (43, add (.var 43) (.lit 96)), (44, add (.var 44) (.lit 192))]
def sCo21 : List (Nat × Sym) := [(40, add (.lit 2) (.var 40)), (43, add (.var 43) (.lit 96)), (44, add (.var 44) (.lit 192))]

def sK : List (Nat × Sym) := [(71, .load 1 56 8), (72, .load 1 64 8), (73, .load 1 72 8), (49, .load 1 80 8)]
def sCdL : List (Nat × Sym) :=
  sK ++ [(45, add (.var 3) (shlL (tri (.bin .shr .W64 (.var 30) (.lit 2))) 5)), (46, .var 3), (47, .lit 0), (48, flagS),
    (70, prodS (.lit 1) (.lit 16)), (74, .var 54), (75, .var 55), (76, .var 56), (77, .var 57)]

/-- The sums at `0`. -/
def sZ : List (Nat × Sym) := (List.range 24).map fun j ↦ (90 + j, .lit 0)
def rowS : Sym := add (.var 4) (mulL (.var 47) 4)
def sLqT : List (Nat × Sym) :=
  [(80, rowS), (81, add rowS (.lit 4)), (82, .lit 16), (83, .var 36), (84, .var 35), (85, .var 38)] ++ sZ

/-- The term's coefficient; its column and the column's words, whose addresses are ghosts 200 to 203 of the cut before. -/
def sCo : List (Nat × Sym) := (List.range 12).map fun j ↦ (120 + j, .load 10 (8 * j) 8)
def sLtC : List (Nat × Sym) := [(86, .load 9 8 8), (88, .var 200), (140, .var 202)] ++ sCo
def sLtP : List (Nat × Sym) := [(86, .load 9 8 8), (88, .var 200), (89, .var 201), (140, .var 202), (141, .var 203)] ++ sCo
def sLtK : List (Nat × Sym) := [(132, .var 74), (133, .var 75), (134, .var 76), (135, .var 77)] ++ sCo
def sLcK : List (Nat × Sym) := (List.range 4).map fun l ↦ (132 + l, .load 10 (8 * l) 8)
def sLpK (S : SState) : List (Nat × Sym) := (List.range 4).map fun l ↦ (132 + l, laneOf S .mm15 l)

/-- The sums after a term. -/
def sAcc (S : SState) : List (Nat × Sym) :=
  (List.range 12).flatMap fun j ↦
    let c := j / 4; let l := j % 4
    [(acL c l, laneOf S (acReg c l) (2 * (l / 2))), (acL c l + 1, laneOf S (acReg c l) (2 * (l / 2) + 1))]
def nextT : Sym := add (.lit 32) (.var 82)
def sLkT (S : SState) : List (Nat × Sym) :=
  [(82, add (.lit 48) (.var 82)), (83, .bin .sub .W64 (.var 83) (.lit 1)), (84, add (.var 35) nextT),
    (85, add (.var 38) (mulL nextT 2))] ++ sAcc S
def sLeQ (S : SState) : List (Nat × Sym) :=
  [(46, .ptr 8 96), (47, add (.var 47) (.lit 1)), (74, laneOf S .mm4 0), (75, laneOf S .mm4 1),
    (76, laneOf S .mm4 2), (77, laneOf S .mm4 3)]

def sFdP : List (Nat × Sym) := sPow (add (.var 4) doneS) ++ [(58, tri (.var 30)), (59, doneS)]
def sFdX : List (Nat × Sym) :=
  [(152, .lit 1), (155, .var 3), (153, tmEnd), (150, add (.var 3) (mulL (tri (.var 30)) 8)), (59, doneS)]
def sG5X (v : Sym) : List (Nat × Sym) := [(152, v), (155, .var 3), (153, tmEnd), (150, add (.var 3) (mulL (.var 58) 8))]

def sEx : List (Nat × Sym) := [(151, .lit 0), (154, .bin .and .W32 (.var 60) (.lit 1)), (156, .var 59)]

def sU0 : List (Nat × Sym) := (List.range 6).map fun j ↦ (160 + j, .lit 0)
def skip : List (Nat × Sym) := [(151, add (.var 156) (.var 151)), (155, add (.var 155) (mulL (tri (.var 156)) 8))]
def sShT1 : List (Nat × Sym) := skip ++ [(157, add (add (.var 156) (.var 151)) (.var 4)), (158, .var 35)] ++ sU0
def sShT0 : List (Nat × Sym) := [(157, add (.var 151) (.var 4)), (158, .var 35)] ++ sU0
def sTm : List (Nat × Sym) := [(170, .load 9 24 8), (171, .load 9 32 8), (172, .load 9 40 8)]
def sUtC : List (Nat × Sym) := [(159, .ptr 9 0), (86, .load 9 8 8), (88, .var 200), (140, .var 202)] ++ sTm
def sUtK : List (Nat × Sym) := [(159, .ptr 9 0), (173, .var 152)] ++ sTm
def sUtP : List (Nat × Sym) := [(86, .load 9 8 8), (88, .var 200), (89, .var 201), (140, .var 202), (141, .var 203)] ++ sTm
def sUpK : List (Nat × Sym) := [(159, .ptr 9 0), (173, prodS (.load 12 0 8) (.load 13 0 8))]
def sUcK : List (Nat × Sym) := [(173, .load 10 0 8)]
def sUacc : List (Nat × Sym) :=
  (List.range 3).flatMap fun c ↦ [(160 + 2 * c, xo (lo64 (.var (170 + c)) (.var 173)) (.var (160 + 2 * c))),
    (161 + 2 * c, xo (hi64 (.var (170 + c)) (.var 173)) (.var (161 + 2 * c)))]
def sUkT : List (Nat × Sym) := (158, add (.lit 48) (.var 159)) :: sUacc
def sUvS : List (Nat × Sym) := [(151, add (.var 151) (.lit 1)), (152, gS (.var 152)), (155, .ptr 8 24), (156, .lit 0)]

/-! ## The values' checks -/

/-- `n` coefficients copied from the terms' region to the buffer's, each limb on four lanes. -/
def copyOk (S : SState) (n : Nat) : Bool :=
  (List.range n).all fun u ↦ (List.range 3).all fun q ↦ (List.range 4).all fun l ↦
    wordIn S 9 (96 * u + 32 * q + 8 * l) == some (.load 8 (48 * u + 24 + 8 * q) 8)

/-- The lanes' products of `x` and `y` are in YMM `r`. -/
def prodOk (S : SState) (r : RegMm) (x y : Nat → Sym) : Bool :=
  (List.range 4).all fun j ↦ redOk (laneOf S r j) [] (lo64 (x j) (y j)) (hi64 (x j) (y j))
    (nib tabV4 ((List.range 4).map fun j ↦ hi64 (x j) (y j)) j)

/-- A term added to the sums: limb `c` of lane `l`. -/
def accOk (S : SState) : Bool :=
  (List.range 3).all fun c ↦ (List.range 4).all fun l ↦
    let a := .var (acL c l); let b := .var (acL c l + 1)
    let p := lo64 (.var (120 + 4 * c + l)) (.var (132 + l)); let q := hi64 (.var (120 + 4 * c + l)) (.var (132 + l))
    (laneOf S (acReg c l) (2 * (l / 2)) == xo a p || laneOf S (acReg c l) (2 * (l / 2)) == xo p a) &&
      (laneOf S (acReg c l) (2 * (l / 2) + 1) == xo b q || laneOf S (acReg c l) (2 * (l / 2) + 1) == xo q b)

/-- The four slots' words: the constant and the reduced sums, and with `onto` the slot's word before. -/
def outOk (S : SState) (onto : Bool) : Bool :=
  (List.range 4).all fun l ↦ (List.range 3).all fun c ↦ match wordIn S 8 (24 * l + 8 * c) with
    | some w => redOk w (.var (71 + c) :: if onto then [.load 8 (24 * l + 8 * c) 8] else []) (.var (acL c l)) (.var (acL c l + 1))
        (nib tabV4 ((List.range 4).map fun l ↦ .var (acL c l + 1)) l)
    | none => false

/-- The high words of a row's sums as the reduction reads them, and the table's lanes that they look up. -/
def uHi (c : Nat) : Sym := if c < 2 then joinS (.var (161 + 2 * c)) else .var 165
def uNib (c : Nat) : Sym := if c < 2 then nib tabV [uHi 0, uHi 1] c else shufLaneSym tabV [.un .trunc .W32 (shr60 (.var 165))] 0

/-- A row's slot, as `outOk`. -/
def rowOk (S : SState) (onto : Bool) : Bool :=
  (List.range 3).all fun c ↦ match wordIn S 8 (8 * c) with
    | some w => redOk w (.var (71 + c) :: if onto then [.load 8 (8 * c) 8] else []) (.var (160 + 2 * c)) (uHi c) (uNib c)
    | none => false

end

end ProverAsm.Bus.X64.LeafFill
