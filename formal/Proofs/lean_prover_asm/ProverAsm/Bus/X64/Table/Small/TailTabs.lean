module

public import ProverAsm.Bus.X64.Table.Small.GrpTabs
public import ProverAsm.Bus.X64.Table.Small.Look

/-!
# `table_sumcheck::message_small`: the message from the two sums, as tables

The stretch from `.LBB357_40`: the two sums of products are reduced, the first with the constant column added, each is multiplied by `eqr`'s eight elements,
the eight lanes are added and reduced, and the summand's constant is added to the first. The two scalars go to the result.
-/

namespace ProverAsm.Bus.X64.Table.Small

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.FieldE
open ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.KeccakGkr.RowsSums (Term den addT coefT)
open ProverAsm.Bus.X64.Table.Fold (fL sumTab prodN redW tailD allMm facT)
open ProverX64V3Clmul.Bus.TableSumcheckMessageSmall (code)

@[expose] public section

def smallTbl : Label := ".LCPI357_0"

/-- Where `eqr`'s words are: at each offset, which word each of the four is, or zero. -/
def eqFr : List (Nat × List (Option Nat)) :=
  [(960, [some 2, some 3, some 4, some 5]), (896, [some 8, some 9, some 10, some 11]), (800, [some 0, some 3, none, none]),
    (768, [some 6, some 7, some 6, some 9]), (1024, [some 1, some 4, none, none]), (864, [some 14, some 15, some 16, some 17]),
    (1312, [some 7, some 8, some 7, some 10]), (1056, [some 12, some 15, none, none]), (832, [some 18, some 19, some 18, some 21]),
    (1088, [some 20, some 21, some 22, some 23]), (1344, [some 13, some 16, none, none]), (1280, [some 19, some 20, some 19, some 22])]

/-- The words at a place of `eqFr`, named from the element `q` on. -/
def eqT (q : Nat) : Option Nat → List Term
  | some i => nmT (3 * q + i)
  | none => []

/-- `eqr`'s words, named from the element `q` on. -/
def eqTab (q : Nat) : Tab := eqFr.flatMap fun e ↦ e.2.zipIdx.map fun w ↦ (fL e.1 w.2, eqT q w.1)

/-- The stretch: the frame, the table, the constant column, the summand, and the result. -/
def tp : Ph where
  sizes := [1448, 32, 192, 96, 48]
  ro := [1, 3]
  labels := [(smallTbl, 1)]
  words := ⟨0, 768, 8, .ptr 3 0⟩ :: tblWords
  regs := [(.rsp, .ptr 0 8), (.rcx, .ptr 2 0), (.rbx, .ptr 4 0)]
  bounds := [alignFact 1 32, alignFact 2 32]
  keep := [.rbp, .r11, .r12, .r13, .r14, .r15]
  lim := [(0, 8, 40), (0, 88, 248), (0, 440, 760), (0, 776, 1384), (4, 0, 48)]

/-- Its last part, which uses RCX for other things. -/
def fp : Ph := { tp with regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 4 0)] }

/-- The elements by name: the constant column from `0`, the first sum's words from `8`, the second one's from `24`, `eqr` from `40`, the two factors from `48`
and `56`, and the summand's constant `64`. -/
def tailT0 : Tab := vecTab 2 0 (·) ++ sumTab locA (prodN 8) ++ sumTab locB (prodN 24) ++ eqTab 40 ++ (List.range 3).map fun c ↦ (.mem 3 (72 + 8 * c), nmT (3 * 64 + c))

/-- The places that a cut may need. -/
def tailC : List Loc := (allMm.flatMap fun r ↦ (List.range 4).map (.vr r ·)) ++
  (0 :: (List.range 5).map (80 + 32 * ·) ++ (List.range 10).map (432 + 32 * ·) ++ (List.range 19).map (768 + 32 * ·)).flatMap (fun o ↦ (List.range 4).map (fL o ·)) ++
  (vecTab 2 0 (·)).map (·.1) ++ (List.range 3).map fun c ↦ .mem 3 (72 + 8 * c)

/-- The sum over the lanes of the products of the factor from `q` on with `eqr`. -/
def laneSum (q c : Nat) (h : Bool) : List Term := (List.range 8).foldr (fun l t ↦ addT (coefT h [q + l] [40 + l] c) t) []

/-- The two scalars. -/
def outTab : Tab := (List.range 3).flatMap fun c ↦ [(.mem 4 (8 * c), nmT (3 * 64 + c) ++ redW (laneSum 48 c)), (.mem 4 (24 + 8 * c), redW (laneSum 56 c))]

/-- The executor's state at a cut where the vector registers `ks` hold known words. -/
def sK (p : Ph) (vl : List RegMm) (ks : List (RegMm × List Sym)) : SState := { p.S vl with vregs := ks ++ (p.S vl).vregs }

/-- `tabAuto` with `nfG`. -/
def tabG (tab : Tab) (S : SState) (cand : List Loc) : Tab :=
  cand.filterMap fun l ↦ ((symAt S l).bind (nfG fun g ↦ List.lookup g tab)).map fun t ↦ (l, t)

/-- `Ph.segA` with known vector registers: `ks` at its start, `ks'` at its end. -/
def segK (p : Ph) (i j : Nat) (vl vl' : List RegMm) (ks ks' : List (RegMm × List Sym)) (cand : List Loc) (tab : Tab) : Option Tab :=
  match run code (jumpTable code) [j] i (sK p vl ks) with
  | some [⟨[], S, .at j'⟩] => if (decide (j' = j) && p.keeps S && p.ok S vl' && ks'.all fun q ↦ decide (S.vreg q.1 = some q.2)) = true then some (tabG tab S cand) else none
  | _ => none

/-- The reduction's table in a vector register. -/
def tblReg (r : RegMm) : RegMm × List Sym := (r, [.lit ProverAsm.Field.Lanes.tab0, .lit ProverAsm.Field.Lanes.tab1, .lit ProverAsm.Field.Lanes.tab0, .lit ProverAsm.Field.Lanes.tab1])

/-- **The stretch's five segments**, each but the last ending with half a factor. -/
def tailC1 : Option Tab := (segK tp 578 646 grpV allMm [] [tblReg .mm0] tailC tailT0).bind (nameT tailD (facT 48 0 [.mm1, .mm5, .mm8] ++ (List.range 4).map fun j ↦ (fL 144 j, nmT (3 * (48 + j) + 1))))
def tailC2 (t : Tab) : Option Tab := (segK tp 646 707 allMm allMm [tblReg .mm0] [] tailC t).bind (nameT tailD (facT 48 1 [.mm0, .mm1, .mm9]))
def tailC3 (t : Tab) : Option Tab := (segK tp 707 792 allMm allMm [] [tblReg .mm14] tailC t).bind (nameT tailD (facT 56 0 [.mm0, .mm1, .mm9]))
def tailC4 (t : Tab) : Option Tab := (segK tp 792 876 allMm allMm [tblReg .mm14] [] tailC t).bind (nameT tailD (facT 56 1 [.mm7, .mm3, .mm14]))
def tailC5 (t : Tab) : Option Tab := segK fp 876 1017 allMm [] [] [] (outTab.map (·.1)) t
def tailChain : Option Tab := (((tailC1.bind tailC2).bind tailC3).bind tailC4).bind tailC5

end


end ProverAsm.Bus.X64.Table.Small
