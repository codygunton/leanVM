module

public import ProverX64V3Clmul.Whir.FillStrips.Cuts
public import ProverX64V3Clmul.Whir.FnWalk.Num
public import ProverX64V3Clmul.Whir.FnWalk.Call
public import ProverX64V3Clmul.Whir.FnWalk.Div
public import ProverAsm.Contract.Sort.Pcs

/-!
# The sparse transform's first pass: the edges between the cuts

For each cut, the conditions that are a panic's (`dX`) and the table of its edges (`eX`).
-/

namespace ProverX64V3Clmul.Whir.FillStrips

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Whir.FnWalk
open ProverX64V3Clmul.Whir.ChunkWalk (leafAt)
open ProverAsm.Field.Lanes (tabV4)

@[expose] public section

abbrev code : List Directive := ProverX64V3Clmul.Whir.TransposeForwardNttSparseExtClosure1.code

abbrev v (i : Nat) : Sym := .var i
abbrev eqS (a b : Sym) : SBool := .cmp .eq .W64 a b
abbrev ltS (a b : Sym) : SBool := .cmp .ult .W64 a b
abbrev addS (a b : Sym) : Sym := .bin .add .W64 a b
abbrev subS (a b : Sym) : Sym := .bin .sub .W64 a b
abbrev mulS (a b : Sym) : Sym := .bin .mul .W64 a b
abbrev shlS (a : Sym) (n : Nat) : Sym := .bin .shl .W64 a (.lit n)
abbrev shrS (a : Sym) (n : Nat) : Sym := .bin .shr .W64 a (.lit n)
abbrev zeroS (a : Sym) : SBool := eqS (.bin .and .W64 a a) (.lit 0)
/-- `a > b`, as two flags give it. -/
abbrev gtS (a b : Sym) : SBool := .and (.not (ltS a b)) (.not (eqS a b))
abbrev leS (a b : Sym) : SBool := .or (ltS a b) (eqS a b)

/-- The registers at a call, and the call of `B`'s last directive. -/
def callE (p : Nat) (l : Label) (res : List (Reg64 × Nat)) (A B : Cut2) (args : List (Reg64 × Sym)) (cs : List (SBool × Bool) := []) : Ed :=
  ⟨cs, .call l B.i, fun S ↦ callOk (L p) res A B S && S.reg .rsp == some (.ptr 0 0) && args.all fun a ↦ S.reg a.1 == some a.2⟩
def failE (i : Nat) (cs : List (SBool × Bool)) : Ed := ⟨cs, .at i, fun _ ↦ true⟩

/-! ## To the windows -/

def eE (p : Nat) : List Ed := [.to (L p) (cE p) (cP0 p) [(63, rspS p)]]
def eP (p : Nat) : List Ed := [callE p "malloc" [(.rax, 50)] (cP p) (cA p) [(.rdi, .lit 24576)]]
def eA (p : Nat) : List Ed := [failE 2176 [(zeroS (v 50), true)], .to (L p) (cA p) (cA7 p) [(57, v 50), (60, .lit 1016)] [(zeroS (v 50), false)]]
def more7 : SBool := .not (eqS (addS (.lit (2 ^ 64 - 8)) (v 60)) (.lit 0))
def eA7 (p : Nat) : List Ed :=
  [.to (L p) (cA7 p) (cA7 p) [(57, .ptr 22 192), (60, addS (.lit (2 ^ 64 - 8)) (v 60))] [(more7, true)] [(22, 0, 192)],
    .to (L p) (cA7 p) (cA9 p) [(57, .ptr 22 192)] [(more7, false)] [(22, 0, 192)]]
def eA9 (p : Nat) : List Ed := [.to (L p) (cA9 p) (cH p) [(53, v 4)] [] [(22, 0, 192)]]
/-- The later of the claim's end and the window. -/
def maxS : Sym := .ite (gtS (v 3) (v 53)) (v 3) (v 53)
def eH (p : Nat) : List Ed := [.to (L p) (cH p) (cS p) [(56, maxS)]]
def eS (p : Nat) : List Ed :=
  [callE p "free" [] (cS p) (cX0 p) [(.rdi, v 50)] [(eqS (v 56) (v 53), true)], .to (L p) (cS p) (cS1 p) [(57, addS (v 39) (v 53))] [(eqS (v 56) (v 53), false)]]
def eX0 (p : Nat) : List Ed := [⟨[], .ret (v 16), fun S ↦ exitOk (L p).F (cX0 p).toCut S (v 16) []⟩]

/-! ## A window's nonzeros -/

def dS1 : List (SBool × Bool) := [(.not (ltS (v 53) (v 44)), true), (zeroS (v 45), true)]
def noOcc : SBool := .cmp .eq .W8 (.load 22 0 1) (.lit 0)
def eS1 (p : Nat) : List Ed :=
  [.to (L p) (cS1 p) (cS p) [(53, pl (v 53) 1)] [(noOcc, true)],
    .to (L p) (cS1 p) (cB0 p) [(57, v 40)] [(noOcc, false), (.not (eqS (v 45) (.lit 1)), false)],
    .to (L p) (cS1 p) (cB1 p) [(57, nzS (shrS (v 45) 1)), (61, v 45), (62, .lit 0)] [(noOcc, false), (.not (eqS (v 45) (.lit 1)), true)]]
abbrev ld0 : Sym := .load 22 0 8
def bit (c : SBool) : Sym := .ite c (.lit 1) (.lit 0)
def eB0 (p : Nat) : List Ed := [⟨[], .at 232, fun S ↦ match S.reg .r14 with
  | some r => edge (L p) [(64, r), (65, bit (ltS ld0 toS))] (cB0 p) (cC p) S && r == .bin .merge .W8 (.lit 0) (bit (ltS ld0 atS))
  | none => false⟩]
def halfS : Sym := shrS (v 61) 1
def leftS : Sym := subS (v 61) halfS
def moreB : SBool := gtS leftS (.lit 1)
def pickS (b : Sym) : Sym := .ite (.not (ltS ld0 b)) (v 62) midS
def eB1 (p : Nat) : List Ed :=
  [.to (L p) (cB1 p) (cB1 p) [(57, nzS (addS (shrS leftS 1) (pickS atS))), (61, leftS), (62, pickS atS)] [(moreB, true)],
    .to (L p) (cB1 p) (cB3 p) [(57, nzS (pickS atS)), (62, pickS atS)] [(moreB, false)]]
def eB3 (p : Nat) : List Ed := [.to (L p) (cB3 p) (cB2 p) [(64, addS (v 62) (bit (ltS ld0 atS))), (57, nzS (shrS (v 45) 1)), (61, v 45), (62, .lit 0)]]
def eB2 (p : Nat) : List Ed :=
  [.to (L p) (cB2 p) (cB2 p) [(57, nzS (addS (shrS leftS 1) (pickS toS))), (61, leftS), (62, pickS toS)] [(moreB, true)],
    .to (L p) (cB2 p) (cB4 p) [(57, nzS (pickS toS)), (62, pickS toS)] [(moreB, false)]]
def eB4 (p : Nat) : List Ed := [.to (L p) (cB4 p) (cC p) [(65, addS (v 62) (bit (ltS ld0 toS)))]]
def eC (p : Nat) : List Ed := [.to (L p) (cC p) (cF p) [(57, v 50)]]
def moreF : SBool := .not (eqS (.ptr 22 192) (pl (v 50) 24576))
def eF (p : Nat) : List Ed :=
  [.to (L p) (cF p) (cF p) [(57, .ptr 22 192)] [(moreF, true)] [(22, 0, 192)] (stores 22 0 24 fun _ ↦ .lit 0),
    .to (L p) (cF p) (cF0 p) [] [(moreF, false)] [(22, 0, 192)] (stores 22 0 24 fun _ ↦ .lit 0)]
def dF0 : List (SBool × Bool) := [(ltS (v 65) (v 64), true), (gtS (v 65) (v 45), true), (.not (eqS (v 65) (v 64)), false)]
def cntS : Sym := subS (v 65) (v 64)
def eF0 (p : Nat) : List Ed := [⟨[], .call "malloc" 302, fun S ↦ callOk (L p) [(.rax, 51)] (cF0 p) (cAl0 p) S && S.reg .rsp == some (.ptr 0 0) &&
  S.reg .rdi == some (mulS cntS (.lit 8))⟩]
def eAl (p : Nat) : List Ed :=
  [failE 2185 [(zeroS (v 51), true)], .to (L p) (cAl p) (cG p) [(57, v 56), (56, addS (v 56) (shlS (v 54) 5)), (60, .lit 0)] [(zeroS (v 51), false)]]
def elemS : Sym := .bin .sub .W64 (.load 22 0 8) atS
def dG : List (SBool × Bool) := [(.not (ltS elemS (.lit 1024)), true)]
def dataS (i : Sym) : Sym := addS (v 50) (mulS (addS i (mulS i (.lit 2))) (.lit 8))
def eG (p : Nat) : List Ed := [.to (L p) (cG p) (cGb p) [(62, elemS), (58, dataS elemS), (59, addS (v 51) (mulS (v 60) (.lit 8)))]]
def dGb : List (SBool × Bool) := [(.not (eqS (v 60) (v 54)), false)]
def lastG : SBool := eqS (addS (.lit 32) (v 57)) (v 56)
def storesG (S : SState) : Bool := stores 23 0 3 (fun j ↦ .bin .xor .W64 (.load 23 (8 * j) 8) (.load 22 (8 * j + 8) 8)) S && stores 24 0 1 (fun _ ↦ v 62) S
def eGb (p : Nat) : List Ed :=
  [.to (L p) (cGb p) (cG p) [(57, pl (v 57) 32), (60, lp (v 60) 1)] [(lastG, false)] [(23, 0, 24), (24, 0, 8)] storesG,
    .to (L p) (cGb p) (cGe 60 p) [(60, lp (v 60) 1)] [(lastG, true)] [(23, 0, 24), (24, 0, 8)] storesG]
def eGe (p : Nat) : List Ed := [callE p "malloc" [(.rax, 52)] (cGe 54 p) (cAb p) [(.rdi, mulS (v 54) (.lit 8))]]
def eAb (p : Nat) : List Ed := [failE 2180 [(zeroS (v 52), true)], .to (L p) (cAb p) (cT0 p) [] [(zeroS (v 52), false)]]

/-! ## The blocks' numbers of a sparse step -/

/-- The word `j` of `local` from `60` on, shifted. -/
def shS (s j : Nat) : Sym := shrS (.load 22 (8 * j) 8) (s + 1)
def sixteen : SBool := .not (ltS (v 54) (.lit 16))
def few : SBool := ltS (v 54) (.lit 4)
def apartS : SBool := leS (subS (v 51) (v 52)) (.lit (2 ^ 64 - 128))
def quad : SBool := eqS (.bin .and .W64 (v 54) (.lit 3)) (.lit 0)
/-- No more than three words are left after `q`, as the code tests it. -/
def doneS (q : Sym) : SBool := gtS (subS q (v 54)) (.lit (2 ^ 64 - 4))
def dT : List (SBool × Bool) := [(gtS (v 54) (v 54), true), (zeroS (v 54), true)]
def σ16 : List (Nat × Sym) := [(57, v 51), (58, v 52), (60, .lit 0), (61, .bin .and .W64 (v 54) (.lit (2 ^ 64 - 16))), (66, pl (v 52) 96)]
def σ4 (q : Sym) : List (Nat × Sym) := [(57, addS (v 51) (mulS q (.lit 8))), (58, addS (v 52) (mulS q (.lit 8))), (60, q), (61, .bin .and .W64 (v 54) (.lit (2 ^ 64 - 4)))]
def σ1 (q : Sym) : List (Nat × Sym) := [(57, addS (v 51) (mulS q (.lit 8))), (58, addS (v 52) (mulS q (.lit 8))), (61, .un .neg .W64 (.bin .and .W64 (v 54) (.lit 3))), (62, .lit 0), (63, q)]
def σ2 (q : Sym) : List (Nat × Sym) := [(57, addS (v 51) (mulS q (.lit 8))), (58, addS (v 52) (mulS q (.lit 8))), (60, q), (61, subS q (.lit 1))]

/-! The edges that leave the shift of the nonzeros' positions with `q` words done: to the loops of four or one. Where no word is left, `q` is not their number. -/
def quadDone (s p : Nat) (A : Cut2) (q : Sym) (cs : List (SBool × Bool)) (lim : List (Nat × Nat × Nat)) (x : SState → Bool) : List Ed :=
  [failE 1123 (cs ++ [(quad, true), (doneS q, true)]), .to (L p) A (cR2 s p) (σ2 q) (cs ++ [(quad, true), (doneS q, false)]) lim x,
    .to (L p) A (cR1 s p) (σ1 q) (cs ++ [(quad, false)]) lim x]
def eT (s p : Nat) : List Ed :=
  quadDone s p (cT s p) (.lit 0) [(few, true)] [] (fun _ ↦ true) ++ quadDone s p (cT s p) (.lit 0) [(few, false), (apartS, false)] [] (fun _ ↦ true) ++
    [.to (L p) (cT s p) (cR16 s p) σ16 [(few, false), (apartS, true), (sixteen, true)], .to (L p) (cT s p) (cR4 s p) (σ4 (.lit 0)) [(few, false), (apartS, true), (sixteen, false)]]
/-- One more turn of the loops of `n` words. -/
def moreR (n : Nat) : SBool := .not (eqS (v 61) (addS (.lit n) (v 60)))
def allR : SBool := .not (eqS (v 54) (v 61))
def low12 : SBool := .cmp .eq .W8 (.bin .and .W8 (v 54) (.lit 12)) (.lit 0)
def turnR (n : Nat) : List (Nat × Sym) := [(57, pl (v 57) (8 * n)), (58, pl (v 58) (8 * n)), (60, addS (.lit n) (v 60))]
def eR16 (s p : Nat) : List Ed :=
  let x := stores 23 0 16 (shS s); let l := [(23, 0, 128)]
  [.to (L p) (cR16 s p) (cR16 s p) [(57, pl (v 57) 128), (58, pl (v 58) 128), (60, addS (.lit 16) (v 60))] [(moreR 16, true)] l x,
    .to (L p) (cR16 s p) (cK 62 s p) [(60, subS (v 61) (.lit 1)), (62, v 61)] [(moreR 16, false), (allR, false)] l x,
    .to (L p) (cR16 s p) (cR4 s p) (σ4 (v 61)) [(moreR 16, false), (allR, true), (low12, false)] l x] ++
    quadDone s p (cR16 s p) (v 61) [(moreR 16, false), (allR, true), (low12, true)] l x
def eR4 (s p : Nat) : List Ed :=
  let x := stores 23 0 4 (shS s); let l := [(23, 0, 32)]
  [.to (L p) (cR4 s p) (cR4 s p) [(57, pl (v 57) 32), (58, pl (v 58) 32), (60, addS (.lit 4) (v 60))] [(moreR 4, true)] l x,
    .to (L p) (cR4 s p) (cK 62 s p) [(60, subS (v 61) (.lit 1)), (62, v 61)] [(moreR 4, false), (allR, false)] l x] ++ quadDone s p (cR4 s p) (v 61) [(moreR 4, false), (allR, true)] l x
def more1 : SBool := .not (eqS (v 61) (subS (v 62) (.lit 1)))
def few1 : SBool := leS (subS (v 63) (v 54)) (.lit (2 ^ 64 - 4))
def nowS : Sym := subS (v 63) (subS (v 62) (.lit 1))
def eR1 (s p : Nat) : List Ed :=
  let x := stores 23 0 1 (shS s); let l := [(23, 0, 8)]
  [.to (L p) (cR1 s p) (cR1 s p) [(57, .ptr 22 8), (58, .ptr 23 8), (62, subS (v 62) (.lit 1))] [(more1, true)] l x,
    .to (L p) (cR1 s p) (cK 62 s p) [(60, subS nowS (.lit 1)), (62, nowS)] [(more1, false), (few1, false)] l x,
    .to (L p) (cR1 s p) (cR2 s p) [(57, addS (v 51) (mulS nowS (.lit 8))), (58, addS (v 52) (mulS nowS (.lit 8))), (60, nowS), (61, subS nowS (.lit 1))] [(more1, false), (few1, true)] l x]
def more2 : SBool := .not (eqS (v 54) (addS (.lit 4) (v 60)))
def eR2 (s p : Nat) : List Ed :=
  let x := stores 23 0 4 (shS s); let l := [(23, 0, 32)]
  [.to (L p) (cR2 s p) (cR2 s p) [(57, pl (v 57) 32), (58, pl (v 58) 32), (60, addS (.lit 4) (v 60)), (61, addS (.lit 4) (v 61))] [(more2, true)] l x,
    .to (L p) (cR2 s p) (cK 62 s p) [(60, addS (.lit 4) (v 61)), (62, lp (addS (.lit 4) (v 61)) 1)] [(more2, false)] l x]

/-! ## The sort -/

def big : SBool := .not (ltS (v 54) (.lit 21))
def two : SBool := .not (ltS (v 54) (.lit 2))
/-- The blocks are more than half the window. -/
def half54 (m : Sym) (s : Nat) : SBool := gtS (addS (shlS m (s + 1)) (shlS m (s + 1))) (.lit 1024)
def eK (s p : Nat) : List Ed :=
  [callE p ProverAsm.Contract.Sort.ipnsortUsizeLabel [] (cK 54 s p) (cRs s p) [(.rdi, v 52), (.rsi, v 54)] [(two, true), (big, true)],
    .to (L p) (cK 54 s p) (cQ0 s p) [(57, v 52), (65, v 60)] [(two, true), (big, false)],
    .to (L p) (cK 54 s p) (cD s p) [] [(two, false), (half54 (v 54) s, true)], .to (L p) (cK 54 s p) (cU s p) [(62, v 54)] [(two, false), (half54 (v 54) s, false)]]
def odd : SBool := .not (.cmp .eq .W8 (.bin .and .W8 (v 54) (.lit 1)) (.lit 0))
def is2 : SBool := .not (eqS (v 54) (.lit 2))
abbrev ld8 : Sym := .load 22 8 8
def lt10 : SBool := ltS ld8 ld0
/-- To the first insertion, at word `i`. -/
def σQ (i : Nat) : List (Nat × Sym) := [(59, addS (v 52) (.lit (8 * i))), (57, addS (v 52) (.lit (8 * i - 8))), (66, addS (v 52) (mulS (v 54) (.lit 8)))]
def eQ0 (s p : Nat) : List Ed :=
  let A := cQ0 s p
  let sw : SState → Bool := stores 22 0 2 (fun j ↦ if j = 0 then ld8 else ld0)
  [.to (L p) A (cQ1 s p) (σQ 1) [(odd, true), (is2, true)], failE 1819 [(odd, true), (is2, false)],
    .to (L p) A (cQ1 s p) (σQ 2) [(odd, false), (.not lt10, true), (is2, true)], .to (L p) A (cR s p) [] [(odd, false), (.not lt10, true), (is2, false)],
    .to (L p) A (cQ1 s p) (σQ 2) [(odd, false), (.not lt10, false), (is2, true)] [(22, 0, 16)] sw,
    .to (L p) A (cR s p) [] [(odd, false), (.not lt10, false), (is2, false)] [(22, 0, 16)] sw]

/-- To the first step of a word down, from the place `q`: the free place is the second word, or not. -/
def toIns (s p : Nat) (A : Cut2) (C : Bool → Cut2) (q w u : Sym) (cs : List (SBool × Bool)) (lim : List (Nat × Nat × Nat)) (x : SState → Bool) : Ed :=
  Ed.and (.to (L p) A (C true) [(61, q), (63, w), (64, u), (57, v 52)] cs lim x) (.to (L p) A (C false) [(61, q), (63, w), (64, u), (57, addS q (.lit (2 ^ 64 - 16)))] cs lim x)
def eQ1 (s p : Nat) : List Ed :=
  [.to (L p) (cQ1 s p) (cQ3 s p) [(57, v 59)] [(.not lt10, true)], toIns s p (cQ1 s p) (fun z ↦ cQ2 z s p) (v 59) ld8 ld0 [(.not lt10, false)] [] fun _ ↦ true]
def backS : Sym := addS (v 61) (.lit (2 ^ 64 - 8))
def atTop : SBool := eqS backS (v 52)
/-- The steps of a word down, to the cut `B` after it. -/
def dIns (z : Bool) : List (SBool × Bool) := [(atTop, !z)]
def eIns (z : Bool) (s p : Nat) (C : Bool → Cut2) (B : Cut2) (σ : List (Nat × Sym)) : List Ed :=
  if z then [.to (L p) (C true) B σ [(atTop, true)] [(22, 0, 16)] (stores 22 0 2 fun j ↦ if j = 0 then v 63 else v 64)]
  else [toIns s p (C false) C backS (v 63) ld0 [(atTop, false), (ltS (v 63) ld0, true)] [(22, 16, 24)] (stores 22 2 1 fun _ ↦ v 64),
    .to (L p) (C false) B σ [(atTop, false), (ltS (v 63) ld0, false)] [(22, 8, 24)] (stores 22 1 2 fun j ↦ if j = 0 then v 63 else v 64)]
def eQ2 (z : Bool) (s p : Nat) : List Ed := eIns z s p (fun z ↦ cQ2 z s p) (cQ3 s p) [(57, v 59)]
def eQ3 (s p : Nat) : List Ed :=
  [.to (L p) (cQ3 s p) (cQ5 s p) [] [(.not lt10, true)], toIns s p (cQ3 s p) (fun z ↦ cQ4 z s p) (pl (v 59) 8) ld8 ld0 [(.not lt10, false)] [] fun _ ↦ true]
def eQ4 (z : Bool) (s p : Nat) : List Ed := eIns z s p (fun z ↦ cQ4 z s p) (cQ5 s p) []
def lastQ : SBool := eqS (pl (v 59) 16) (v 66)
def eQ5 (s p : Nat) : List Ed :=
  [.to (L p) (cQ5 s p) (cR s p) [] [(lastQ, true)], .to (L p) (cQ5 s p) (cQ1 s p) [(59, pl (v 59) 16), (57, pl (v 59) 8)] [(lastQ, false)]]

/-! ## The distinct blocks -/

def eR (s p : Nat) : List Ed := [.to (L p) (cR s p) (cE1 s p) [(60, .lit 0), (57, v 52)]]
def eRs (s p : Nat) : List Ed := [.to (L p) (cRs s p) (cR s p) [(65, v 60)]]
def sameE : SBool := eqS ld8 ld0
def moreE : SBool := .not (eqS (v 65) (lp (v 60) 1))
def eE1 (s p : Nat) : List Ed :=
  [.to (L p) (cE1 s p) (cE2 s p) [] [(sameE, true)], .to (L p) (cE1 s p) (cE1 s p) [(60, lp (v 60) 1), (57, pl (v 57) 8)] [(sameE, false), (moreE, true)],
    .to (L p) (cE1 s p) (cU0 s p) [(62, v 54)] [(sameE, false), (moreE, false)]]
def endE : SBool := .not (ltS (lp (v 60) 2) (v 54))
def parE : SBool := .not (.cmp .eq .W8 (.bin .and .W8 (.bin .sub .W32 (.un .trunc .W32 (v 60)) (v 65)) (.lit 1)) (.lit 0))
def moreE2 : SBool := .not (eqS (addS (v 65) (.lit (2 ^ 64 - 2))) (v 60))
def toE4 (q r : Sym) : List (Nat × Sym) := [(60, q), (61, r), (57, addS (v 52) (mulS (subS r (.lit 1)) (.lit 8))), (59, addS (v 52) (mulS q (.lit 8))), (66, lp (v 65) 1)]
def eE2 (s p : Nat) : List Ed :=
  [.to (L p) (cE2 s p) (cU0 s p) [(62, lp (v 60) 1)] [(endE, true)], .to (L p) (cE2 s p) (cE4 s p) (toE4 (lp (v 60) 2) (lp (v 60) 1)) [(endE, false), (parE, true), (moreE2, true)],
    failE 1920 [(endE, false), (parE, true), (moreE2, false)], .to (L p) (cE2 s p) (cE3 s p) [(61, lp (v 60) 1)] [(endE, false), (parE, false)]]
def sameE3 : SBool := eqS (.load 22 16 8) ld0
def eE3 (s p : Nat) : List Ed :=
  let q := pl (v 61) 2
  let l := [(22, 8, 16)]; let x := stores 22 1 1 fun _ ↦ .load 22 16 8
  [.to (L p) (cE3 s p) (cE4 s p) (toE4 q (v 61)) [(moreE2, true), (sameE3, true)], .to (L p) (cE3 s p) (cU0 s p) [(62, v 61)] [(moreE2, false), (sameE3, true)],
    .to (L p) (cE3 s p) (cE4 s p) (toE4 q (lp (v 61) 1)) [(moreE2, true), (sameE3, false)] l x, .to (L p) (cE3 s p) (cU0 s p) [(62, lp (v 61) 1)] [(moreE2, false), (sameE3, false)] l x]
def sameE4 : SBool := eqS (.load 23 0 8) ld0
def keepE : List (Nat × Nat × Nat) := [(22, 8, 16)]
def keepX : SState → Bool := stores 22 1 1 fun _ ↦ .load 23 0 8
def eE4 (s p : Nat) : List Ed :=
  [.to (L p) (cE4 s p) (cE5 true s p) [(59, pl (v 59) 8)] [(.not sameE4, false)],
    .to (L p) (cE4 s p) (cE5 false s p) [(61, lp (v 61) 1), (57, pl (v 57) 8), (59, pl (v 59) 8)] [(.not sameE4, true)] keepE keepX]
def lastE : SBool := eqS (v 66) (pl (v 60) 2)
def eE5 (e : Bool) (s p : Nat) : List Ed :=
  let A := cE5 e s p
  [.to (L p) A (cU0 s p) [(62, v 61)] [(lastE, true), (sameE4, true)], .to (L p) A (cE4 s p) [(60, pl (v 60) 2), (59, pl (v 59) 8)] [(lastE, false), (sameE4, true)],
    .to (L p) A (cU0 s p) [(62, lp (v 61) 1)] [(lastE, true), (sameE4, false)] keepE keepX,
    .to (L p) A (cE4 s p) [(60, pl (v 60) 2), (59, pl (v 59) 8), (61, lp (v 61) 1), (57, pl (v 57) 8)] [(lastE, false), (sameE4, false)] keepE keepX]
def fewS (m : Sym) (s : Nat) : SBool := leS (addS (shlS m (s + 1)) (shlS m (s + 1))) (.lit 1024)
def eU0 (s p : Nat) : List Ed :=
  [.to (L p) (cU0 s p) (cU s p) [] [(fewS (v 62) s, true)], .to (L p) (cU0 s p) (cD s p) [] [(fewS (v 62) s, false)]]

/-! ## The blocks of a step -/

/-- The places of a step's numbers: of a ghost, a base and a number. `n` the layer's entries, `st` its row's start. -/
def stG (b : Bool) (D s : Nat) : List (Nat × Nat × Nat) :=
  let n := D - 1 - s; let t := 8 * (s * D - s * (s - 1) / 2 + 1); let h := 2 ^ s
  [(70, 41, t), (71, 41, t + 8 * n), (73, 42, 6144 * s), (74, 41, t + 96), (75, 41, t + 8 * (n / 16 * 16)), (76, 41, t + 8 * (n / 4 * 4)), (77, 0, n / 4 * 4),
    (79, 0, n / 16 * 16), (88, 0, n), (89, 0, 8 * n + 2 ^ 64 - 8), (91, 0, 0)] ++
    if b then [(100, 0, n / 4 * 4), (101, 0, n / 16 * 16), (102, 41, t), (68, 0, 1024), (58, 50, 24 * h)] else [(90, 0, n), (86, 0, 24 * h)]
/-- The places of the dense step's numbers that count from step to step, `s0` the first dense step. -/
def deG (D s0 s : Nat) : List (Nat × Nat × Nat) := [(93, 0, s0), (94, 0, s - s0), (95, 0, 8 * D + 2 ^ 64 - 16 - 8 * s), (96, 41, 8 * D * s + 104), (97, 41, 8 * D * s + 8)]
def knT (l : List (Nat × Nat × Nat)) (i : Nat) : Option (Nat × BitVec 64) := (l.lookup i).map fun q ↦ (q.1, BitVec.ofNat 64 q.2)
def kn0 (D : Nat) : List (Nat × Nat × Nat) := [(46, 0, D), (49, 0, D * (D + 1) / 2)]
def allD (f : Nat → Bool) : Bool := (List.range' 10 18).all f
def base (s : Nat) : Sym := shrS (shlS (v 53) 10) (s + 1)
def gsOf (l : List (Nat × Nat × Nat)) : List Nat := l.map (·.1)
def eU (s p : Nat) : List Ed := [.toG (L p) (cU s p) (cB false s p) (72 :: gsOf (stG false 0 0)) [(67, v 52), (57, v 52), (68, addS (v 52) (mulS (v 62) (.lit 8)))]
  [(zeroS (v 62), false)] [] fun σ ↦ sv σ 72 == base s &&
    allD fun D ↦ numsOk (knT (kn0 D)) σ (stG false D s)]
/-- No dense step is left. -/
def noDense (s : Nat) : SBool := .not (ltS (subS (v 46) (.lit 10)) (if s = 0 then v 46 else subS (v 46) (.lit s)))
def eD (s p : Nat) : List Ed := [.toG (L p) (cD s p) (cL s p) [93, 94, 95, 96, 97, 98] [] [(noDense s, false)] [] fun σ ↦
  allD fun D ↦ numsOk (knT (kn0 D)) σ ((98, 0, D - s) :: deG D s s)]
def eL (s p : Nat) : List Ed := [.toG (L p) (cL s p) (cL1 (v 103) s p) [99, 103] [] [] [] fun σ ↦ allD fun D ↦ numsOk (knT (kn0 D ++ [(98, 0, D - s)])) σ [(99, 0, D - 1 - s), (103, 0, s + 1)]]
def knL (D s0 s : Nat) : List (Nat × Nat × Nat) := kn0 D ++ (98, 0, D - s) :: (99, 0, D - 1 - s) :: deG D s0 s
def eL1 (s p : Nat) : List Ed := [.toG (L p) (cL1 (.lit (s + 1)) s p) (cB true s p) (72 :: gsOf (stG true 0 0)) [(67, .lit 0), (56, v 50)] [] [] fun σ ↦
  sv σ 72 == base s && allD fun D ↦ (List.range (s + 1)).all fun s0 ↦ numsOk (knT (knL D s0 s)) σ (stG true D s)]
def tab3 (i : Sym) (t : Sym) : List (Nat × Sym) :=
  [(83, addS t (mulS (.un (.zext .W8) .W32 i) (.lit 8))), (84, addS t (addS (.lit 2048) (mulS (.un (.zext .W8) .W32 (.un (.bytes 1 1) .W64 i)) (.lit 8)))),
    (85, addS t (addS (.lit 4096) (mulS (shrS i 16) (.lit 8))))]
def dbl (s : Nat) : Sym := shlS (addS ld0 ld0) s
def dbl2 (s : Nat) : Sym := shlS (lp (mulS ld0 (.lit 2)) 2) s
def dB (s : Nat) : List (SBool × Bool) := [(ltS (dbl2 s) (dbl s), true), (gtS (dbl2 s) (.lit 1024), true), (ltS (subS (dbl2 s) (dbl s)) (.lit (2 ^ s)), true)]
def eB (b : Bool) (s p : Nat) : List Ed :=
  if b then [.to (L p) (cB true s p) (cI true s p) ((69, addS (v 72) (v 67)) :: tab3 (addS (v 72) (v 67)) (v 73))]
  else [.toG (L p) (cB false s p) (cI0 s p) [56, 58, 80, 81, 82, 92, 69] (tab3 (addS (v 72) ld0) (v 73))]
def farS : SBool := .not (ltS (v 69) (.lit 16777216))
/-- The row is past the table. -/
def dI (b : Bool) (s : Nat) : List (SBool × Bool) := if b then [(ltS (v 46) (v 98), true)] else [(.not (ltS (.lit s) (v 46)), true)]
/-- The bits of a block's number from `24` on, each set or not. -/
def paths : Nat → List (List (SBool × Bool))
  | 0 => [[]]
  | n + 1 => (paths n).flatMap fun cs ↦ [(.not (.cmp .bit .W64 (v 69) (.lit (24 + n))), true) :: cs, (.not (.cmp .bit .W64 (v 69) (.lit (24 + n))), false) :: cs]
/-- The loops that sum the twiddle from the row of `n` entries. -/
def eJ (b : Bool) (D s p : Nat) : List Ed := (paths (D - 1 - s - 24)).map fun cs ↦
  .toG (L p) (cJ b D s p) (cW b s p) [78] (rowG b D s) cs [] fun σ ↦ rowSum cs 22 69 (D - 1 - s) (sv σ 78)
def twS : Sym := .bin .xor .W64 (.bin .xor .W64 (.load 23 0 8) (.load 22 0 8)) (.load 24 0 8)
def eI (b : Bool) (s p : Nat) : List Ed :=
  [.to (L p) (cI b s p) (cJ0 b s p) [] [(farS, true)], .to (L p) (cI b s p) (cW b s p) [(78, twS)] [(farS, false)]]
def noMul : SBool := zeroS (v 78)
def big4 (s : Nat) : Bool := Nat.ble 4 (3 * 2 ^ s)
def σM : List (Nat × Sym) := [(60, .lit 0), (61, .lit 0), (57, v 56), (59, v 58)]
/-! ## The loops of a block -/

/-- The bounds checks of the product's loop. -/
def dM (b : Bool) (s : Nat) : List (SBool × Bool) :=
  let c := v 60; let h := 3 * 2 ^ s / 4
  [(eqS (.lit (h + 1)) c, true), (eqS (.lit h) c, true)]
def moreM (s : Nat) : SBool := .not (eqS (.lit (3 * 2 ^ s / 4)) (lp (v 60) 1))
def sM (l : Nat) : Sym := .bin .xor .W64 (.load 23 (8 * l) 8) (.load 22 (8 * l) 8)
def loM (l : Nat) : Sym := .bin .clmul .W64 (sM l) (v 78)
def hiM (l : Nat) : Sym := .bin .clmulhi .W64 (sM l) (v 78)
def pMo (sh lo hi b : Nat → Sym) (l : Nat) : Sym :=
  .bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (lo l) (sh l)) (.bin .shl .W64 (ChunkWalk.zS (hi l)) (.lit 3))) (.bin .xor .W64 (b l) (ChunkWalk.zS (hi l)))
def shM (hi : Nat → Sym) (l : Nat) : Sym := shufLaneSym tabV4 ((List.range 4).map fun l ↦ ChunkWalk.shr60 (hi l)) l
def pM : Nat → Sym := pMo (shM hiM) loM hiM fun l ↦ .load 23 (8 * l) 8
def xM (S : SState) : Bool := stores 22 0 4 sM S && stores 23 0 4 pM S
/-- **A call of `memcpy`**, with RSP at the frame's base: `n` bytes from `src` to `dst`, which are in the range `clim` of the frame, or in no region of the cut. -/
def cpE (p : Nat) (A B : Cut2) (σ : List (Nat × Sym)) (clim : List (Nat × Nat × Nat)) (dst src : Sym) (n : Nat) (cs : List (SBool × Bool) := [])
    (lim : List (Nat × Nat × Nat) := []) (x : SState → Bool := fun _ ↦ true) : Ed :=
  ⟨cs, .call "memcpy" B.i, fun S ↦ callOk2 σ [] [] A B B.rs.length S ((0, 0, (L p).F) :: lim) clim [] && covered σ [] A B (0, 0, (L p).F) &&
    lim.all (fun r ↦ A.born.contains r.1) && σ.all (fun q ↦ Nat.ble 50 q.1) && S.reg .rsp == some (.ptr 0 0) &&
    S.reg .rdi == some dst && S.reg .rsi == some src && S.reg .rdx == some (.lit n) && x S⟩

/-- The words of a half that the vector loop does, and the bytes after them. -/
def mid (s : Nat) : Nat := 3 * 2 ^ s / 4 * 4
def rem (s : Nat) : Nat := 8 * (3 * 2 ^ s % 4)
/-- The place `o` bytes after `b`. -/
def pa (b : Sym) (o : Nat) : Sym := if o = 0 then b else addS b (.lit o)
def buf : List (Nat × Nat × Nat) := [(0, 328, 360)]
def σT (s : Nat) : List (Nat × Sym) := [(85, pa (v 56) (8 * mid s))]
/-- The place of the lower half's last words. -/
def lowS (b : Bool) (s : Nat) : Sym := if b then pa (v 56) (24 * 2 ^ s + 8 * mid s) else pa (v 58) (8 * mid s)
def l2 (n : Nat) : List (Nat × Nat × Nat) := [(22, 0, n), (23, 0, n)]
def more60 : SBool := .not (eqS (subS (v 60) (.lit 1)) (.lit 0))
def eM (b : Bool) (s p : Nat) : List Ed :=
  let A := cM b s p
  [.to (L p) A A [(57, .ptr 22 32), (59, .ptr 23 32), (60, lp (v 60) 1), (61, lp (v 61) 4)] [(moreM s, true)] (l2 32) xM,
    if s < 2 then cpE p A (cT1 b s p) (σT s) buf (.ptr 0 328) (pa (v 56) (8 * mid s)) (rem s) [(moreM s, false)] (l2 32) xM
    else .to (L p) A (cZ b s p) [] [(moreM s, false)] (l2 32) xM]
/-- The product's leaves at `s = 0`, where the loop has no turn. -/
def eW0 (b : Bool) (p : Nat) : Ed := cpE p (cW b 0 p) (cT1 b 0 p) (σT 0) buf (.ptr 0 328) (v 56) 24 [(noMul, false)]
def eW (b : Bool) (s p : Nat) : List Ed :=
  let A := cW b s p
  let w := if Nat.ble 5 s then [Ed.to (L p) A (cO b s p) [] [(noMul, true)]] else
    if b then [.to (L p) A (cX b s p) [(60, .lit (2 ^ s)), (61, .lit 0), (57, v 56), (59, v 58)] [(noMul, true)]]
    else [.to (L p) A (cX b s p) [(60, .lit (2 ^ s)), (61, addS (lp (v 50) 16) (shlS (v 92) 3)), (57, v 56), (59, v 58)] [(noMul, true)]]
  w ++ [if s = 0 then eW0 b p else .to (L p) A (cM b s p) σM [(noMul, false)]]

def xS (S : SState) : Bool := stores 22 0 3 (fun j ↦ .bin .xor .W64 (.load 22 (8 * j) 8) (.load 23 (8 * j) 8)) S
def xS12 (S : SState) : Bool := stores 22 0 12 (fun j ↦ .bin .xor .W64 (.load 22 (8 * j) 8) (.load 23 (8 * j) 8)) S
def eX (b : Bool) (s p : Nat) : List Ed :=
  let A := cX b s p
  [.to (L p) A A [(57, .ptr 22 24), (59, .ptr 23 24), (60, subS (v 60) (.lit 1)), (61, lp (v 61) 24)] [(more60, true)] [(22, 0, 24)] xS,
    .to (L p) A (cZ b s p) [] [(more60, false)] [(22, 0, 24)] xS]
def eO (b : Bool) (s p : Nat) : List Ed :=
  let A := cO b s p
  if b then [.to (L p) A (cX b s p) [(60, .lit (2 ^ s)), (61, .lit 0), (57, v 56), (59, v 58)], .to (L p) A (cV b s p) [(60, .lit (2 ^ s)), (61, .lit 0), (57, v 56), (59, v 58)]]
  else [.toG (L p) A (cX b s p) [61] [(60, .lit (2 ^ s)), (57, v 56), (59, v 58)], .toG (L p) A (cV b s p) [61] [(60, .lit (2 ^ s)), (57, v 56), (59, v 58)]]
def more4 : SBool := .not (eqS (addS (.lit (2 ^ 64 - 4)) (v 60)) (.lit 0))
def eV (b : Bool) (s p : Nat) : List Ed :=
  let A := cV b s p
  [.to (L p) A A [(57, .ptr 22 96), (59, .ptr 23 96), (60, addS (.lit (2 ^ 64 - 4)) (v 60)), (61, lp (v 61) 96)] [(more4, true)] [(22, 0, 96)] xS12,
    .to (L p) A (cZ b s p) [] [(more4, false)] [(22, 0, 96)] xS12]
def moreT (x : Sym) : SBool := .not (ltS (subS (v 46) (.lit 10)) x)
def eZ (b : Bool) (s p : Nat) : List Ed :=
  let A := cZ b s p
  if b then
    let w := gtS (.lit (2 * 2 ^ s)) (subS (v 68) (.lit (2 * 2 ^ s)))
    (.to (L p) A (cB true s p) [(56, addS (.lit (48 * 2 ^ s)) (v 56)), (58, addS (.lit (48 * 2 ^ s)) (v 58)), (67, lp (v 67) 1), (68, subS (v 68) (.lit (2 * 2 ^ s)))] [(w, false)]) ::
      if s < 9 then [.toG (L p) A (cL (s + 1) p) [93, 94, 95, 96, 97] [(98, v 99)] [(w, true), (moreT (v 99), false)] [] fun σ ↦
        allD fun D ↦ (List.range (s + 1)).all fun s0 ↦ numsOk (knT (knL D s0 s)) σ (deG D s0 (s + 1))] else [.to (L p) A (cF1 p) [] [(w, true), (moreT (v 99), true)]]
  else if 9 ≤ s then [.to (L p) A (cF1 p) [] [(eqS (pl (v 67) 8) (v 68), true), (noDense 10, true)], .to (L p) A (cB b s p) [(67, pl (v 67) 8), (57, pl (v 67) 8)] [(eqS (pl (v 67) 8) (v 68), false)]]
  else [.to (L p) A (cT (s + 1) p) [] [(eqS (pl (v 67) 8) (v 68), true)], .to (L p) A (cB b s p) [(67, pl (v 67) 8), (57, pl (v 67) 8)] [(eqS (pl (v 67) 8) (v 68), false)]]
/-! The copies of the last words. -/
def ldB (i : Nat) : List (Nat × Sym) := (List.range 4).map fun j ↦ (i + j, .load 0 (328 + 8 * j) 8)
def eT1 (b : Bool) (s p : Nat) : List Ed := [cpE p (cT1 b s p) (cT2 b s p) ((84, lowS b s) :: ldB 110) buf (.ptr 0 328) (lowS b s) (rem s)]
def eT2 (b : Bool) (s p : Nat) : List Ed := [cpE p (cT2 b s p) (cT3 b s p)
  ((ldB 118) ++ (List.range 4).map fun j ↦ (114 + j, .bin .xor .W64 (.load 0 (328 + 8 * j) 8) (v (110 + j)))) [] (v 85) (.ptr 0 328) (rem s)
  [] [] (stores 0 41 4 fun j ↦ .bin .xor .W64 (.load 0 (328 + 8 * j) 8) (v (110 + j)))]
def loT (l : Nat) : Sym := .bin .clmul .W64 (v (114 + l)) (v 78)
def hiT (l : Nat) : Sym := .bin .clmulhi .W64 (v (114 + l)) (v 78)
def pT (l : Nat) : Sym :=
  .bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (loT l) (shM hiT l)) (.bin .shl .W64 (ChunkWalk.zS (hiT l)) (.lit 3))) (.bin .xor .W64 (ChunkWalk.zS (hiT l)) (v (118 + l)))
def eT3 (b : Bool) (s p : Nat) : List Ed := [cpE p (cT3 b s p) (cT4 b s p) [] [] (v 84) (.ptr 0 328) (rem s) [] [] (stores 0 41 4 pT)]
def eT4 (b : Bool) (s p : Nat) : List Ed := [.to (L p) (cT4 b s p) (cZ b s p) []]

/-! ## After the steps: the strips -/

def eF1 (p : Nat) : List Ed := [callE p "free" [] (cF1 p) (cF2 p) [(.rdi, v 52)]]
/-- No nonzero: nothing to free. -/
def dF : List (SBool × Bool) := [(eqS (v 54) (.lit 0), true)]
def eF2 (p : Nat) : List Ed := [callE p "free" [] (cF2 p) (cF3 p) [(.rdi, v 51)]]
def noRows : SBool := zeroS (v 47)
def small : SBool := eqS (.bin .shr .W64 (.bin .or .W64 (v 53) (v 47)) (.lit 32)) (.lit 0)
def eF3 (p : Nat) : List Ed := [failE 2190 [(noRows, true)], .to (L p) (cF3 p) (cV1 true p) [] [(noRows, false), (small, true)], .to (L p) (cF3 p) (cV1 false p) [] [(noRows, false), (small, false)]]
def eV2 (b : Bool) (p : Nat) : List Ed := [.to (L p) (cV2 b p) (cV3 p) [(104, v 60), (105, v 61)]]
def noStrip : SBool := gtS (.lit 16) (subS (.lit 1024) (v 61))
def dV4 : List (SBool × Bool) := [(noStrip, true)]
def eV4 (p : Nat) : List Ed := [.to (L p) (cV4 p) (cG0 p) [(107, .lit 0), (106, subS (.lit 1024) (v 61)), (59, v 50)] [(noStrip, false)]]
def x3 (a : Sym) : Sym := addS a (mulS a (.lit 2))
/-- Where the strip goes. -/
def dstS : Sym := addS (addS (v 43) (shlS (x3 (mulS (v 48) (v 104))) 3)) (mulS (x3 (mulS (addS (v 105) (mulS (v 47) (v 107))) (.lit 16))) (.lit 8))
def eG0 (p : Nat) : List Ed := [cpE p (cG0 p) (cG1 p) [] [] dstS (v 59) 384]
def leftG : Sym := subS (v 106) (.lit 16)
def moreG : SBool := leS (.lit 16) leftG
def eG1 (p : Nat) : List Ed :=
  [.to (L p) (cG1 p) (cG0 p) [(107, lp (v 107) 1), (106, leftG), (59, addS (.lit 384) (v 59))] [(moreG, true)], .to (L p) (cG1 p) (cH p) [(53, pl (v 53) 1)] [(moreG, false)]]

/-- The end of the dense steps. -/
def dZ (b : Bool) (s : Nat) : List (SBool × Bool) := if b then [(moreT (v 99), s < 9)] else if 9 ≤ s then [(noDense 10, false)] else []
/-- A panic's, or the end of the steps. -/
def dU : List (SBool × Bool) := [(zeroS (v 62), true)]
def dD (s : Nat) : List (SBool × Bool) := [(noDense s, true)]
def dJ (b : Bool) : List (SBool × Bool) := if b then [] else [(eqS (v 46) (.lit 0), true)]

/-- **The check of a cut**: each leaf of its walk is an edge of the table `es`, or a panic's. -/
def Chk (A : Cut2) (dead : List (SBool × Bool)) (es : List Ed) : Prop := leafAt (run code (jumpTable code) cuts A.i A.S) (okL dead es) = true
instance (A : Cut2) (dead : List (SBool × Bool)) (es : List Ed) : Decidable (Chk A dead es) := inferInstanceAs (Decidable (_ = _))

/-- The words that the prologue's alignment skips. -/
def pd (b : Bool) : Nat := if b then 24 else 8

end

/-! ## The kernel's runs -/

public section

theorem kE : ∀ b : Bool, Chk (cE (pd b)) ([]) (eE (pd b)) := by decide +kernel
theorem kP : ∀ b : Bool, Chk (cP (pd b)) ([]) (eP (pd b)) := by decide +kernel
theorem kA : ∀ b : Bool, Chk (cA (pd b)) ([]) (eA (pd b)) := by decide +kernel
theorem kA7 : ∀ b : Bool, Chk (cA7 (pd b)) ([]) (eA7 (pd b)) := by decide +kernel
theorem kA9 : ∀ b : Bool, Chk (cA9 (pd b)) ([]) (eA9 (pd b)) := by decide +kernel
theorem kH : ∀ b : Bool, Chk (cH (pd b)) ([]) (eH (pd b)) := by decide +kernel
theorem kS : ∀ b : Bool, Chk (cS (pd b)) ([]) (eS (pd b)) := by decide +kernel
theorem kX0 : ∀ b : Bool, Chk (cX0 (pd b)) ([]) (eX0 (pd b)) := by decide +kernel
theorem kS1 : ∀ b : Bool, Chk (cS1 (pd b)) (dS1) (eS1 (pd b)) := by decide +kernel
theorem kB0 : ∀ b : Bool, Chk (cB0 (pd b)) ([]) (eB0 (pd b)) := by decide +kernel
theorem kB1 : ∀ b : Bool, Chk (cB1 (pd b)) ([]) (eB1 (pd b)) := by decide +kernel
theorem kB3 : ∀ b : Bool, Chk (cB3 (pd b)) ([]) (eB3 (pd b)) := by decide +kernel
theorem kB2 : ∀ b : Bool, Chk (cB2 (pd b)) ([]) (eB2 (pd b)) := by decide +kernel
theorem kB4 : ∀ b : Bool, Chk (cB4 (pd b)) ([]) (eB4 (pd b)) := by decide +kernel
theorem kC : ∀ b : Bool, Chk (cC (pd b)) ([]) (eC (pd b)) := by decide +kernel
theorem kF : ∀ b : Bool, Chk (cF (pd b)) ([]) (eF (pd b)) := by decide +kernel
theorem kF0 : ∀ b : Bool, Chk (cF0 (pd b)) (dF0) (eF0 (pd b)) := by decide +kernel
theorem kAl : ∀ b : Bool, Chk (cAl (pd b)) ([]) (eAl (pd b)) := by decide +kernel
theorem kG : ∀ b : Bool, Chk (cG (pd b)) (dG) (eG (pd b)) := by decide +kernel
theorem kGb : ∀ b : Bool, Chk (cGb (pd b)) (dGb) (eGb (pd b)) := by decide +kernel
theorem kGe : ∀ b : Bool, Chk (cGe 54 (pd b)) ([]) (eGe (pd b)) := by decide +kernel
theorem kAb : ∀ b : Bool, Chk (cAb (pd b)) ([]) (eAb (pd b)) := by decide +kernel
theorem kT : ∀ b : Bool, ∀ s < 10, Chk (cT s (pd b)) (dT) (eT s (pd b)) := by decide +kernel
theorem kR16 : ∀ b : Bool, ∀ s < 10, Chk (cR16 s (pd b)) ([]) (eR16 s (pd b)) := by decide +kernel
theorem kR4 : ∀ b : Bool, ∀ s < 10, Chk (cR4 s (pd b)) ([]) (eR4 s (pd b)) := by decide +kernel
theorem kR1 : ∀ b : Bool, ∀ s < 10, Chk (cR1 s (pd b)) ([]) (eR1 s (pd b)) := by decide +kernel
theorem kR2 : ∀ b : Bool, ∀ s < 10, Chk (cR2 s (pd b)) ([]) (eR2 s (pd b)) := by decide +kernel
theorem kK : ∀ b : Bool, ∀ s < 10, Chk (cK 54 s (pd b)) ([]) (eK s (pd b)) := by decide +kernel
theorem kQ0 : ∀ b : Bool, ∀ s < 10, Chk (cQ0 s (pd b)) ([]) (eQ0 s (pd b)) := by decide +kernel
theorem kQ1 : ∀ b : Bool, ∀ s < 10, Chk (cQ1 s (pd b)) ([]) (eQ1 s (pd b)) := by decide +kernel
theorem kQ2 : ∀ b z : Bool, ∀ s < 10, Chk (cQ2 z s (pd b)) (dIns z) (eQ2 z s (pd b)) := by decide +kernel
theorem kQ3 : ∀ b : Bool, ∀ s < 10, Chk (cQ3 s (pd b)) ([]) (eQ3 s (pd b)) := by decide +kernel
theorem kQ4 : ∀ b z : Bool, ∀ s < 10, Chk (cQ4 z s (pd b)) (dIns z) (eQ4 z s (pd b)) := by decide +kernel
theorem kQ5 : ∀ b : Bool, ∀ s < 10, Chk (cQ5 s (pd b)) ([]) (eQ5 s (pd b)) := by decide +kernel
theorem kR : ∀ b : Bool, ∀ s < 10, Chk (cR s (pd b)) ([]) (eR s (pd b)) := by decide +kernel
theorem kRs : ∀ b : Bool, ∀ s < 10, Chk (cRs s (pd b)) ([]) (eRs s (pd b)) := by decide +kernel
theorem kE1 : ∀ b : Bool, ∀ s < 10, Chk (cE1 s (pd b)) ([]) (eE1 s (pd b)) := by decide +kernel
theorem kE2 : ∀ b : Bool, ∀ s < 10, Chk (cE2 s (pd b)) ([]) (eE2 s (pd b)) := by decide +kernel
theorem kE3 : ∀ b : Bool, ∀ s < 10, Chk (cE3 s (pd b)) ([]) (eE3 s (pd b)) := by decide +kernel
theorem kE4 : ∀ b : Bool, ∀ s < 10, Chk (cE4 s (pd b)) ([]) (eE4 s (pd b)) := by decide +kernel
theorem kE5 : ∀ b z : Bool, ∀ s < 10, Chk (cE5 z s (pd b)) ([]) (eE5 z s (pd b)) := by decide +kernel
theorem kU0 : ∀ b : Bool, ∀ s < 10, Chk (cU0 s (pd b)) ([]) (eU0 s (pd b)) := by decide +kernel
theorem kU : ∀ b : Bool, ∀ s < 10, Chk (cU s (pd b)) (dU) (eU s (pd b)) := by decide +kernel
theorem kD : ∀ b : Bool, ∀ s < 10, Chk (cD s (pd b)) (dD s) (eD s (pd b)) := by decide +kernel
theorem kL : ∀ b : Bool, ∀ s < 10, Chk (cL s (pd b)) ([]) (eL s (pd b)) := by decide +kernel
theorem kL1 : ∀ b : Bool, ∀ s < 10, Chk (cL1 (.lit (s + 1)) s (pd b)) ([]) (eL1 s (pd b)) := by decide +kernel
theorem kB : ∀ b z : Bool, ∀ s < 10, Chk (cB z s (pd b)) (if z then [] else dB s) (eB z s (pd b)) := by decide +kernel
theorem kI : ∀ b z : Bool, ∀ s < 10, Chk (cI z s (pd b)) (dI z s) (eI z s (pd b)) := by decide +kernel
theorem kW : ∀ b z : Bool, ∀ s < 10, Chk (cW z s (pd b)) ([]) (eW z s (pd b)) := by decide +kernel
theorem kM : ∀ b z : Bool, ∀ s < 10, 0 < s → Chk (cM z s (pd b)) (dM z s) (eM z s (pd b)) := by decide +kernel
theorem kX : ∀ b z : Bool, ∀ s < 10, Chk (cX z s (pd b)) ([]) (eX z s (pd b)) := by decide +kernel
theorem kO : ∀ b z : Bool, ∀ s < 10, 5 ≤ s → Chk (cO z s (pd b)) ([]) (eO z s (pd b)) := by decide +kernel
theorem kV : ∀ b z : Bool, ∀ s < 10, 5 ≤ s → Chk (cV z s (pd b)) ([]) (eV z s (pd b)) := by decide +kernel
theorem kZ : ∀ b z : Bool, ∀ s < 10, Chk (cZ z s (pd b)) (dZ z s) (eZ z s (pd b)) := by decide +kernel
theorem kT1 : ∀ b z : Bool, ∀ s < 2, Chk (cT1 z s (pd b)) ([]) (eT1 z s (pd b)) := by decide +kernel
theorem kT2 : ∀ b z : Bool, ∀ s < 2, Chk (cT2 z s (pd b)) ([]) (eT2 z s (pd b)) := by decide +kernel
theorem kT3 : ∀ b z : Bool, ∀ s < 2, Chk (cT3 z s (pd b)) ([]) (eT3 z s (pd b)) := by decide +kernel
theorem kT4 : ∀ b z : Bool, ∀ s < 2, Chk (cT4 z s (pd b)) ([]) (eT4 z s (pd b)) := by decide +kernel
theorem kF1 : ∀ b : Bool, Chk (cF1 (pd b)) (dF) (eF1 (pd b)) := by decide +kernel
theorem kF2 : ∀ b : Bool, Chk (cF2 (pd b)) (dF) (eF2 (pd b)) := by decide +kernel
theorem kF3 : ∀ b : Bool, Chk (cF3 (pd b)) ([]) (eF3 (pd b)) := by decide +kernel
theorem kV2 : ∀ b z : Bool, Chk (cV2 z (pd b)) ([]) (eV2 z (pd b)) := by decide +kernel
theorem kV4 : ∀ b : Bool, Chk (cV4 (pd b)) (dV4) (eV4 (pd b)) := by decide +kernel
theorem kG0 : ∀ b : Bool, Chk (cG0 (pd b)) ([]) (eG0 (pd b)) := by decide +kernel
theorem kG1 : ∀ b : Bool, Chk (cG1 (pd b)) ([]) (eG1 (pd b)) := by decide +kernel
/-- A domain of `2^D` positions, and a step `s`, where a block's number may be `2^24` or more. -/
@[expose] def bigDs : List (Nat × Nat) := [(26, 0), (27, 0), (27, 1)]
theorem kJ : ∀ b z : Bool, ∀ q ∈ bigDs, Chk (cJ z q.1 q.2 (pd b)) (dJ z) (eJ z q.1 q.2 (pd b)) := by decide +kernel
theorem divRows : ∀ b z : Bool, code[(cV1 z (pd b)).i]? = some (divDir (if z then .W32 else .W64) .rcx) ∧ edge (L (pd b)) [] (cV1 z (pd b)) (cV2 z (pd b)) (afterDiv 60 61 (cV1 z (pd b)).S) = true ∧
    stFree (some 60) (cV1 z (pd b)).S = true ∧ stFree (some 61) (cV1 z (pd b)).S = true := by decide +kernel
theorem divStrip : ∀ b : Bool, code[(cV3 (pd b)).i]? = some (divDir .W32 .r13) ∧ edge (L (pd b)) [] (cV3 (pd b)) (cV4 (pd b)) (afterDiv 60 61 (cV3 (pd b)).S) = true ∧
    stFree (some 60) (cV3 (pd b)).S = true ∧ stFree (some 61) (cV3 (pd b)).S = true := by decide +kernel

end

end ProverX64V3Clmul.Whir.FillStrips
