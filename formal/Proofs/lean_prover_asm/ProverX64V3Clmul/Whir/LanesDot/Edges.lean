module

public import ProverX64V3Clmul.Whir.LanesDot.Walks
public import ProverX64V3Clmul.Whir.LanesDot.Terms
public import ProverX64V3Clmul.Whir.Slots.Kit
import all ProverX64V3Clmul.Whir.LanesDot.Walks

/-!
# `whir_lanes::dot`: the edges between its cuts, and the terms of its words (x86-64)

`g…` is the next cut's ghosts, `k…` the check of the edge, `v…` the values that it gives to ghosts. `blockTabs` computes the terms of a block's code once and compares the
last ones with the sum's. `tailC`: all checks of the code of element `q` past the blocks, with the leaf that is done and the one that goes on.
-/

namespace ProverX64V3Clmul.Whir.LanesDot

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.FieldE
open ProverX64V3Clmul.KeccakGkr.RowsSums (edgeC mkσG Tab)
open ProverX64V3Clmul.Whir.Slots (tabOf tabN tabsC valsC same limC regsC)
open ProverAsm.Commit.X64.RunLayers (learnOk)

set_option Elab.async false

public section

@[expose] section

/-- The bases of the elements' regions at a block's start. -/
def blk (o : Sym) : List (Nat × Sym) := [(61, ad (.var 4) o), (62, ad (.var 2) o)]

noncomputable def gE_404 : List (Nat × Sym) := mkσG 44 c404 wE.S0
noncomputable def gE_167 : List (Nat × Sym) := mkσG 44 c167 wE.S0
noncomputable def gE_23 : List (Nat × Sym) := blk (.lit 0) ++ mkσG 44 c23' wE.S1
noncomputable def g50 : List (Nat × Sym) := mkσG 160 m50 w23.S0
noncomputable def g74 : List (Nat × Sym) := mkσG 160 m74 w50.S0
noncomputable def g98 : List (Nat × Sym) := mkσG 160 m98 w74.S0
noncomputable def g122 : List (Nat × Sym) := mkσG 160 m122 w98.S0
noncomputable def g151 : List (Nat × Sym) := mkσG 160 c151 w122.S0
noncomputable def g151_23 : List (Nat × Sym) := blk (ad (.lit 192) (.var 60)) ++ mkσG 44 c23' w151.S0
noncomputable def g151_167 : List (Nat × Sym) := mkσG 44 c167 w151.S1
noncomputable def g151_404 : List (Nat × Sym) := mkσG 44 c404 w151.S1

/-- The bytes of the blocks, by the ghost that holds the length. -/
def pastB (j : Nat) : Sym :=
  .bin .mul .W64 (.bin .add .W64 (.bin .and .W64 (.var j) (.lit 576460752303423480)) (.bin .mul .W64 (.bin .and .W64 (.var j) (.lit 576460752303423480)) (.lit 2))) (.lit 8)

noncomputable def g167 : List (Nat × Sym) := (61, ad (.var 4) (pastB 3)) :: (62, ad (.var 2) (pastB 8)) :: mkσG 44 (tc' 0) w167.S0

/-- The edges of a block's code, each with the next cut's own ghosts. -/
noncomputable def blockSteps : List (List (Nat × Sym) × List Nat) :=
  [(g50, List.range' 160 12), (g74, List.range' 160 24), (g98, List.range' 160 36), (g122, List.range' 160 48), (g151, List.range' 212 6)]

/-- The number of elements past the blocks, by the ghost that holds the length; the smaller of the two; the smaller number of blocks. -/
def cnt (j : Nat) : Sym := .bin .and .W32 (.un .trunc .W32 (.var j)) (.lit 7)
def mn (a b : Sym) : Sym := .ite (.cmp .ult .W64 a b) a b
def blks : Sym := .ite (.not (.cmp .ult .W64 (.bin .shr .W64 (.var 8) (.lit 3)) (.bin .shr .W64 (.var 3) (.lit 3)))) (.bin .shr .W64 (.var 3) (.lit 3)) (.bin .shr .W64 (.var 8) (.lit 3))

/-- The next ghosts after element `q`, done or to go on. -/
def gD (S : SState) : List (Nat × Sym) := mkσG 44 c404 S
def gN (q : Nat) (S : SState) : List (Nat × Sym) := (61, ad (.var 61) (.lit 24)) :: (62, ad (.var 62) (.lit 24)) :: mkσG 44 (tc' (q + 1)) S

/-- The check of a leaf that is done. -/
def doneC (q : Nat) (S0 : SState) : Bool :=
  edgeC (gD S0) (tc q) c404 2 S0 dirtyF dirtyF [] && endC6 148 (fun i ↦ dotT 1 48 i 1) (tabOf 54 (gD S0) (List.range' 148 6) [])

/-- **The checks of element `q`.** -/
def tailC (q : Nat) (S0 S1 : SState) : Bool :=
  doneC q S0 && (edgeC (gN q S1) (tc q) (tc' (q + 1)) 2 S1 dirtyF dirtyF (tc' (q + 1)).aliases && endC6 148 (fun i ↦ dotT 1 48 i 1) (tabOf 54 (gN q S1) (List.range' 148 6) []) &&
    valsC (gN q S1) ((61, ad (.var 61) (.lit 24)) :: (62, ad (.var 62) (.lit 24)) :: same [49, 50, 51]) && regsC 104 (tc' (q + 1)) [(61, 24), (62, 24)] [(5, 48)])

/-- The checks of a cut with the elements `n`. -/
def eltC (n : Nat) (A' A : Cut2) : Bool :=
  learnOk A' (eltW n) && decide (A.rs[2]? = some (61, 24 * n)) && decide (A.rs[3]? = some (62, 24 * n)) && limC 104 A dirtyF dirtyF && regsC 104 A [(61, 24 * n), (62, 24 * n)] [(5, 48)] &&
    (List.range (3 * n)).all fun j ↦ decide ((⟨2, 8 * j, 8, .var (100 + (3 * 0 + j))⟩ : Write) ∈ A.words) && decide ((⟨3, 8 * j, 8, .var (100 + (3 * n + j))⟩ : Write) ∈ A.words)

end

/-- **The sum's words at a block's end are those of eight products more.** -/
theorem blockTabs : tabsC 54 (endC6 212 fun i ↦ dotT 8 48 i 8) blockSteps [] = true := by decide +kernel

theorem elt23 : eltC 8 c23' c23 = true := by decide +kernel
theorem eltT : (List.range 7).all (fun q ↦ eltC 1 (tc' q) (tc q)) = true := by decide +kernel

theorem kE_404 : edgeC gE_404 entry c404 2 wE.S0 dirtyF dirtyF [] = true := by decide +kernel
theorem kE_167 : edgeC gE_167 entry c167 2 wE.S0 dirtyF dirtyF [] = true := by decide +kernel
theorem kE_23 : edgeC gE_23 entry c23' 2 wE.S1 dirtyF dirtyF c23'.aliases = true := by decide +kernel
theorem k50 : edgeC g50 c23 m50 4 w23.S0 dirtyF dirtyF [] = true := by decide +kernel
theorem k74 : edgeC g74 m50 m74 4 w50.S0 dirtyF dirtyF [] = true := by decide +kernel
theorem k98 : edgeC g98 m74 m98 4 w74.S0 dirtyF dirtyF [] = true := by decide +kernel
theorem k122 : edgeC g122 m98 m122 4 w98.S0 dirtyF dirtyF [] = true := by decide +kernel
theorem k151 : edgeC g151 m122 c151 4 w122.S0 dirtyF dirtyF [] = true := by decide +kernel
theorem k151_23 : edgeC g151_23 c151 c23' 2 w151.S0 dirtyF dirtyF c23'.aliases = true := by decide +kernel
theorem k151_167 : edgeC g151_167 c151 c167 2 w151.S1 dirtyF dirtyF [] = true := by decide +kernel
theorem k151_404 : edgeC g151_404 c151 c404 2 w151.S1 dirtyF dirtyF [] = true := by decide +kernel
theorem k167 : edgeC g167 c167 (tc' 0) 2 w167.S0 dirtyF dirtyF (tc' 0).aliases = true := by decide +kernel
theorem kX : exitOk fsz c404.toCut w404.S0 (.var 16) dirtyO = true := by decide +kernel

theorem vE_404 : accC6 gE_404 148 (fun _ ↦ .lit 0) = true := by decide +kernel
theorem vE_167 : (valsC gE_167 [(51, mn (cnt 8) (cnt 3))] && accC6 gE_167 148 fun _ ↦ .lit 0) = true := by decide +kernel
theorem vE_23 : (valsC gE_23 (blk (.lit 0) ++ [(44, cnt 3), (45, cnt 8), (46, ad (.bin .shl .W64 blks (.lit 6)) (.bin .mul .W64 (.bin .shl .W64 blks (.lit 6)) (.lit 2))),
    (47, ad (.var 2) (.lit 160)), (48, ad (.var 4) (.lit 160)), (60, .lit 0)]) && accC6 gE_23 148 fun _ ↦ .lit 0) = true := by decide +kernel
theorem v151_23 : (valsC g151_23 (blk (ad (.lit 192) (.var 60)) ++ (60, ad (.lit 192) (.var 60)) :: same [44, 45, 46, 47, 48]) && accC6 g151_23 148 fun i ↦ .var (212 + i)) = true := by
  decide +kernel
theorem v151_167 : (valsC g151_167 [(51, mn (.var 45) (.var 44))] && accC6 g151_167 148 fun i ↦ .var (212 + i)) = true := by decide +kernel
theorem v151_404 : accC6 g151_404 148 (fun i ↦ .var (212 + i)) = true := by decide +kernel
theorem v167 : (valsC g167 [(49, ad (.var 4) (pastB 3)), (50, ad (.var 2) (pastB 8)), (61, ad (.var 4) (pastB 3)), (62, ad (.var 2) (pastB 8)), (51, .var 51)] &&
    accC6 g167 148 fun i ↦ .var (148 + i)) = true := by decide +kernel

theorem ck0 : tailC 0 t0.S0 t0.S0 = true := by decide +kernel
theorem ck1 : tailC 1 t1.S0 t1.S0 = true := by decide +kernel
theorem ck2 : tailC 2 t2.S0 t2.S0 = true := by decide +kernel
theorem ck3 : tailC 3 t3.S0 t3.S0 = true := by decide +kernel
theorem ck4 : tailC 4 t4.S0 t4.S0 = true := by decide +kernel
theorem ck5 : tailC 5 t5.S0 t5.S0 = true := by decide +kernel
theorem ck6 : doneC 6 t6.S0 = true := by decide +kernel

end

end ProverX64V3Clmul.Whir.LanesDot
