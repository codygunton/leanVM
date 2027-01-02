module

public import ProverX64V3Clmul.Whir.AdjacentDots.Walks
public import ProverX64V3Clmul.Whir.AdjacentDots.Terms
import all ProverX64V3Clmul.Whir.AdjacentDots.Walks
import ProverAsm.Heavy

/-!
# `whir::adjacent_dots`: the edges between its cuts, and the terms of its words (x86-64)

`g…` is the next cut's ghosts and `k…` the check of the edge. `blockTabs` computes the terms of a block's code once and compares the last ones with the sums'.
-/

namespace ProverX64V3Clmul.Whir.AdjacentDots

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.FieldE
open ProverX64V3Clmul.KeccakGkr.RowsSums (edgeC mkσG Tab)
open ProverX64V3Clmul.Whir.Slots (tabOf tabN tabsC)
open ProverAsm.Commit.X64.RunLayers (learnOk)

set_option Elab.async false

public section

@[expose] section

noncomputable def gE_664 : List (Nat × Sym) := mkσG 44 c664 wE.S0
noncomputable def gE_39 : List (Nat × Sym) := mkσG 44 c39 wE.S1
/-- The elements of a block: at the offset that R14 holds. -/
noncomputable def g39 : List (Nat × Sym) :=
  (210, ad (.var 4) ((w39.S0.reg .r14).getD (.lit 0))) :: (211, ad (.var 2) ((w39.S0.reg .r14).getD (.lit 0))) :: mkσG 196 b67' w39.S0
noncomputable def g628_39 : List (Nat × Sym) := mkσG 196 c39 w628.S0
noncomputable def g628_664 : List (Nat × Sym) := mkσG 196 c664 w628.S1
noncomputable def g664_757 : List (Nat × Sym) := mkσG 196 c757 w664.S0
/-- The elements of the first pair past the blocks: RAX and RCX point at their sixth words. -/
noncomputable def g664_688 : List (Nat × Sym) :=
  (210, ad ((w664.S1.reg .rax).getD (.lit 0)) (.lit (2 ^ 64 - 40))) :: (211, ad ((w664.S1.reg .rcx).getD (.lit 0)) (.lit (2 ^ 64 - 40))) :: mkσG 47 c688' w664.S1
noncomputable def g688_688 : List (Nat × Sym) :=
  (210, ad (.var 210) (.lit 48)) :: (211, ad (.var 211) (.lit 48)) :: mkσG 184 c688' w688.S0
noncomputable def g688_757 : List (Nat × Sym) := mkσG 184 c757 w688.S1

noncomputable def g106 : List (Nat × Sym) := mkσG 220 b106 w67.S0
noncomputable def g145 : List (Nat × Sym) := mkσG 220 b145 w106.S0
noncomputable def g184 : List (Nat × Sym) := mkσG 220 b184 w145.S0
noncomputable def g223 : List (Nat × Sym) := mkσG 220 b223 w184.S0
noncomputable def g285 : List (Nat × Sym) := mkσG 220 b285 w223.S0
noncomputable def g346 : List (Nat × Sym) := mkσG 220 b346 w285.S0
noncomputable def g409 : List (Nat × Sym) := mkσG 220 b409 w346.S0
noncomputable def g472 : List (Nat × Sym) := mkσG 220 b472 w409.S0
noncomputable def g628 : List (Nat × Sym) := mkσG 220 b628 w472.S0

/-- The edges of a block's code, each with the next cut's own ghosts. -/
noncomputable def blockSteps : List (List (Nat × Sym) × List Nat) := [
    (g106, List.range' 220 25), (g145, List.range' 220 37), (g184, List.range' 220 49), (g223, List.range' 220 65), (g285, List.range' 220 77),
    (g346, List.range' 220 89), (g409, List.range' 220 105), (g472, List.range' 220 121), (g628, List.range' 220 12)]

/-- The ghosts of the sums' words at a block's end. -/
def gaEnd (i : Nat) : Nat := [223, 228, 230, 231, 225, 222, 220, 229, 221, 227, 224, 226].getD i 0

/-- The terms of the tail's sums after a pair, and of the sums with them. -/
noncomputable def tailT : Tab := tabOf 108 g688_688 (List.range' 184 12) []
noncomputable def lastT : Tab := tabOf 108 g688_757 (List.range' 196 12) []

end

/-- **The sums' words at a block's end are those of eight pairs more.** -/
theorem blockTabs : tabsC 108 (endC gaEnd fun i ↦ pairsT 16 96 i 8) blockSteps [] = true := by decide +kernel

theorem tailTab : endC (184 + ·) (fun i ↦ pairsT 2 84 i 1) tailT = true := by decide +kernel

theorem lastTab : endC (196 + ·) (fun i ↦ ProverX64V3Clmul.KeccakGkr.RowsSums.addT [(0, .v (96 + i))] (pairsT 2 84 i 1)) lastT = true := by decide +kernel

theorem learn67 : learnOk b67' blockW = true := by heavy_decide
theorem learn688 : learnOk c688' pairW = true := by heavy_decide

theorem kE_664 : edgeC gE_664 entry c664 3 wE.S0 dirtyF dirtyF [] = true := by decide +kernel
theorem kE_39 : edgeC gE_39 entry c39 3 wE.S1 dirtyF dirtyF [] = true := by decide +kernel
theorem k39 : edgeC g39 c39 b67' 3 w39.S0 dirtyF dirtyF b67'.aliases = true := by decide +kernel
theorem k106 : edgeC g106 b67 b106 5 w67.S0 dirtyF dirtyF [] = true := by decide +kernel
theorem k145 : edgeC g145 b106 b145 5 w106.S0 dirtyF dirtyF [] = true := by decide +kernel
theorem k184 : edgeC g184 b145 b184 5 w145.S0 dirtyF dirtyF [] = true := by decide +kernel
theorem k223 : edgeC g223 b184 b223 5 w184.S0 dirtyF dirtyF [] = true := by decide +kernel
theorem k285 : edgeC g285 b223 b285 5 w223.S0 dirtyF dirtyF [] = true := by decide +kernel
theorem k346 : edgeC g346 b285 b346 5 w285.S0 dirtyF dirtyF [] = true := by decide +kernel
theorem k409 : edgeC g409 b346 b409 5 w346.S0 dirtyF dirtyF [] = true := by decide +kernel
theorem k472 : edgeC g472 b409 b472 5 w409.S0 dirtyF dirtyF [] = true := by decide +kernel
theorem k628 : edgeC g628 b472 b628 5 w472.S0 dirtyF dirtyF [] = true := by decide +kernel
theorem k628_39 : edgeC g628_39 b628 c39 3 w628.S0 dirtyF dirtyF [] = true := by decide +kernel
theorem k628_664 : edgeC g628_664 b628 c664 3 w628.S1 dirtyF dirtyF [] = true := by decide +kernel
theorem k664_757 : edgeC g664_757 c664 c757 3 w664.S0 dirtyF dirtyF [] = true := by decide +kernel
theorem k664_688 : edgeC g664_688 c664 c688' 3 w664.S1 dirtyF dirtyF c688'.aliases = true := by decide +kernel
theorem k688_688 : edgeC g688_688 c688 c688' 3 w688.S0 dirtyF dirtyF c688'.aliases = true := by decide +kernel
theorem k688_757 : edgeC g688_757 c688 c757 3 w688.S1 dirtyF dirtyF [] = true := by decide +kernel
theorem kX : exitOk fsz c757.toCut w757.S0 (.var 16) dirtyO = true := by decide +kernel

end

end ProverX64V3Clmul.Whir.AdjacentDots
