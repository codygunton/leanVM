module

public import ProverX64V3Clmul.Whir.BasisTerms.Cuts
public import ProverX64V3Clmul.Whir.ChunkWalk.Memset
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Stage
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Whir.BasisTermsClosure02
public meta import ProverX64V3Clmul.Whir.BasisTerms.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Whir.BasisTermsClosure02

/-!
# `Terms::lift`'s blocks: the code between the cuts

The walks (`w…`), the ghosts that each edge sets (`σ…`), and what the kernel checks of them: the edges (`e…`), the calls of `memset` (`c…`), and that the words of the
products, of their sums, of the reductions and of the stores are the kernels' forms. `σXY` and `eXY` are those of the edge from the cut `cX` to the cut `cY`.
-/

namespace ProverX64V3Clmul.Whir.BasisTerms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.ChunkWalk ProverX64V3Clmul.Whir.Kernels
open ProverX64V3Clmul.Whir.BasisTermsClosure02
open ProverX64V3Clmul.KeccakGkr.RowsSums (mkσG)

set_option Elab.async false

@[expose] public section

sym_walk_shared wE := run code (jumpTable code) cuts cE.i cE.S
sym_walk_shared wR := run code (jumpTable code) cuts (cR 42).i (cR 42).S
sym_walk_shared wC := run code (jumpTable code) cuts cC.i cC.S
sym_walk_shared wT := run code (jumpTable code) cuts cT.i cT.S
sym_walk_shared wF := run code (jumpTable code) cuts cF.i cF.S
sym_walk_shared wG := run code (jumpTable code) cuts cG.i cG.S
sym_walk_shared wP := run code (jumpTable code) cuts cP.i cP.S
sym_walk_shared wA := run code (jumpTable code) cuts cA.i cA.S
sym_walk_shared wJ := run code (jumpTable code) cuts cJ.i cJ.S
sym_walk_shared wM := run code (jumpTable code) cuts cM.i cM.S
sym_walk_shared wK := run code (jumpTable code) cuts cK.i cK.S
sym_walk_shared wV := run code (jumpTable code) cuts cV.i cV.S
sym_walk_shared wO := run code (jumpTable code) cuts cO.i cO.S
sym_walk_shared wW := run code (jumpTable code) cuts cW.i cW.S
sym_walk_shared wY := run code (jumpTable code) cuts cY.i cY.S
sym_walk_shared wB := run code (jumpTable code) cuts cB.i cB.S
sym_walk_shared wS := run code (jumpTable code) cuts cS.i cS.S
sym_walk_shared wSQ := run code (jumpTable code) cuts (cSQ false).i (cSQ false).S
sym_walk_shared wSR := run code (jumpTable code) cuts (cSQ true).i (cSQ true).S
sym_walk_shared wSC := run code (jumpTable code) cuts cSC.i cSC.S
sym_walk_shared wC0 := run code (jumpTable code) cuts cC0.i cC0.S
sym_walk_shared wC1 := run code (jumpTable code) cuts cC1.i cC1.S
sym_walk_shared wC2 := run code (jumpTable code) cuts cC2.i cC2.S
sym_walk_shared wC3 := run code (jumpTable code) cuts cC3.i cC3.S
sym_walk_shared wC5 := run code (jumpTable code) cuts cC5.i cC5.S
sym_walk_shared wBk := run code (jumpTable code) cuts cBk.i cBk.S
sym_walk_shared wG4 := run code (jumpTable code) cuts cG4.i cG4.S
sym_walk_shared wG5 := run code (jumpTable code) cuts cG5.i cG5.S
sym_walk_shared wF7 := run code (jumpTable code) cuts cF7.i cF7.S
sym_walk_shared wc63 := run code (jumpTable code) cuts c63.i c63.S
sym_walk_shared wc69 := run code (jumpTable code) cuts c69.i c69.S
sym_walk_shared wc72 := run code (jumpTable code) cuts c72.i c72.S
sym_walk_shared wC4 := run code (jumpTable code) cuts cC4.i cC4.S
sym_walk_shared wc91 := run code (jumpTable code) cuts c91.i c91.S
sym_walk_shared wc74 := run code (jumpTable code) cuts c74.i c74.S
sym_walk_shared wc19 := run code (jumpTable code) cuts c19.i c19.S
sym_walk_shared wZ := run code (jumpTable code) cuts cZ.i cZ.S
sym_walk_shared wN := run code (jumpTable code) cuts cN.i cN.S
sym_walk_shared wX := run code (jumpTable code) cuts cX.i cX.S
sym_walk_shared wL := run code (jumpTable code) cuts cL.i cL.S

/-! ## The ghosts that the edges set -/

/-- The ghosts of `B` that a leaf's registers, vectors and words give, `B`'s regions found in `A` by their bases. -/
def mkS (A B : Cut2) (S : SState) : List (Nat × Sym) :=
  mkσG 43 { B with words := B.words.filterMap fun w ↦ ((B.rs[w.r]?).bind fun p ↦ A.rs.findIdx? fun q ↦ q.1 == p.1).map fun r ↦ { w with r } } S

def σER : List (Nat × Sym) := [(49, .bin .sub .W64 (.ptr 0 0) (.lit 6064))]
def σRH : List (Nat × Sym) := [(50, .var 4), (51, x3 (mul (.var 4) 8)), (52, .un .neg .W64 (x3 (mul (.var 4) 8)))]
def σCT : List (Nat × Sym) :=
  [(54, add (.var 23) (shl (x3 (.bin .mul .W64 (.var 24) (.var 50))) 3)), (55, .lit 0),
    (43, .ite (.not (.cmp .ult .W64 (.bin .sub .W64 (.var 25) (.bin .mul .W64 (.var 24) (.var 50))) (.var 24))) (.var 24) (.bin .sub .W64 (.var 25) (.bin .mul .W64 (.var 24) (.var 50)))),
    (53, add (.var 23) (shl (x3 (.bin .mul .W64 (.var 24) (.var 50))) 3)),
    (56, add (add (.var 23) (shl (x3 (.bin .mul .W64 (.var 24) (.var 50))) 3)) (shl (x3 (.bin .shr .W64 (.ite (.not (.cmp .ult .W64 (.bin .sub .W64 (.var 25) (.bin .mul .W64 (.var 24) (.var 50))) (.var 24))) (.var 24) (.bin .sub .W64 (.var 25) (.bin .mul .W64 (.var 24) (.var 50)))) (.lit 3))) 6))]
def σTF : List (Nat × Sym) :=
  [(57, .lit 0), (58, add (.lit (2 ^ 64 - 24)) (add (.var 38) (.bin .mul .W64 (.var 37) (.var 51)))), (59, add (.var 36) (.lit 184)),
    (44, add (.lit 24) (add (.var 38) (.bin .mul .W64 (.var 37) (.var 51))))]
def σFT : List (Nat × Sym) := [(54, add (.var 54) (.lit 192)), (55, add (.var 55) (.lit 1))]
def σFG : List (Nat × Sym) := [(45, add (.var 58) (.lit 24)), (46, add (add (.var 36) (.lit 56)) (mul (.var 57) 120))]
def σGF : List (Nat × Sym) := [(57, add (.var 57) (.lit 1)), (58, add (.var 58) (.lit 24)), (59, add (.var 59) (.lit 120)), (44, add (.var 44) (.lit 24))]
def σGP : List (Nat × Sym) := [(62, add (.load 14 0 8) (shl (x3 (.var 55)) 6)), (47, add (.var 58) (.lit 24))]
noncomputable def σPA : List (Nat × Sym) := mkS cP cA wP.S1
def σAJ : List (Nat × Sym) := [(45, .var 44), (46, add (.var 59) (.lit (2 ^ 64 - 8))), (63, add (.var 37) (.un .not .W64 (.var 57)))]
def σJM : List (Nat × Sym) := [(62, add (.load 14 0 8) (shl (x3 (.var 55)) 6))]
noncomputable def σMK : List (Nat × Sym) := mkS cM cK wM.S1
def σKJ : List (Nat × Sym) :=
  [(45, add (.var 44) (.lit 24)), (46, add (.var 59) (.lit 112)), (63, .bin .sub .W64 (.var 63) (.lit 1)), (59, add (.lit 120) (.var 59)),
    (44, add (.lit 24) (.var 44))]
noncomputable def σVO : List (Nat × Sym) := mkS cV cO wV.S0
def σOT : List (Nat × Sym) := [(54, add (.var 54) (.lit 192)), (55, add (.var 55) (.lit 1))]
def σWY : List (Nat × Sym) :=
  [(65, add (.var 40) (.lit 8)), (66, add (.var 40) (.lit 32)), (67, add (.var 40) (.lit 56)), (68, add (.var 40) (.lit 112)),
    (69, add (.var 40) (.lit 160)), (63, .var 40), (64, add (.var 40) (mul (.var 41) 176)), (134, add (.lit 160) (.var 53))]
def σYB : List (Nat × Sym) :=
  [(76, .load 17 0 8),
    (79, .ite (.not (.cmp .ult .W64 (add (.load 17 0 8) (.load 17 8 8)) (.bin .mul .W64 (.lit 1024) (add (.var 50) (.lit 1))))) (.bin .mul .W64 (.lit 1024) (add (.var 50) (.lit 1))) (add (.load 17 0 8) (.load 17 8 8))),
    (78, .ite (.and (.not (.cmp .ult .W64 (.load 17 0 8) (.bin .mul .W64 (.lit 1024) (.var 50)))) (.not (.cmp .eq .W64 (.load 17 0 8) (.bin .mul .W64 (.lit 1024) (.var 50))))) (.load 17 0 8) (.bin .mul .W64 (.lit 1024) (.var 50)))]
def σBS : List (Nat × Sym) :=
  [(84, .lit 0),
    (83, .bin .sub .W64 (.bin .sub .W64 (.var 79) (.bin .mul .W64 (.lit 1024) (.var 50))) (.bin .sub .W64 (.var 78) (.bin .mul .W64 (.lit 1024) (.var 50)))),
    (71, .load 13 8 8), (80, .bin .sub .W64 (.var 78) (.var 76)),
    (81, add (.var 53) (mul (x3 (.bin .sub .W64 (.var 78) (.bin .mul .W64 (.lit 1024) (.var 50)))) 8)),
    (82, add (.var 134) (add (.bin .mul .W64 (.lit 1024) (.var 52)) (mul (x3 (.ite (.and (.not (.cmp .ult .W64 (.var 76) (.bin .mul .W64 (.lit 1024) (.var 50)))) (.not (.cmp .eq .W64 (.var 76) (.bin .mul .W64 (.lit 1024) (.var 50))))) (.var 76) (.bin .mul .W64 (.lit 1024) (.var 50)))) 8))),
    (73, .load 14 8 8), (70, .load 13 0 8), (72, .load 14 0 8), (132, .load 15 8 8), (133, .load 16 8 8), (74, .load 15 0 8), (75, .load 16 0 8)]
def σSD0 : List (Nat × Sym) := [(47, add (.var 84) (.var 80))]
def σSD1 : List (Nat × Sym) := [(47, add (.var 84) (.var 80))]
def σSRC : List (Nat × Sym) := [(45, add (.var 72) (mul (x3 (.var 60)) 8)), (48, .var 60), (49, .var 61)]
def σSC0 : List (Nat × Sym) :=
  [(88, .load 13 8 8), (87, .load 13 0 8),
    (85, .ite (.not (.cmp .ult .W64 (.bin .sub .W64 (.var 83) (.var 84)) (.bin .sub .W64 (.var 71) (.var 49)))) (.bin .sub .W64 (.var 71) (.var 49)) (.bin .sub .W64 (.var 83) (.var 84))),
    (86, add (.var 84) (.ite (.not (.cmp .ult .W64 (.bin .sub .W64 (.var 83) (.var 84)) (.bin .sub .W64 (.var 71) (.var 49)))) (.bin .sub .W64 (.var 71) (.var 49)) (.bin .sub .W64 (.var 83) (.var 84)))),
    (89, .load 13 16 8)]
def σC5B : List (Nat × Sym) :=
  [(93, add (.var 82) (mul (x3 (.var 84)) 8)), (94, .lit 0), (95, .var 85), (90, .bin .shr .W64 (add (.var 85) (.lit 63)) (.lit 6)),
    (91, add (.var 81) (mul (x3 (.var 84)) 8)), (92, add (.var 70) (mul (x3 (.var 49)) 8))]
def σBG : List (Nat × Sym) :=
  [(107, add (.var 92) (x3 (shl (.var 94) 9))), (111, .ptr 13 1968),
    (101, .ite (.not (.cmp .ult .W64 (add (.var 95) (.ite (.cmp .ult .W64 (.var 95) (.lit 1)) (.lit 1) (.lit 0))) (.lit 64))) (.lit 64) (add (.var 95) (.ite (.cmp .ult .W64 (.var 95) (.lit 1)) (.lit 1) (.lit 0)))),
    (102, shl (.var 94) 6),
    (103, .bin .mulhi .W64 (.lit (2 ^ 64 - 6148914691236517205)) (.bin .sub .W64 (.lit 1512) (x3 (.un .trunc .W32 (mul (.ite (.cmp .ult .W64 (.bin .sub .W64 (.var 85) (shl (.var 94) 6)) (.lit 64)) (.bin .sub .W64 (.var 85) (shl (.var 94) 6)) (.lit 64)) 8))))),
    (104, x3 (.un .trunc .W32 (mul (.ite (.cmp .ult .W64 (.bin .sub .W64 (.var 85) (shl (.var 94) 6)) (.lit 64)) (.bin .sub .W64 (.var 85) (shl (.var 94) 6)) (.lit 64)) 8))),
    (106, add (.var 92) (x3 (shl (.var 94) 9))),
    (109, .ite (.not (.cmp .ult .W64 (.bin .sub .W64 (.lit 64) (.bin .and .W32 (.un .trunc .W32 (.ite (.cmp .ult .W64 (.var 95) (.lit 64)) (.var 95) (.lit 64))) (.lit 120))) (.bin .and .W32 (.ite (.cmp .ult .W64 (.var 95) (.lit 64)) (.var 95) (.lit 64)) (.lit 7)))) (.bin .and .W32 (.ite (.cmp .ult .W64 (.var 95) (.lit 64)) (.var 95) (.lit 64)) (.lit 7)) (.bin .sub .W64 (.lit 64) (.bin .and .W32 (.un .trunc .W32 (.ite (.cmp .ult .W64 (.var 95) (.lit 64)) (.var 95) (.lit 64))) (.lit 120)))),
    (105, add (add (.var 92) (x3 (shl (.var 94) 9))) (.bin .shl .W32 (x3 (.bin .shr .W32 (.un .trunc .W32 (.ite (.cmp .ult .W64 (.bin .sub .W64 (.var 85) (shl (.var 94) 6)) (.lit 64)) (.bin .sub .W64 (.var 85) (shl (.var 94) 6)) (.lit 64))) (.lit 2))) (.lit 5))),
    (108, .lit 0), (135, .ite (.cmp .ult .W64 (.var 95) (.lit 64)) (.var 95) (.lit 64)),
    (96, .ite (.cmp .ult .W64 (.bin .sub .W64 (.var 85) (shl (.var 94) 6)) (.lit 64)) (.bin .sub .W64 (.var 85) (shl (.var 94) 6)) (.lit 64)),
    (110, x3 (shl (.var 94) 9)), (97, .bin .sub .W64 (.var 85) (shl (.var 94) 6))]
noncomputable def σG45 : List (Nat × Sym) := mkS cG4 cG5 wG4.S1
def σG5G : List (Nat × Sym) := [(111, add (.var 111) (.lit 96)), (107, add (.lit 96) (.var 107)), (108, add (.var 108) (.lit 96))]
def σF63 : List (Nat × Sym) :=
  [(122, .ptr 13 1968), (123, .ptr 13 5040), (124, .ptr 13 1448), (118, add (.var 91) (.var 110)), (112, .lit 0),
    (117, add (mul (x3 (.bin .shr .W64 (.var 103) (.lit 4))) 8) (.lit 24)), (113, .ptr 13 2008), (114, .ptr 13 5056),
    (116, add (.lit 3496) (add (.ptr 13 8) (.var 104))), (115, .bin .and .W32 (.un .trunc .W32 (.var 101)) (.lit 126))]
def σB6363 : List (Nat × Sym) :=
  [(122, add (.var 122) (.lit 48)), (123, add (.var 123) (.lit 32)), (124, add (.var 124) (.lit 16)), (112, add (.lit 2) (.var 112)),
    (113, add (.lit 48) (.var 113)), (114, add (.lit 32) (.var 114))]
def σB6369 : List (Nat × Sym) :=
  [(122, .ptr 13 3504), (123, .ptr 13 5040), (124, .ptr 13 1448), (119, .lit 0), (120, .ptr 13 5055), (121, .ptr 13 3520),
    (125, .bin .shr .W32 (.var 135) (.lit 3))]
def σB6969 : List (Nat × Sym) :=
  [(122, add (.var 122) (.lit 24)), (123, add (.var 123) (.lit 16)), (124, add (.var 124) (.lit 8)), (119, add (.var 119) (.lit 1)),
    (120, add (.lit 16) (.var 120)), (121, add (.lit 24) (.var 121))]
def σB6991 : List (Nat × Sym) := [(130, .bin .and .W32 (.var 96) (.lit 7)), (131, .bin .and .W32 (.un .trunc .W32 (.var 96)) (.lit 120))]
def σC491 : List (Nat × Sym) := [(130, .bin .and .W32 (.var 96) (.lit 7)), (131, .bin .and .W32 (.un .trunc .W32 (.var 96)) (.lit 56))]
def σB9174 : List (Nat × Sym) := [(129, .ptr 13 3504), (128, add (.var 93) (.lit (2 ^ 64 - 160))), (126, .lit 0), (127, x3 (shl (.var 125) 6))]
def σB7474 : List (Nat × Sym) := [(129, add (.var 129) (.lit 192)), (128, add (.var 128) (.lit 192)), (126, add (.lit 192) (.var 126))]
def σB19B : List (Nat × Sym) := [(93, add (.lit 1536) (.var 93)), (94, add (.var 94) (.lit 1)), (95, add (.lit (2 ^ 64 - 64)) (.var 95))]
def σB19S : List (Nat × Sym) := [(84, .var 86)]
def σZY : List (Nat × Sym) :=
  [(65, add (add (.var 63) (.lit 176)) (.lit 8)), (66, add (add (.var 63) (.lit 176)) (.lit 32)), (67, add (add (.var 63) (.lit 176)) (.lit 56)),
    (68, add (add (.var 63) (.lit 176)) (.lit 112)), (69, add (add (.var 63) (.lit 176)) (.lit 160)), (63, add (.lit 176) (.var 63))]
def σNH : List (Nat × Sym) := [(50, add (.var 50) (.lit 1)), (51, add (.lit 24) (.var 51)), (52, add (.lit (2 ^ 64 - 24)) (.var 52))]
def σXX : List (Nat × Sym) := [(48, .ptr 13 6064)]

end

public section

/-! ## The edges -/

theorem eER : edgeS L [] [] σER cE (cR 49) wE.S0 = true := by decide +kernel
theorem eRH : edgeS L [] [(42, allN)] σRH (cR 42) cH wR.S1 = true := by decide +kernel
theorem eRX : edgeS L [] [(42, allN)] [] (cR 42) cX wR.S0 = true := by decide +kernel
theorem eCT : edgeS L [] loc σCT cC cT wC.S1 = true := by decide +kernel
theorem eTF : edgeS L [] loc σTF cT cF wT.S2 = true := by decide +kernel
theorem eFT : edgeS L [] (loc ++ [(54, 192)]) σFT cF cT wF.S1 = true := by decide +kernel
theorem eFW : edgeS L [] (loc ++ [(54, 192)]) [] cF cW wF.S0 = true := by decide +kernel
theorem eFG : edgeS L [] loc σFG cF cG wF.S2 = true := by decide +kernel
theorem eGF : edgeS L [(45, 24), (46, 16)] loc σGF cG cF wG.S2 = true := by decide +kernel
theorem eGP : edgeS L [(45, 24), (46, 16)] loc σGP cG cP wG.S0 = true := by decide +kernel
theorem ePA : edgeS L [(45, 24), (46, 16), (62, 192)] loc σPA cP cA wP.S1 = true := by decide +kernel
theorem eAJ : edgeS L [] loc σAJ cA cJ wA.S0 = true := by decide +kernel
theorem eAV : edgeS L [] loc [] cA cV wA.S1 = true := by decide +kernel
theorem eJK : edgeS L [(45, 24), (46, 16)] loc [] cJ cK wJ.S2 = true := by decide +kernel
theorem eJM : edgeS L [(45, 24), (46, 16)] loc σJM cJ cM wJ.S0 = true := by decide +kernel
theorem eMK : edgeS L [(45, 24), (46, 16), (62, 192)] loc σMK cM cK wM.S1 = true := by decide +kernel
theorem eKV : edgeS L [] loc [] cK cV wK.S0 = true := by decide +kernel
theorem eKJ : edgeS L [] loc σKJ cK cJ wK.S0 = true := by decide +kernel
theorem eVO : edgeS L [] loc σVO cV cO wV.S0 = true := by decide +kernel
theorem eOT : edgeS L [] (loc ++ [(54, 192)]) σOT cO cT wO.S1 = true := by decide +kernel
theorem eOW : edgeS L [] (loc ++ [(54, 192)]) [] cO cW wO.S0 = true := by decide +kernel
theorem eWN : edgeS L [] loc [] cW cN wW.S0 = true := by decide +kernel
theorem eWY : edgeS L [] loc σWY cW cY wW.S1 = true := by decide +kernel
theorem eYZ : edgeS L entryX loc [] cY cZ wY.S0 = true := by decide +kernel
theorem eYB : edgeS L entryX loc σYB cY cB wY.S0 = true := by decide +kernel
theorem eBS : edgeS L entryX loc σBS cB cS wB.S4 = true := by decide +kernel
theorem eSD0 : edgeS L [] loc σSD0 cS (cSD false) wS.S1 = true := by decide +kernel
theorem eSD1 : edgeS L [] loc σSD1 cS (cSD true) wS.S0 = true := by decide +kernel
theorem eSQR : edgeS L [] loc [] (cSQ false) (cSQ true) wSQ.S0 = true := by decide +kernel
theorem eSRC : edgeS L [] loc σSRC (cSQ true) cSC wSR.S0 = true := by decide +kernel
theorem eSC0 : edgeS L [(45, 24)] loc σSC0 cSC cC0 wSC.S4 = true := by decide +kernel
theorem eC35 : edgeS L [] loc [] cC3 cC5 wC3.S0 = true := by decide +kernel
theorem eC5B : edgeS L [] [(42, 1960)] σC5B cC5 cBk wC5.S1 = true := by decide +kernel
theorem eBG : edgeS L [] loc σBG cBk cG4 wBk.S1 = true := by decide +kernel
theorem eG45 : edgeS L [(107, 96)] (loc ++ [(111, 96)]) σG45 cG4 cG5 wG4.S1 = true := by decide +kernel
theorem eG5G : edgeS L [(107, 96)] (loc ++ [(111, 96)]) σG5G cG5 cG4 wG5.S0 = true := by decide +kernel
theorem eG57 : edgeS L [(107, 96)] (loc ++ [(111, 96)]) [] cG5 cF7 wG5.S0 = true := by decide +kernel
theorem eF63 : edgeS L [] loc σF63 cF7 c63 wF7.S0 = true := by decide +kernel
theorem eB6363 : edgeS L [] (loc ++ [(122, 48), (123, 32), (124, 16)]) σB6363 c63 c63 wc63.S0 = true := by decide +kernel
theorem eB6369 : edgeS L [] (loc ++ [(122, 48), (123, 32), (124, 16)]) σB6369 c63 c69 wc63.S3 = true := by decide +kernel
theorem eB6969 : edgeS L [(74, 99456), (75, 49728)] (loc ++ [(123, 16), (124, 8), (122, 24)]) σB6969 c69 c69 wc69.S0 = true := by decide +kernel
theorem eB6972 : edgeS L [(74, 99456), (75, 49728)] (loc ++ [(123, 16), (124, 8), (122, 24)]) [] c69 c72 wc69.S1 = true := by decide +kernel
theorem eB6991 : edgeS L [(74, 99456), (75, 49728)] (loc ++ [(123, 16), (124, 8), (122, 24)]) σB6991 c69 c91 wc69.S2 = true := by decide +kernel
theorem eC491 : edgeS L [] loc σC491 cC4 c91 wC4.S0 = true := by decide +kernel
theorem eB9174 : edgeS L [] loc σB9174 c91 c74 wc91.S0 = true := by decide +kernel
theorem eB7474 : edgeS L [] (loc ++ [(129, 192), (128, 192)]) σB7474 c74 c74 wc74.S0 = true := by decide +kernel
theorem eB7419 : edgeS L [] (loc ++ [(129, 192), (128, 192)]) [] c74 c19 wc74.S0 = true := by decide +kernel
theorem eB19B : edgeS L [] loc σB19B c19 cBk wc19.S1 = true := by decide +kernel
theorem eB19S : edgeS L [] loc σB19S c19 cS wc19.S0 = true := by decide +kernel
theorem eB19Z : edgeS L [] loc [] c19 cZ wc19.S0 = true := by decide +kernel
theorem eZN : edgeS L [] loc [] cZ cN wZ.S0 = true := by decide +kernel
theorem eZY : edgeS L [] loc σZY cZ cY wZ.S0 = true := by decide +kernel
theorem eNH : edgeS L [] loc σNH cN cH wN.S0 = true := by decide +kernel
theorem eNX : edgeS L [] loc [] cN cX wN.S0 = true := by decide +kernel
theorem eXX : edgeS L [] [(42, allN)] σXX cX cX' wX.S0 = true := by decide +kernel

/-- **The return.** -/
theorem eX : leaveOk L cL wL.S0 (.var 16) = true := by decide +kernel

/-- The edges to a live pattern from the other leaves: a weight is live by its first limb, its second or its third. -/
theorem eGP1 : edgeS L [(45, 24), (46, 16)] loc σGP cG cP wG.S1 = true := by decide +kernel
theorem eGP2 : edgeS L [(45, 24), (46, 16)] loc σGP cG cP wG.S2 = true := by decide +kernel
theorem eJM1 : edgeS L [(45, 24), (46, 16)] loc σJM cJ cM wJ.S1 = true := by decide +kernel
theorem eJM2 : edgeS L [(45, 24), (46, 16)] loc σJM cJ cM wJ.S2 = true := by decide +kernel

/-! ## The calls -/

theorem cC01 : memsetOkO L [] 42 locN cC0 cC1 wC0.S0 = true := by decide +kernel
theorem cC12 : memsetOkO L [] 42 locN cC1 cC2 wC1.S0 = true := by decide +kernel
theorem cC23 : memsetOkO L [] 42 locN cC2 cC3 wC2.S0 = true := by decide +kernel

theorem cC724 : memsetOkO L [] 42 locN c72 cC4 wc72.S0 = true := by decide +kernel

/-! ## The patterns' words -/

/-- Limb `l` of the pattern's weight, and of entry `e` of the eight of its table. -/
@[expose] def gW (l : Nat) : Sym := .load 13 (8 * l) 8
@[expose] def tW (e l : Nat) : Sym := .load 15 (96 * (e / 4) + 32 * l + 8 * (e % 4)) 8

/-- **The words of the first product, and of a later one in the sums.** -/
theorem netP : ∀ e < 8, ∀ l < 3, acEq 3 (sv σPA (100 + 6 * e + 2 * l)) (net l cl (tW e) gW) = true ∧
    acEq 3 (sv σPA (100 + 6 * e + 2 * l + 1)) (net l ch (tW e) gW) = true := by decide +kernel
theorem netM : ∀ e < 8, ∀ l < 3, acEq 3 (sv σMK (100 + 6 * e + 2 * l)) (xo (uS e l 0) (net l cl (tW e) gW)) = true ∧
    acEq 3 (sv σMK (100 + 6 * e + 2 * l + 1)) (xo (uS e l 1) (net l ch (tW e) gW)) = true := by decide +kernel

/-- **The sums are reduced.** -/
theorem outV0 : ∀ e < 8, ∀ l < 3, acEq 3 (xo (.var 99) (sv σVO (200 + 3 * e + l)))
    (outV (sh4 ((List.range 4).map fun j ↦ uS (e / 4 * 4 + j) l 1) (e % 4)) (uS e l 0) (uS e l 1) (.var 99)) = true := by decide +kernel

theorem storeO0 : stored wO.S0 14 192 (fun j ↦ oS (j / 3) (j % 3)) = true := by decide +kernel
theorem storeO : stored wO.S1 14 192 (fun j ↦ oS (j / 3) (j % 3)) = true := by decide +kernel
theorem storeF : stored wF.S0 14 192 (fun _ ↦ .lit 0) = true := by decide +kernel
theorem storeF1 : stored wF.S1 14 192 (fun _ ↦ .lit 0) = true := by decide +kernel

/-- **The products and the reduction leave the other ghosts.** -/
theorem keepPA : ∀ j < 100, sv σPA j = .var j := by decide +kernel
theorem keepMK : ∀ j < 100, sv σMK j = .var j := by decide +kernel
theorem keepVO : ∀ j < 100, sv σVO j = .var j := by decide +kernel
theorem keepG45 : ∀ j < 200, sv σG45 j = .var j := by decide +kernel

end

end ProverX64V3Clmul.Whir.BasisTerms
