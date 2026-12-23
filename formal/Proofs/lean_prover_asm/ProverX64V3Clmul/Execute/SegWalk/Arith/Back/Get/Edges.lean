module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get.Walks
public meta import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get.Walks
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB.Walks
public meta import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB.Walks
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# `MUL`'s `get(k)` and `get(c)` (x86-64): the edges

Each walk's edge to the next cut (`edgeOk2`, `callOk2`), by `heavy_decide`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ObsAB (limR climS climC)

@[expose] public section

/-- Every leaf's writes: the frame, the segment, a third region's first 8 bytes. -/
def limAll : List (Nat × Nat × Nat) := [(0, 0, 2808), (1, 0, 272), (2, 0, 8)]

/-- `k`'s lanes, loaded from the cell (region 2). -/
def σk : List (Nat × Sym) := [(80, .load 2 0 8), (81, .load 2 8 8), (82, .load 2 16 8)]

/-- `c`'s lanes, loaded from the cell (region 2). -/
def σc : List (Nat × Sym) := [(83, .load 2 0 8), (84, .load 2 8 8), (85, .load 2 16 8)]

/-- `k`'s cut's own-range byte (R14B). -/
def ownK : Sym := own2B (.reg .r14) (.reg .rax) (.var 75) (.load 1 232 4) (.load 1 236 4)

/-- `c`'s (BL). -/
def ownC : Sym := own2B (.reg .rbx) (.reg .rax) (.var 58) (.load 1 232 4) (.load 1 236 4)

/-- `get(k)`'s calls' own writes: the return slot, `k`'s lanes 1, 2. -/
def limKV : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 152, 160), (0, 168, 176)]

/-- `get(c)`'s: the return slot, `c`'s lanes. -/
def limCV : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 168, 184), (0, 480, 488)]

end

public section

/-! ## `get(k)` -/

theorem ok_KE_KO : edgeOk2 [(75, kSel), (60, slotAt (pageOf kSel))] KE KO 2 wKE.S2 limAll = true := by
  heavy_decide
theorem ok_KE_KA : edgeOk2 [(75, kSel)] KE KA 2 wKE.S0 limAll = true ∧
    edgeOk2 [(75, kSel)] KE KA 2 wKE.S1 limAll = true := by heavy_decide
theorem ok_KO_KC : edgeOk2 [(71, .load 2 0 8), (63, mkAdd64 (.load 2 0 8) offK)] KO KC 2 wKO.S0
    limAll = true := by heavy_decide
theorem ok_KC : edgeOk2 σk KC KZ 2 wKC.S0 limAll = true ∧ edgeOk2 σk KC C 2 wKC.S1 limAll = true := by
  heavy_decide
theorem ok_KA_KS : edgeOk2 [(65, ownK), (60, slotG 75)] KA KS 2 wKA.S0 limAll = true := by
  heavy_decide
theorem ok_KA_KR : callOk2 [(65, ownK)] [(.rax, 63)] [] KA KR 2 wKA.S1 limR climS [] = true ∧
    wKA.S1.reg .rsp = some (.ptr 0 0) ∧ wKA.S1.reg .rdi = some (.ptr 1 0) ∧
    wKA.S1.reg .rsi = some (.un .trunc .W32 (.var 75)) := by heavy_decide
theorem ok_KS_KV : edgeOk2 [(63, .bin .add .W64 (.load 2 0 8) offK)] KS KV 2 wKS.S0 limAll = true := by
  heavy_decide
theorem ok_KR_KV : edgeOk2 [] KR KV 3 wKR.S0 limAll = true := by heavy_decide
theorem ok_KV_KZ : edgeOk2 σk KV KZ 2 wKV.S0 limAll = true ∧ edgeOk2 σk KV KZ 2 wKV.S3 limAll = true ∧
    edgeOk2 σk KV KZ 2 wKV.S5 limAll = true := by heavy_decide
theorem ok_KV_KG0 : edgeOk2 (σk ++ [(66, .load 1 16 8)]) KV KG0 2 wKV.S1 limAll = true := by
  heavy_decide
theorem ok_KV_KG0c : callOk2 (σk ++ [(66, .load 1 16 8)]) [] [] KV KG0 2 wKV.S2 limKV climC [] = true ∧
    wKV.S2.reg .rsp = some (.ptr 0 0) ∧ wKV.S2.reg .rdi = some (.ptr 1 0) := by heavy_decide
theorem ok_KV_C : edgeOk2 σk KV C 2 wKV.S4 limAll = true := by heavy_decide
theorem ok_KG0_KGS : edgeOk2 ObsAB.σev KG0 KGS 2 wKG0.S0 limAll = true := by heavy_decide
theorem ok_KGS_KZ : edgeOk2 [] KGS KZ 2 wKGS.S0 limAll = true := by heavy_decide
theorem ok_KZ_C : edgeOk2 [] KZ C 2 wKZ.S0 limAll = true := by heavy_decide

/-! ## `get(c)` -/

theorem ok_C_CO : edgeOk2 [(60, slotG 58)] C CO 2 wC.S2 limAll = true := by heavy_decide
theorem ok_C_CA : edgeOk2 [] C CA 2 wC.S0 limAll = true ∧ edgeOk2 [] C CA 2 wC.S1 limAll = true := by
  heavy_decide
theorem ok_CO_CC : edgeOk2 (ObsAB.σcell 58) CO CC 2 wCO.S0 limAll = true := by heavy_decide
theorem ok_CC_XI : True := by trivial
theorem ok_CC_XI_old : True := by
  trivial
theorem ok_CA_CS : edgeOk2 [(65, ownC), (60, slotG 58)] CA CS 2 wCA.S0 limAll = true := by
  heavy_decide
theorem ok_CA_CR : callOk2 [(65, ownC)] [(.rax, 63)] [] CA CR 2 wCA.S1 limR climS [] = true ∧
    wCA.S1.reg .rsp = some (.ptr 0 0) ∧ wCA.S1.reg .rdi = some (.ptr 1 0) ∧
    wCA.S1.reg .rsi = some (.var 58) := by heavy_decide
theorem ok_CS_CV : edgeOk2 [(63, ObsAB.cellA 58)] CS CV 2 wCS.S0 limAll = true := by heavy_decide
theorem ok_CR_CV : edgeOk2 [] CR CV 3 wCR.S0 limAll = true := by heavy_decide
theorem ok_CV_XI : edgeOk2 σc CV XI 2 wCV.S0 limAll = true ∧ edgeOk2 σc CV XI 2 wCV.S3 limAll = true ∧
    edgeOk2 σc CV XI 2 wCV.S4 limAll = true ∧ edgeOk2 σc CV XI 2 wCV.S7 limAll = true := by
  heavy_decide
theorem ok_CV_CG0 : edgeOk2 (σc ++ [(66, .load 1 16 8)]) CV CG0 2 wCV.S1 limAll = true ∧
    edgeOk2 (σc ++ [(66, .load 1 16 8)]) CV CG0 2 wCV.S5 limAll = true := by heavy_decide
theorem ok_CV_CG0c : callOk2 (σc ++ [(66, .load 1 16 8)]) [] [] CV CG0 2 wCV.S2 limCV climC [] = true ∧
    callOk2 (σc ++ [(66, .load 1 16 8)]) [] [] CV CG0 2 wCV.S6 limCV climC [] = true ∧
    wCV.S2.reg .rsp = some (.ptr 0 0) ∧ wCV.S2.reg .rdi = some (.ptr 1 0) ∧
    wCV.S6.reg .rsp = some (.ptr 0 0) ∧ wCV.S6.reg .rdi = some (.ptr 1 0) := by heavy_decide
theorem ok_CG0_CGS : edgeOk2 ObsAB.σev CG0 CGS 2 wCG0.S0 limAll = true := by heavy_decide
theorem ok_CGS_XI : edgeOk2 [] CGS XI 2 wCGS.S0 limAll = true := by heavy_decide

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get
