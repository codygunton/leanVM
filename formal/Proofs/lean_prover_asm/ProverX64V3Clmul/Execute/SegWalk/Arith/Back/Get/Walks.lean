module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB.Walks
public meta import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB.Walks

/-!
# `MUL`'s `get(k)` and `get(c)` (x86-64): the walks and their edges

One `sym_walk` per cut (`Get.Cuts`); each walk's edge to the next cut (`edgeOk2`, `callOk2`), each
leaf's writes in the frame and the segment, the cuts' shapes (`CutOk`), by `decide +kernel` in the
walks' module.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment

set_option Elab.async false

sym_walk wKE := run code jt [KO.i, KA.i, panicI] KE.i KE.S
sym_walk wKO := run code jt [KC.i] KO.i KO.S
sym_walk wKC := run code jt [KZ.i, CE.i, zeroI] KC.i KC.S
sym_walk wKA := run code jt [KS.i, panicI] KA.i KA.S
sym_walk wKS := run code jt [KV.i] KS.i KS.S
sym_walk wKR := run code jt [KV.i] KR.i KR.S
sym_walk wKV := run code jt [KZ.i, KG0.i, CE.i, zeroI] KV.i KV.S
sym_walk wKG0 := run code jt [KGS.i] KG0.i KG0.S
sym_walk wKGS := run code jt [KZ.i] KGS.i KGS.S
sym_walk wKZ := run code jt [CE.i, zeroI] KZ.i KZ.S
sym_walk wCE := run code jt [CO.i, CT.i, panicI] CE.i CE.S
sym_walk wCO := run code jt [CC.i] CO.i CO.S
sym_walk wCC := run code jt [XI.i] CC.i CC.S
sym_walk wCT := run code jt [CS.i, panicI] CT.i CT.S
sym_walk wCS := run code jt [CV.i] CS.i CS.S
sym_walk wCR := run code jt [CV.i] CR.i CR.S
sym_walk wCV := run code jt [XI.i, CG0.i] CV.i CV.S
sym_walk wCG0 := run code jt [CGS.i] CG0.i CG0.S
sym_walk wCGS := run code jt [XI.i] CGS.i CGS.S

open ObsAB (limR climS climC limAb limEv σev σcell CutOk cellR slotR)

@[expose] public section

/-- `k`'s lanes, loaded from the cell (region 2). -/
def σk : List (Nat × Sym) := [(80, .load 2 0 8), (81, .load 2 8 8), (82, .load 2 16 8)]

/-- `c`'s lanes, loaded from the cell (region 2). -/
def σc : List (Nat × Sym) := [(83, .load 2 0 8), (84, .load 2 8 8), (85, .load 2 16 8)]

/-- `k`'s cut's own-range byte (R14B). -/
def ownK : Sym := own2B (.reg .r14) (.reg .rax) (.var 75) (.load 1 232 4) (.load 1 236 4)

/-- `c`'s (BL). -/
def ownC : Sym := own2B (.reg .rbx) (.reg .rax) (.var 58) (.load 1 232 4) (.load 1 236 4)

/-- `k`'s lanes 1, 2 stored at `144(%rsp)`, `160(%rsp)`. -/
def limKL : List (Nat × Nat × Nat) := [(0, 152, 160), (0, 168, 176)]

/-- `k`'s lane 1 stored at `144(%rsp)` (`get(c)`'s entry). -/
def limK1 : List (Nat × Nat × Nat) := [(0, 152, 160)]

/-- `c`'s lanes stored at `160(%rsp)`, `168(%rsp)`, `472(%rsp)`. -/
def limCL : List (Nat × Nat × Nat) := [(0, 168, 184), (0, 480, 488)]

end

public section

/-! ## The cuts' shapes -/

theorem KE_ok : CutOk KE [] :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ h ↦ by cases h⟩
theorem KO_ok : CutOk KO slotR :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ h ↦ by cases h⟩
theorem KC_ok : CutOk KC cellR :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ h ↦ by cases h⟩
theorem KA_ok : CutOk KA [] :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ h ↦ by cases h⟩
theorem KS_ok : CutOk KS slotR :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ h ↦ by cases h⟩
theorem KR_ok : CutOk KR cellR :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ h ↦ by cases h⟩
theorem KV_ok : CutOk KV cellR :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ h ↦ by cases h⟩
theorem KG0_ok : CutOk KG0 [] :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ h ↦ by cases h⟩
theorem KGS_ok : CutOk KGS [(61, 8)] :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ h ↦ by cases h⟩
theorem KZ_ok : CutOk KZ [] :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ h ↦ by cases h⟩
theorem CE_ok : CutOk CE [] :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ h ↦ by cases h⟩
theorem CO_ok : CutOk CO slotR :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ h ↦ by cases h⟩
theorem CC_ok : CutOk CC cellR :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ h ↦ List.mem_singleton.1 h⟩
theorem CT_ok : CutOk CT [] :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ h ↦ by cases h⟩
theorem CS_ok : CutOk CS slotR :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ h ↦ by cases h⟩
theorem CR_ok : CutOk CR cellR :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ h ↦ List.mem_singleton.1 h⟩
theorem CV_ok : CutOk CV cellR :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ h ↦ List.mem_singleton.1 h⟩
theorem CG0_ok : CutOk CG0 [] :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ h ↦ by cases h⟩
theorem CGS_ok : CutOk CGS [(61, 8)] :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ h ↦ by cases h⟩
theorem XI_ok : CutOk XI [] :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ h ↦ by cases h⟩

/-! ## `get(k)`'s edges -/

theorem ok_KE_KO : edgeOk2 [(75, kSel), (60, slotAt (pageOf kSel))] KE KO 2 wKE.S2 [] = true := by
  decide +kernel
theorem ok_KE_KA : edgeOk2 [(75, kSel)] KE KA 2 wKE.S0 [] = true ∧
    edgeOk2 [(75, kSel)] KE KA 2 wKE.S1 [] = true := by decide +kernel
theorem ok_KO_KC : edgeOk2 [(71, .load 2 0 8), (63, mkAdd64 (.load 2 0 8) offK)] KO KC 2 wKO.S0
    [] = true := by decide +kernel
theorem ok_KC_KZ : edgeOk2 σk KC KZ 2 wKC.S0 [] = true := by decide +kernel
theorem ok_KC_CE : edgeOk2 σk KC CE 2 wKC.S1 limAb = true := by decide +kernel
theorem ok_KA_KS : edgeOk2 [(65, ownK), (60, slotG 75)] KA KS 2 wKA.S0 [] = true := by
  decide +kernel
theorem ok_KA_KR : callOk2 [(65, ownK)] [(.rax, 63)] [] KA KR 2 wKA.S1 limR climS [] = true ∧
    wKA.S1.reg .rsp = some (.ptr 0 0) ∧ wKA.S1.reg .rdi = some (.ptr 1 0) ∧
    wKA.S1.reg .rsi = some (.un .trunc .W32 (.var 75)) := by decide +kernel
theorem ok_KS_KV : edgeOk2 [(63, .bin .add .W64 (.load 2 0 8) offK)] KS KV 2 wKS.S0 [] = true := by
  decide +kernel
theorem ok_KR_KV : edgeOk2 [] KR KV 3 wKR.S0 [] = true := by decide +kernel
theorem ok_KV_KZ : edgeOk2 σk KV KZ 2 wKV.S0 limKL = true ∧ edgeOk2 σk KV KZ 2 wKV.S3 limKL = true ∧
    edgeOk2 σk KV KZ 2 wKV.S5 (limKL ++ limAb) = true := by decide +kernel
theorem ok_KV_KG0 : edgeOk2 (σk ++ [(66, .load 1 16 8)]) KV KG0 2 wKV.S1 limKL = true := by
  decide +kernel
theorem ok_KV_KG0c : callOk2 (σk ++ [(66, .load 1 16 8)]) [] [] KV KG0 2 wKV.S2 (limR ++ limKL) climC
    [] = true ∧ wKV.S2.reg .rsp = some (.ptr 0 0) ∧ wKV.S2.reg .rdi = some (.ptr 1 0) := by
  decide +kernel
theorem ok_KV_CE : edgeOk2 σk KV CE 2 wKV.S4 (limKL ++ limAb) = true := by decide +kernel
theorem ok_KG0_KGS : edgeOk2 σev KG0 KGS 2 wKG0.S0 [] = true := by decide +kernel
theorem ok_KGS_KZ : edgeOk2 [] KGS KZ 2 wKGS.S0 limEv = true := by decide +kernel
theorem ok_KZ_CE : edgeOk2 [] KZ CE 2 wKZ.S0 [] = true := by decide +kernel

/-! ## `get(c)`'s edges -/

theorem ok_CE_CO : edgeOk2 [(60, slotG 58)] CE CO 2 wCE.S2 limK1 = true := by decide +kernel
theorem ok_CE_CT : edgeOk2 [] CE CT 2 wCE.S0 limK1 = true ∧ edgeOk2 [] CE CT 2 wCE.S1 limK1 = true := by
  decide +kernel
theorem ok_CO_CC : edgeOk2 (σcell 58) CO CC 2 wCO.S0 [] = true := by decide +kernel
theorem ok_CC_XI : edgeOk2 σc CC XI 2 wCC.S0 (limCL ++ limAb) = true ∧
    edgeOk2 σc CC XI 2 wCC.S1 limCL = true := by decide +kernel
theorem ok_CT_CS : edgeOk2 [(65, ownC), (60, slotG 58)] CT CS 2 wCT.S0 [] = true := by
  decide +kernel
theorem ok_CT_CR : callOk2 [(65, ownC)] [(.rax, 63)] [] CT CR 2 wCT.S1 limR climS [] = true ∧
    wCT.S1.reg .rsp = some (.ptr 0 0) ∧ wCT.S1.reg .rdi = some (.ptr 1 0) ∧
    wCT.S1.reg .rsi = some (.var 58) := by decide +kernel
theorem ok_CS_CV : edgeOk2 [(63, ObsAB.cellA 58)] CS CV 2 wCS.S0 [] = true := by decide +kernel
theorem ok_CR_CV : edgeOk2 [] CR CV 3 wCR.S0 [] = true := by decide +kernel
theorem ok_CV_XI : edgeOk2 σc CV XI 2 wCV.S0 limCL = true ∧ edgeOk2 σc CV XI 2 wCV.S3 limCL = true ∧
    edgeOk2 σc CV XI 2 wCV.S4 (limCL ++ limAb) = true ∧
    edgeOk2 σc CV XI 2 wCV.S7 (limCL ++ limAb) = true := by
  decide +kernel
theorem ok_CV_CG0 : edgeOk2 (σc ++ [(66, .load 1 16 8)]) CV CG0 2 wCV.S1 limCL = true ∧
    edgeOk2 (σc ++ [(66, .load 1 16 8)]) CV CG0 2 wCV.S5 limCL = true := by decide +kernel
theorem ok_CV_CG0c : callOk2 (σc ++ [(66, .load 1 16 8)]) [] [] CV CG0 2 wCV.S2 (limR ++ limCL)
    climC [] = true ∧
    callOk2 (σc ++ [(66, .load 1 16 8)]) [] [] CV CG0 2 wCV.S6 (limR ++ limCL) climC [] = true ∧
    wCV.S2.reg .rsp = some (.ptr 0 0) ∧ wCV.S2.reg .rdi = some (.ptr 1 0) ∧
    wCV.S6.reg .rsp = some (.ptr 0 0) ∧ wCV.S6.reg .rdi = some (.ptr 1 0) := by decide +kernel
theorem ok_CG0_CGS : edgeOk2 σev CG0 CGS 2 wCG0.S0 [] = true := by decide +kernel
theorem ok_CGS_XI : edgeOk2 [] CGS XI 2 wCGS.S0 limEv = true := by decide +kernel

/-! ## The quotient's entry -/

/-- `XI`'s registers and frame words: `k`'s lanes, `c`'s, `a`'s state code. -/
theorem XI_facts : XI.S.reg .r13 = some (.var 80) ∧ XI.S.reg .r14 = some (.var 82) ∧
    (⟨0, 144 + 8, 8, .var 81⟩ : Write) ∈ XI.S.known ∧ (⟨0, 160 + 8, 8, .var 83⟩ : Write) ∈ XI.S.known ∧
    (⟨0, 168 + 8, 8, .var 84⟩ : Write) ∈ XI.S.known ∧ (⟨0, 472 + 8, 8, .var 85⟩ : Write) ∈ XI.S.known ∧
    (⟨0, 72, 1, .var 64⟩ : Write) ∈ XI.S.known := by decide +kernel

/-! ## The leaves' memory and registers -/

/-- The leaves that leave the piece (the zero's path, the bounds panic) write nothing, or the
abandoned flag (`limAb`), or `k`'s lanes; RSP the frame's `8`, R12, RBP and R15 kept. -/
theorem exit_leaves : writesWithin wKC.S1 limAb = true ∧
    writesWithin wKV.S4 (limKL ++ limAb) = true ∧ writesWithin wKZ.S0 [] = true ∧
    (∀ S ∈ [wKE.S2, wKA.S0, wKC.S1, wKV.S4, wKZ.S0, wCE.S2, wCT.S0],
      S.reg .rsp = some (.ptr 0 8) ∧ S.reg .r12 = some (.var 12) ∧ S.reg .rbp = some (.var 7) ∧
        S.reg .r15 = some (.var 15)) := by
  decide +kernel

/-- The call leaves keep R12, RBP and R15. -/
theorem call_keep : ∀ S ∈ [wKA.S1, wKV.S2, wCT.S1, wCV.S2, wCV.S6],
    S.reg .r12 = some (.var 12) ∧ S.reg .rbp = some (.var 7) ∧ S.reg .r15 = some (.var 15) := by
  decide +kernel

/-- The events' pushes: the length plus one, the tag `2`, the cell. -/
theorem wr_ev :
    (∀ i < 8, findWrite 1 (16 + i) wKGS.S0.mem = some (.bin .add .W64 (.var 66) (.lit 1), i)) ∧
    (∀ i < 4, findWrite 2 i wKGS.S0.mem = some (.lit 2, i)) ∧
    (∀ i < 4, findWrite 2 (4 + i) wKGS.S0.mem = some (.un .trunc .W32 (.var 75), i)) ∧
    (∀ i < 8, findWrite 1 (16 + i) wCGS.S0.mem = some (.bin .add .W64 (.var 66) (.lit 1), i)) ∧
    (∀ i < 4, findWrite 2 i wCGS.S0.mem = some (.lit 2, i)) ∧
    (∀ i < 4, findWrite 2 (4 + i) wCGS.S0.mem = some (.un .trunc .W32 (.var 58), i)) := by
  decide +kernel

/-- The abandoned flag's leaves write `1` at `264(sa)`. -/
theorem wr_ab : findWrite 1 264 wKC.S1.mem = some (.lit 1, 0) ∧
    findWrite 1 264 wKV.S4.mem = some (.lit 1, 0) ∧ findWrite 1 264 wKV.S5.mem = some (.lit 1, 0) ∧
    findWrite 1 264 wCC.S0.mem = some (.lit 1, 0) ∧ findWrite 1 264 wCV.S4.mem = some (.lit 1, 0) ∧
    findWrite 1 264 wCV.S7.mem = some (.lit 1, 0) := by decide +kernel

end


end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get
