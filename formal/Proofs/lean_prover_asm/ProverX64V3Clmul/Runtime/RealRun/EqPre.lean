module

public import ProverX64V3Clmul.Runtime.RealRun.PoolKit
public import ProverX64V3Clmul.Runtime.RealRun.Disp
public import ProverX64V3Clmul.Runtime.RealRun.Rows.Cb
public import ProverX64V3Clmul.Mle.PackedEq.Contract

/-!
# `FillTabPre` and `PackedEqPre` from their checks

`fillTabPre_of` and `packedEqPre_of` take, one by one, the checks that the rows C1.04:fill and C1.04 make at the entry of `fill_eq_table` and
`packed_eq`, and give the precondition of the theorem: `r` is the list of the `rsi` (`rdx` for `packed_eq`) scalars at the pointer
(`eqEsOf`), `X` is `Stop.disp`, `σ` is `Stop.σP`, `lines` is `Stop.scratches.lines`. The runtime's invariant is a hypothesis (it is a free predicate).
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.X64 ProverX64V3Clmul.Mle.FillTab
open ProverX64V3Clmul.Mle.FillDbl (oneConst spill32 spill16 spill32Word)
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt spillWord)
open ProverX64V3Clmul.Mle.PackedEq (PackedEqPre)

@[expose] public section

section
variable [Kraken.Labels]

/-- `r.length`, for the three words of `fill_eq_table`'s call: `rsi`. -/
def eqLenF (s : Stop) : Nat := (s.reg .rsi).toNat

/-- `packed_eq`'s: `rdx`. -/
def eqLenP (s : Stop) : Nat := (s.reg .rdx).toNat

end

end

public section

section
variable [Kraken.Labels] {R : Rec} {s : Stop}

theorem fillTabPre_of {rt : Runtime} {S Sc : Nat} (hf : fits s.dataRegions = true)
    (hrt : rtPreB R s S = true) (hinv : rt.Inv (s.σP R) s.data.dmem)
    (hdf : dfB s = true) (hal : decide ((s.reg .rsp).toNat % 16 = 8) = true)
    (hS : stackFor (eqLenF s) Sc ≤ S) (hSc : 160 ≤ Sc)
    (hrsi : BitVec.ofNat 64 (eqLenF s) = s.reg .rsi) (hrcx : s.reg .rcx = BitVec.ofNat 64 (2 ^ eqLenF s))
    (hr : eqEsAtB s (s.reg .rdi) (eqLenF s) = true)
    (hA : areaDB R s S (s.reg .rdi) (24 * eqLenF s) = true) (hO : areaDB R s S (s.reg .rdx) (24 * 2 ^ eqLenF s) = true)
    (hap : 0 < eqLenF s → apartB (s.reg .rdx) (24 * 2 ^ eqLenF s) (s.reg .rdi) (24 * eqLenF s) = true)
    (h1 : wordAtB s (addrOf oneConst) 16 1 = true) (h1A : areaRoB R s S (addrOf oneConst) 16 = true)
    (h32 : wordAtB s (addrOf spill32) 32 spill32Word = true) (h32l : (addrOf spill32).toNat % 32 = 0)
    (h32A : areaRoB R s S (addrOf spill32) 32 = true)
    (h16 : wordAtB s (addrOf spill16) 16 spillWord = true) (h16l : (addrOf spill16).toNat % 16 = 0)
    (h16A : areaRoB R s S (addrOf spill16) 16 = true)
    (hc1 : apartB (s.reg .rdx) (24 * 2 ^ eqLenF s) (addrOf oneConst) 16 = true)
    (hc2 : apartB (s.reg .rdx) (24 * 2 ^ eqLenF s) (addrOf spill32) 32 = true)
    (hc3 : apartB (s.reg .rdx) (24 * 2 ^ eqLenF s) (addrOf spill16) 16 = true)
    (hd : dispAtB R s = true) (hst : stackDB R s S = true) (hth : thereB R s = true) :
    FillTabPre rt S Sc (s.σP R) (s.disp R) s.scratches.lines (eqEsOf s (s.reg .rdi) (eqLenF s)) s.data := by
  have hl := eqEsOf_length s (s.reg .rdi) (eqLenF s)
  refine ⟨rtPreP_of hrt hinv, df_of hdf, of_decide_eq_true hal, ?_, hSc, ?_, ?_, eqEsAt_of hr, ?_, ?_, ?_,
    wordAt_of h1, areaRo_of hf h1A, wordAt_of h32, h32l, areaRo_of hf h32A, wordAt_of h16, h16l, areaRo_of hf h16A,
    ?_, dispAt_of hf hd, stackD_of hf hst, fun hT ↦ there_of hth hT⟩
  · rw [hl]; exact hS
  · rw [hl]; exact hrsi.symm
  · rw [hl]; exact hrcx
  · rw [hl]; exact areaD_of hf hA
  · rw [hl]; exact areaD_of hf hO
  · intro hp
    rw [hl] at hp ⊢
    exact apart_of (hap hp)
  · rw [hl]; exact ⟨apart_of hc1, apart_of hc2, apart_of hc3⟩

theorem packedEqPre_of {rt : Runtime} {S Sc : Nat} {D : BitVec 64 → Prop} (hf : fits s.dataRegions = true)
    (hrt : rtPreB R s S = true) (hinv : rt.Inv (s.σP R) s.data.dmem)
    (hdf : dfB s = true) (hal : decide ((s.reg .rsp).toNat % 16 = 8) = true)
    (hS : ProverX64V3Clmul.Mle.EqTab.frameSize + stackFor (eqLenP s) Sc ≤ S) (hSc : 160 ≤ Sc) (hlen : eqLenP s < 59)
    (hrdx : BitVec.ofNat 64 (eqLenP s) = s.reg .rdx)
    (hr : eqEsAtB s (s.reg .rsi) (eqLenP s) = true)
    (hA : areaDB R s S (s.reg .rsi) (24 * eqLenP s) = true) (hO : areaDB R s S (s.reg .rdi) 24 = true)
    (hap : apartB (s.reg .rdi) 24 (s.reg .rsi) (24 * eqLenP s) = true ∨ eqLenP s = 0)
    (h1 : wordAtB s (addrOf oneConst) 16 1 = true) (h1A : areaRoB R s S (addrOf oneConst) 16 = true)
    (h32 : wordAtB s (addrOf spill32) 32 spill32Word = true) (h32l : (addrOf spill32).toNat % 32 = 0)
    (h32A : areaRoB R s S (addrOf spill32) 32 = true)
    (h16 : wordAtB s (addrOf spill16) 16 spillWord = true) (h16l : (addrOf spill16).toNat % 16 = 0)
    (h16A : areaRoB R s S (addrOf spill16) 16 = true)
    (hd : dispAtB R s = true) (hst : stackDB R s S = true) (hth : thereB R s = true)
    (hD : ∀ q, (s.disp R).W s.scratches.lines s.data.dmem q → D q) :
    PackedEqPre rt S Sc (s.σP R) (s.disp R) s.scratches.lines D (eqEsOf s (s.reg .rsi) (eqLenP s)) s.data := by
  have hl := eqEsOf_length s (s.reg .rsi) (eqLenP s)
  refine ⟨rtPreP_of hrt hinv, df_of hdf, of_decide_eq_true hal, ?_, hSc, ?_, ?_, eqEsAt_of hr, ?_, areaD_of hf hO, ?_,
    wordAt_of h1, areaRo_of hf h1A, wordAt_of h32, h32l, areaRo_of hf h32A, wordAt_of h16, h16l, areaRo_of hf h16A,
    dispAt_of hf hd, stackD_of hf hst, fun hT ↦ there_of hth hT, hD⟩
  · rw [hl]; exact hS
  · rw [hl]; exact hlen
  · rw [hl]; exact hrdx.symm
  · rw [hl]; exact areaD_of hf hA
  · rw [hl]; exact hap.imp apart_of id

end

end

end ProverX64V3Clmul.Runtime.RealRun
