module

public import ProverX64V3Clmul.Execute.SegRun.Args.HeadStep

/-!
# `Prediction::args` (x86-64): `F64::pow`'s loop

`powMul_step`: at the exponent's low bit, the product if it is set; `powSq_step`: the square and the halving, on to the
next bit or, at the exponent `0`, the power done (`Args.Pow`'s `kOf_pow_turn`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Args

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE
open ProverX64V3Clmul.Execute.PredictionArgs (code)

public section

variable {c : Call} [Host] {k : Nat}

/-- **The low bit's test and the product.** -/
theorem powMul_step (he : Entry c) (hr : c.ρ.Acc) (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC k c (heap c 3) powMul (Pp c) g st) : Goal k c 3 g st := by
  obtain ⟨hok1, -, hok2, -⟩ := ok_powMul
  obtain ⟨i, t, σ', hit, h26, hpw⟩ := hA.p
  have hbg : BaseG c g := BaseG.of (more := [(26, 48)]) rfl rfl hA
  have he32 : g 32 = BitVec.ofNat 64 (g 32).toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have turn := kOf_pow_turn (g 30) (g 31) (g 32).toNat
  refine At2.walkA hr hp hA (in_arg he hr rfl rfl hbg h26 hit.lt) wPowMul ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  all_goals
    set E := powMul.envAt k g st.data with hE
    have hbit : bitC.eval E = decide ((g 32).toNat % 2 = 0) := eval_bitC E he32
    have hpc : st'.pc = Host.addrOf (k + powSq.i) := hpc
  · have hm : Match E wPowMul.S0 st'.data := hm
    have hc1 : bitC.eval E = true := hc.1
    have he2 : (g 32).toNat % 2 = 0 := by rw [hbit] at hc1; simpa using hc1
    have hit' := Iter.leaf he (more := [(26, 48)]) rfl hA hm (edgeOk2_within hok1) hit (g' := gOf [] E) fun j _ => rfl
    rw [ite_eq_right (by omega)] at turn
    have hB := argEdge (B := powSq) (j' := 4) he (mA := [(26, 48)]) rfl rfl rfl rfl rfl rfl rfl rfl hA hbg hm hpc hok1
      (by decide) hit.lt hit.base.g22 hit.g25 h26 (P' := Pp2 c)
      ⟨i, t, σ', hit', h26, hpw.e1, hpw.hi, turn.trans hpw.inv⟩
    refine .done _ (.inr ⟨4, _, hB, ?_⟩)
    show (c.nArgs - (g 25).toNat) * itW + 5 * phW + 2 * (g 32).toNat + 1 <
      (c.nArgs - (g 25).toNat) * itW + 5 * phW + 2 * (g 32).toNat + 2
    exact Nat.lt_succ_self _
  · have hm : Match E wPowMul.S1 st'.data := hm
    have hc1 : bitC.eval E = false := hc.1
    have he2 : (g 32).toNat % 2 = 1 := by rw [hbit] at hc1; simp at hc1; exact hc1
    have hkp := gOf_keeps (σ := σMul) (js := [22, 23, 24, 25, 26, 31, 32, 33, 34, 35, 36, 37]) rfl E
    have hit' := Iter.leaf he (more := [(26, 48)]) rfl hA hm (edgeOk2_within hok2) hit
      (g' := gOf σMul E) fun j hj => hkp j (by simp at hj ⊢; omega)
    have h30 : kOf (gOf σMul E 30) = kOf (g 30) * kOf (g 31) := kOf_mul_eval E
    have h31 : gOf σMul E 31 = g 31 := hkp 31 (by decide)
    have h32 : gOf σMul E 32 = g 32 := hkp 32 (by decide)
    rw [ite_eq_left he2, kOf_mul64] at turn
    have hB := argEdge (B := powSq) (j' := 4) he (mA := [(26, 48)]) rfl rfl rfl rfl rfl rfl rfl rfl hA hbg hm hpc hok2
      (by decide) hit.lt ((hkp 22 (by decide)).trans hit.base.g22) ((hkp 25 (by decide)).trans hit.g25)
      ((hkp 26 (by decide)).trans h26) (P' := Pp2 c)
      ⟨i, t, σ', hit', (hkp 26 (by decide)).trans h26, by rw [h32]; exact hpw.e1, (hkp 33 (by decide)).trans hpw.hi, by
        rw [h30, h31, h32]; exact turn.trans hpw.inv⟩
    refine .done _ (.inr ⟨4, _, hB, ?_⟩)
    show (c.nArgs - (gOf σMul E 25).toNat) * itW + 5 * phW + 2 * (gOf σMul E 32).toNat + 1 <
      (c.nArgs - (E.vars 25).toNat) * itW + 5 * phW + 2 * (g 32).toNat + 2
    rw [hkp 25 (by decide), h32]
    exact Nat.lt_succ_self _

/-- **The square and the halving.** -/
theorem powSq_step (he : Entry c) (hr : c.ρ.Acc) (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC k c (heap c 4) powSq (Pp2 c) g st) : Goal k c 4 g st := by
  obtain ⟨hok1, -, hok2, -⟩ := ok_powSq
  obtain ⟨i, t, σ', hit, h26, hpw⟩ := hA.p
  have hbg : BaseG c g := BaseG.of (more := [(26, 48)]) rfl rfl hA
  have he32 : g 32 = BitVec.ofNat 64 (g 32).toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hlt := (g 32).isLt
  have hinv := hpw.inv
  refine At2.walkA hr hp hA (in_arg he hr rfl rfl hbg h26 hit.lt) wPowSq ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  all_goals
    set E := powSq.envAt k g st.data with hE
    have hm : Match E wPowSq.S0 st'.data := hm
    have hdone : doneC.eval E = decide ((g 32).toNat / 2 = 0) := eval_doneC E he32 hlt hpw.hi
    have half := eval_half E he32 hlt hpw.hi
    have hkp := gOf_keeps (σ := σHalf) (js := [22, 23, 24, 25, 26, 30, 34, 35, 36, 37]) rfl E
    have h30 : gOf σHalf E 30 = g 30 := hkp 30 (by decide)
    have hit' := Iter.leaf he (more := [(26, 48)]) rfl hA hm (edgeOk2_within hok1) hit
      (g' := gOf σHalf E) fun j hj => hkp j (by simp at hj ⊢; omega)
    have h22 := (hkp 22 (by decide)).trans hit.base.g22
    have h25 := (hkp 25 (by decide)).trans hit.g25
    have h26' := (hkp 26 (by decide)).trans h26
  · -- the exponent is `0`
    have hpc : st'.pc = Host.addrOf (k + cell.i) := hpc
    have hc1 : doneC.eval E = true := hc.1
    have h0 : (g 32).toNat / 2 = 0 := by rw [hdone] at hc1; simpa using hc1
    rw [h0, pow_zero, mul_one] at hinv
    have hB := argEdge (B := cell) (j' := 5) he (mA := [(26, 48)]) rfl rfl rfl rfl rfl rfl rfl rfl hA hbg hm hpc hok1
      (by decide) hit.lt h22 h25 h26' (P' := Pc c) ⟨i, t, σ', hit', h26', by rw [h30]; exact hinv⟩
    refine .done _ (.inr ⟨5, _, hB, ?_⟩)
    show (c.nArgs - (gOf σHalf E 25).toNat) * itW + 4 * phW <
      (c.nArgs - (E.vars 25).toNat) * itW + 5 * phW + 2 * (g 32).toNat + 1
    rw [hkp 25 (by decide)]
    have := phW_big
    omega
  · -- the next bit
    have hpc : st'.pc = Host.addrOf (k + powMul.i) := hpc
    have hc1 : doneC.eval E = false := hc.1
    have h1 : 1 ≤ (g 32).toNat / 2 := by rw [hdone] at hc1; simp at hc1; omega
    have h31 : kOf (gOf σHalf E 31) = kOf (g 31) ^ 2 := kOf_sq_eval E
    have h32 : (gOf σHalf E 32).toNat = (g 32).toNat / 2 :=
      (congrArg BitVec.toNat (show gOf σHalf E 32 = _ from half.1)).trans (ofNat_toNat_lt (by omega))
    have hB := argEdge (B := powMul) (j' := 3) he (mA := [(26, 48)]) rfl rfl rfl rfl rfl rfl rfl rfl hA hbg hm hpc hok2
      (by decide) hit.lt h22 h25 h26' (P' := Pp c)
      ⟨i, t, σ', hit', h26', by rw [h32]; exact h1, half.2, by rw [h30, h31, h32]; exact hinv⟩
    refine .done _ (.inr ⟨3, _, hB, ?_⟩)
    show (c.nArgs - (gOf σHalf E 25).toNat) * itW + 5 * phW + 2 * (gOf σHalf E 32).toNat + 2 <
      (c.nArgs - (E.vars 25).toNat) * itW + 5 * phW + 2 * (g 32).toNat + 1
    rw [hkp 25 (by decide), h32]
    omega

end

end ProverX64V3Clmul.Execute.SegRun.Args
