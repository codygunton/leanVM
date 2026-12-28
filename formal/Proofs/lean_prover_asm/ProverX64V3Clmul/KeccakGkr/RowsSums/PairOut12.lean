module

public import ProverX64V3Clmul.KeccakGkr.RowsSums.PairLow12
import all ProverX64V3Clmul.KeccakGkr.RowsSums.Ctl12
import all ProverX64V3Clmul.KeccakGkr.RowsSums.Pair12

/-!
# `Closure12`: what a pair's code leaves

`pair_end`: the sums and the rows with the pair; `pair_cond`: the loop's condition.
-/

namespace ProverX64V3Clmul.KeccakGkr.RowsSums.C12

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift)
open ProverX64V3Clmul.KeccakGkr.OpenRowsAndSumsClosure12 (code)

public section

variable [Host] {x : Cx} {A : OpenAddrs} {I : OpenIn} {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop} {t p : Nat}

/-- **What the pair's code leaves**: the sums with the pair, twice, and the rows with it. -/
theorem pair_end (h : Hyp x A I) {d0 : DataMem} {g0 g1 : Nat → BitVec 64} {d : MachineData} {st1 : MachineState} (hQ : Q188 x A I t p g0 d) (hd : d.dmem = d0)
    (hE0 : Els I g0 (1024 * t + 2 * p) 0) (hE1 : Els I g0 (1024 * t + 2 * p + 1) 1)
    (hA1 : At2 k x.m0 x.fsz x.Out noH c697 (PB x (elG g0) 75 2 d0 g0 e697) g1 st1) :
    (∀ i < 12, g1 (ga697 i) = accW (pairAt x t (p + 1)) i) ∧ (∀ i < 12, g1 (224 + i) = accW (pairAt x t (p + 1)) i) ∧
      RowsTo x st1.data.dmem (1024 * t + 2 * p + 2) := by
  have hP := hA1.p
  have hn := h.nums hQ.t2
  have hpp := hQ.hp
  have hw : ∀ i < 12, limbN (elG g0) (60 + i) = accW (pairAt x t p) i := fun i hi ↦ by
    rw [limbN_in g0 (by omega), ← hQ.accR i hi]
    exact congrArg g0 (by omega)
  have hr0 : rowOf (elG g0) [24, 3, 5, 28] = x.src.row (1024 * t + 2 * p) := (row_el.1 hE0).trans (by rw [h.hsrc])
  have hr1 : rowOf (elG g0) [25, 4, 6, 29] = x.src.row (1024 * t + 2 * p + 1) := (row_el.2 hE1).trans (by rw [h.hsrc])
  have hst : pairStep (pairAt x t p) (rowOf (elG g0) [24, 3, 5, 28]) (rowOf (elG g0) [25, 4, 6, 29]) = pairAt x t (p + 1) := by
    rw [hr0, hr1, pairAt_succ]
  have ha : ∀ i < 12, g1 (ga697 i) = accW (pairStep (pairAt x t p) (rowOf (elG g0) [24, 3, 5, 28]) (rowOf (elG g0) [25, 4, 6, 29])) i := fun i hi ↦
    outC_acc (rs := names2) (den_D g0) hP.tab hw o697 rfl hi
  have hb : ∀ i < 12, g1 (224 + i) = accW (pairStep (pairAt x t p) (rowOf (elG g0) [24, 3, 5, 28]) (rowOf (elG g0) [25, 4, 6, 29])) i := fun i hi ↦
    outC_acc (rs := names2) (ga := (224 + ·)) (den_D g0) hP.tab hw o697s rfl hi
  rw [hst] at ha hb
  refine ⟨ha, hb, ?_⟩
  have g26 : g0 26 = x.sl := hQ.cs (26, x.sl) (by simp [cstS, cst, cstH, cstW])
  have hch := hP.ch
  rw [g26, ← hd] at hch
  refine (rows_before h.toGood hQ.g75 (m := 2) (by omega) hch hQ.rows).ext (m := 2) fun j hj i hi ↦ ?_
  have hk := hA1.m.known _ (of_decide_eq_true (List.all_eq_true.mp r697 j (List.mem_range.mpr (by omega)))) i hi
  have hbs : (c697.envAt k g1 st1.data).base 21 = x.E.rowsP + BitVec.ofNat 64 (96 * (1024 * t + 2 * p)) := (hP.low 75 (by decide)).trans hQ.g75
  rw [hbs, BitVec.add_assoc, ← BitVec.ofNat_add] at hk
  have hv : g1 (gr697 j) = rowW (x.src.row (1024 * t + 2 * p + j / 12)) (j % 12) := by
    have h3 := outC_rows (den_D g0) hP.tab o697 (i := j) hj
    have hj2 : j / 12 = 0 ∨ j / 12 = 1 := by omega
    rcases hj2 with e | e
    · rw [e] at h3 ⊢
      exact h3.trans (congrArg (rowW · _) hr0)
    · rw [e] at h3 ⊢
      exact h3.trans (congrArg (rowW · _) hr1)
  exact hk.trans (congrArg (fun v ↦ some (Sym.byteOf v i)) hv)

omit [Host] in
/-- **The loop's condition.** -/
theorem pair_cond [Kraken.Labels] {E : Env} {R : BitVec 64} {m : Nat} (h54 : (Sym.var 54).eval E = R + BitVec.ofNat 64 (96 * (1024 * t)))
    (h66 : (Sym.var 66).eval E = BitVec.ofNat 64 (48 * p)) (h63 : (Sym.var 63).eval E = R + BitVec.ofNat 64 (96 * (1024 * t) + 192 * m))
    (hm : 96 * (1024 * t) + 192 * m < 2 ^ 64) (hp : p < m) :
    SBool.eval E (.not (.cmp .eq .W64 (ad (ad (.var 54) (ml (.var 66) 4)) (.lit 192)) (.var 63))) = !decide (p + 1 = m) := by
  have e1 : (ad (ad (.var 54) (ml (.var 66) 4)) (.lit 192)).eval E = R + BitVec.ofNat 64 (96 * (1024 * t) + 192 * (p + 1)) :=
    (pv_add (pv_add h54 (nv_mul h66 4)) (nv_lit 192)).trans (congrArg _ (num_eq (by omega)))
  exact loop_cond e1 h63 hm hp

end

end ProverX64V3Clmul.KeccakGkr.RowsSums.C12
