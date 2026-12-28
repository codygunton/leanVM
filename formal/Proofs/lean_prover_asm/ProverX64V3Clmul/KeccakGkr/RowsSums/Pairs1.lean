module

public import ProverX64V3Clmul.KeccakGkr.RowsSums.Enter1
import all ProverX64V3Clmul.KeccakGkr.RowsSums.Ctl1
import all ProverX64V3Clmul.KeccakGkr.RowsSums.Pair1

/-!
# `Closure1`: a pair of rows

`look_nil`: at the code's start the ghosts are the names' own; `pair_end`: the sums and the rows with the pair; `s150`: from a pair's start to the next
one's, or past the pairs.
-/

namespace ProverX64V3Clmul.KeccakGkr.RowsSums.C1

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift)
open ProverX64V3Clmul.KeccakGkr.OpenRowsAndSumsClosure1 (code)
open ProverAsm.Commit.X64.RunLayers (At2.learnAll)

public section

variable [Host] {x : Cx} {A : PairsIn} {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop} {t p : Nat}

omit [Host] in
/-- At the code's start the ghosts are the names' own. -/
theorem look_nil {g : Nat → BitVec 64} : ∀ j l, look [] j = some l → g j = den (limbN (elG g)) l := fun j l hj ↦ by
  unfold look at hj
  split at hj
  · rename_i hc
    cases hj
    rw [den_v]
    show _ = limbN (elG g) (j - 100) ^^^ 0#64
    rw [BitVec.xor_zero, limbN_in g (by omega)]
    exact congrArg g (by omega)
  · cases hj

/-- **What the pair's code leaves**: the sums with the pair, twice, and the rows with it. -/
theorem pair_end (h : Hyp x A) {d0 : DataMem} {g0 g1 : Nat → BitVec 64} {d : MachineData} {st1 : MachineState} (hQ : Q164 x A t p g0 d) (hd : d.dmem = d0)
    (hE0 : Els A g0 (1024 * t + 2 * p) 0) (hE1 : Els A g0 (1024 * t + 2 * p + 1) 8)
    (hA1 : At2 k x.m0 x.fsz x.Out noH c774 (PB x (elG g0) 71 2 d0 g0 e774) g1 st1) :
    (∀ i < 12, g1 (ga774 i) = accW (pairAt x t (p + 1)) i) ∧ (∀ i < 12, g1 (gx774 i) = accW (pairAt x t (p + 1)) i) ∧ (∀ i < 12, g1 (240 + i) = accW (pairAt x t (p + 1)) i) ∧
      RowsTo x st1.data.dmem (1024 * t + 2 * p + 2) := by
  have hP := hA1.p
  have hn := h.nums hQ.1.t2
  have hpp := hQ.1.hp
  have hw : ∀ i < 12, limbN (elG g0) (60 + i) = accW (pairAt x t p) i := fun i hi ↦ by
    rw [limbN_in g0 (by omega), ← hQ.1.accR i hi]
    exact congrArg g0 (by omega)
  have hr0 : rowOf (elG g0) [24, 25, 26, 27] = x.src.row (1024 * t + 2 * p) := (row_el.1 hE0).trans (by rw [h.hsrc])
  have hr1 : rowOf (elG g0) [28, 29, 30, 31] = x.src.row (1024 * t + 2 * p + 1) := (row_el.2 hE1).trans (by rw [h.hsrc])
  have hst : pairStep (pairAt x t p) (rowOf (elG g0) [24, 25, 26, 27]) (rowOf (elG g0) [28, 29, 30, 31]) = pairAt x t (p + 1) := by
    rw [hr0, hr1, pairAt_succ]
  have ha : ∀ i < 12, g1 (ga774 i) = accW (pairStep (pairAt x t p) (rowOf (elG g0) [24, 25, 26, 27]) (rowOf (elG g0) [28, 29, 30, 31])) i := fun i hi ↦
    outC_acc (rs := names2) (den_D g0) hP.tab hw o774 rfl hi
  have hx : ∀ i < 12, g1 (gx774 i) = accW (pairStep (pairAt x t p) (rowOf (elG g0) [24, 25, 26, 27]) (rowOf (elG g0) [28, 29, 30, 31])) i := fun i hi ↦
    outC_acc (rs := names2) (den_D g0) hP.tab hw o774x rfl hi
  have hb : ∀ i < 12, g1 (240 + i) = accW (pairStep (pairAt x t p) (rowOf (elG g0) [24, 25, 26, 27]) (rowOf (elG g0) [28, 29, 30, 31])) i := fun i hi ↦
    outC_acc (rs := names2) (ga := (240 + ·)) (den_D g0) hP.tab hw o774s rfl hi
  rw [hst] at ha hx hb
  refine ⟨ha, hx, hb, ?_⟩
  have g26 : g0 26 = x.sl := hQ.1.cs (26, x.sl) (by simp [cstS, cst, cstH, cstW])
  have hch := hP.ch
  rw [g26, ← hd] at hch
  refine (rows_before h.toGood hQ.2.g71 (m := 2) (by omega) hch hQ.1.rows).ext (m := 2) fun j hj i hi ↦ ?_
  have hk := hA1.m.known _ (of_decide_eq_true (List.all_eq_true.mp r774 j (List.mem_range.mpr (by omega)))) i hi
  have hbs : (c774.envAt k g1 st1.data).base 14 = x.E.rowsP + BitVec.ofNat 64 (96 * (1024 * t + 2 * p)) := (hP.low 71 (by decide)).trans hQ.2.g71
  rw [hbs, BitVec.add_assoc, ← BitVec.ofNat_add] at hk
  have hv : g1 (216 + j) = rowW (x.src.row (1024 * t + 2 * p + j / 12)) (j % 12) := by
    have h3 := outC_rows (den_D g0) hP.tab o774 (i := j) hj
    have hj2 : j / 12 = 0 ∨ j / 12 = 1 := by omega
    rcases hj2 with e | e
    · rw [e] at h3 ⊢
      exact h3.trans (congrArg (rowW · _) hr0)
    · rw [e] at h3 ⊢
      exact h3.trans (congrArg (rowW · _) hr1)
  exact hk.trans (congrArg (fun v ↦ some (Sym.byteOf v i)) hv)

/-- **A pair of rows**, to the next pair, or past the pairs. -/
theorem s150 (hp : Placed code k) (h : Hyp x A) (hl : Lift tr x.Rd x.Wr) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 x.fsz x.Out noH c150 (P150 x A t p) g st) : Eventually tr (fun st' ↦
      (p + 1 < chunkLen x.n t / 2 ∧ AtC k x c150 (P150 x A t (p + 1)) st') ∨ (p + 1 = chunkLen x.n t / 2 ∧ AtC k x c780 (P780 x A t) st')) st := by
  refine Eventually.bindR (enter hp h hl hA) fun st0 ⟨_, hA0⟩ ↦ ?_
  obtain ⟨g0, hA0, hE0, hE1⟩ := names h hA0
  have hQ := hA0.p
  have hO := hQ.objs h
  have hn := h.nums hQ.1.t2
  have hpp := hQ.1.hp
  refine Eventually.bindR (pairRun (d0 := st0.data.dmem) hp h hl hO (withP hA0 ⟨hQ.1.keep, fun _ _ ↦ rfl, look_nil, .refl _ _⟩)) fun st1 ⟨g1, hA1⟩ ↦ ?_
  have hP := hA1.p
  have l : ∀ j, j < 200 → g1 j = g0 j := hP.low
  obtain ⟨ha, hx, hb, hrows⟩ := pair_end h hQ rfl hE0 hE1 hA1
  have hB : Base x A g1 st1.data := ⟨hP.keep, (hO.of_eq hP.low).cs, (hO.of_eq hP.low).tag⟩
  have hR1 := h.regsP (by decide) (hO.of_eq hP.low) (B := c774) (by decide +kernel)
  have vv : ∀ {j : Nat} {v : BitVec 64}, g1 j = v → (Sym.var j).eval (c774.envAt k g1 st1.data) = v := fun h ↦ h
  have e67 := pv_add (vv ((l 67 (by decide)).trans hQ.1.g67)) (nv_lit 192)
  have e63 := vv ((l 63 (by decide)).trans hQ.1.g63)
  have ev := loop_cond (p := p) (e67.trans (congrArg _ (num_eq (show _ = 96 * (1024 * t) + 192 * (p + 1) by omega)))) e63 (by omega) hpp
  refine At2.walkR hl hp hA1 (hR1.cutIn h.toGood hA1.fixed) w774 ⟨trivial, trivial, trivial⟩ ⟨?_, ?_, trivial⟩
  · rintro st2 ⟨hm, hc, hpc⟩
    have hne : p + 1 ≠ chunkLen x.n t / 2 := by simpa using ev.symm.trans hc.1
    have hlt : p + 1 < chunkLen x.n t / 2 := by omega
    refine .done _ (.inl ⟨hlt, _, h.edgeS (B := c150) hA1 hB hR1 hm hpc k774_150 (by decide +kernel) (by decide +kernel) fun hB' hN ↦ ?_⟩)
    exact { hB' with
      g62 := (l 62 (by decide)).trans hQ.1.g62, g57 := (l 57 (by decide)).trans hQ.1.g57, g56 := (l 56 (by decide)).trans hQ.1.g56
      g58 := (l 58 (by decide)).trans hQ.1.g58, g59 := (l 59 (by decide)).trans hQ.1.g59
      t1 := hQ.1.t1, t2 := hQ.1.t2, g54 := (l 54 (by decide)).trans hQ.1.g54, g61 := (l 61 (by decide)).trans hQ.1.g61, g64 := (l 64 (by decide)).trans hQ.1.g64
      hp := hlt
      accR := fun i hi ↦ by have := ha i hi; interval_cases i <;> exact this
      accS := fun i hi ↦ by have := hb i hi; interval_cases i <;> exact this
      rows := by rw [show rowChunk * t + 2 * (p + 1) = 1024 * t + 2 * p + 2 by unfold rowChunk; omega]; exact hN _ hrows
      g63 := (l 63 (by decide)).trans hQ.1.g63
      g65 := (nv_add (vv ((l 65 (by decide)).trans hQ.1.g65)) (nv_lit 4)).trans (num_eq (by omega))
      g66 := (nv_add (vv ((l 66 (by decide)).trans hQ.1.g66)) (nv_lit 192)).trans (num_eq (by omega))
      g67 := e67.trans (congrArg _ (num_eq (by omega))) }
  · rintro st2 ⟨hm, hc, hpc⟩
    have heq : p + 1 = chunkLen x.n t / 2 := by simpa using ev.symm.trans hc.1
    have ea : accAt x (t + 1) = pairAt x t (p + 1) := by rw [accAt_succ hQ.1.t1, heq]
    refine .done _ (.inr ⟨heq, _, h.edgeS (B := c780) hA1 hB hR1 hm hpc k774_780 (by decide +kernel) (by decide +kernel) fun hB' hN ↦ ?_⟩)
    exact { hB' with
      g62 := (l 62 (by decide)).trans hQ.1.g62, g57 := (l 57 (by decide)).trans hQ.1.g57, g56 := (l 56 (by decide)).trans hQ.1.g56
      g58 := (l 58 (by decide)).trans hQ.1.g58, g59 := (l 59 (by decide)).trans hQ.1.g59
      t1 := hQ.1.t1, t2 := hQ.1.t2, g54 := (l 54 (by decide)).trans hQ.1.g54, g61 := (l 61 (by decide)).trans hQ.1.g61, g64 := (l 64 (by decide)).trans hQ.1.g64
      accR := fun i hi h0 ↦ by rw [ea]; have := hx i hi; interval_cases i <;> exact this
      accS := fun i hi ↦ by rw [ea]; have := hb i hi; interval_cases i <;> exact this
      rows := by rw [show rowChunk * t + 2 * (chunkLen x.n t / 2) = 1024 * t + 2 * p + 2 by unfold rowChunk; omega]; exact hN _ hrows }

end

end ProverX64V3Clmul.KeccakGkr.RowsSums.C1
