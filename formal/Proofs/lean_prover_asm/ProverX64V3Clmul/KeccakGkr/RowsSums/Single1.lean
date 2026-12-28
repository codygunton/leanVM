module

public import ProverX64V3Clmul.KeccakGkr.RowsSums.Pairs1
import all ProverX64V3Clmul.KeccakGkr.RowsSums.Ctl1
import all ProverX64V3Clmul.KeccakGkr.RowsSums.Odd1

/-!
# `Closure1`: the last single row of a chunk

`s806`: the row; `s780`: past a chunk's pairs, to it or to the chunk's end.
-/

namespace ProverX64V3Clmul.KeccakGkr.RowsSums.C1

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift)
open ProverX64V3Clmul.KeccakGkr.OpenRowsAndSumsClosure1 (code)
open ProverAsm.Commit.X64.RunLayers (At2.learnAll)

public section

variable [Host] {x : Cx} {A : PairsIn} {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop} {t s : Nat}

/-- **What the single row's code leaves**: the rows with it. -/
theorem odd_end (h : Hyp x A) {d0 : DataMem} {g0 g1 : Nat → BitVec 64} {d : MachineData} {st1 : MachineState} (hQ : Q813 x A t s g0 d) (hd : d.dmem = d0)
    (hE0 : Els A g0 s 0) (hA1 : At2 k x.m0 x.fsz x.Out noH c1028 (PB x (elG g0) 71 1 d0 g0 e1028) g1 st1) : RowsTo x st1.data.dmem (s + 1) := by
  have hP := hA1.p
  have hn := h.nums hQ.1.t2
  have hs := hQ.1.hs
  unfold rowChunk at hs
  have hr0 : rowOf (elG g0) [24, 25, 26, 27] = x.src.row s := (row_el.1 hE0).trans (by rw [h.hsrc])
  have g26 : g0 26 = x.sl := hQ.1.cs (26, x.sl) (by simp [cstS, cst, cstH, cstW])
  have hch := hP.ch
  rw [g26, ← hd] at hch
  refine (rows_before h.toGood hQ.2.g71 (m := 1) (by omega) hch hQ.1.rows).ext (m := 1) fun j hj i hi ↦ ?_
  have hk := hA1.m.known _ (of_decide_eq_true (List.all_eq_true.mp r1028 j (List.mem_range.mpr (by omega)))) i hi
  have hbs : (c1028.envAt k g1 st1.data).base 14 = x.E.rowsP + BitVec.ofNat 64 (96 * s) := (hP.low 71 (by decide)).trans hQ.2.g71
  rw [hbs, BitVec.add_assoc, ← BitVec.ofNat_add] at hk
  have hv : g1 (200 + j) = rowW (x.src.row (s + j / 12)) (j % 12) := by
    have h3 := outC_rows (den_D g0) hP.tab o1028 (i := j) hj
    have e : j / 12 = 0 := by omega
    rw [e] at h3 ⊢
    exact h3.trans (congrArg (rowW · _) hr0)
  exact hk.trans (congrArg (fun v ↦ some (Sym.byteOf v i)) hv)

/-- **The last single row.** -/
theorem s806 (hp : Placed code k) (h : Hyp x A) (hl : Lift tr x.Rd x.Wr) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 x.fsz x.Out noH c806 (P806 x A t s) g st) : Eventually tr (AtC k x c78 (P78 x A t)) st := by
  refine Eventually.bindR (enterO hp h hl hA) fun st0 ⟨_, hA0⟩ ↦ ?_
  obtain ⟨g0, hA0, hE0⟩ := namesO h hA0
  have hQ := hA0.p
  have hO := hQ.objs h
  have hn := h.nums hQ.1.t2
  have hs := hQ.1.hs
  refine Eventually.bindR (oddRun (d0 := st0.data.dmem) hp h hl hO (withP hA0 ⟨hQ.1.keep, fun _ _ ↦ rfl, look_nil, .refl _ _⟩)) fun st1 ⟨g1, hA1⟩ ↦ ?_
  have hP := hA1.p
  have l : ∀ j, j < 200 → g1 j = g0 j := hP.low
  have hrows := odd_end h hQ rfl hE0 hA1
  have hB : Base x A g1 st1.data := ⟨hP.keep, (hO.of_eq hP.low).cs, (hO.of_eq hP.low).tag⟩
  have hR1 := h.regsP (by decide) (hO.of_eq hP.low) (B := c1028) (by decide +kernel)
  -- the loop runs once
  have ev {b : Bool} (hc : SBool.eval (c1028.envAt k g1 st1.data) (.not (.cmp .eq .W64 (ad (.lit 96) (.var 79)) (.var 88))) = b) : b = false := by
    rw [← hc]
    show (!SBool.eval _ _) = _
    have e1 : (ad (.lit 96) (.var 79)).eval (c1028.envAt k g1 st1.data) = x.E.rowsP + BitVec.ofNat 64 (96 + 96 * s) :=
      pv_add' (nv_lit 96) ((l 79 (by decide)).trans hQ.1.g79 : (Sym.var 79).eval (c1028.envAt k g1 st1.data) = _)
    have e2 : (Sym.var 88).eval (c1028.envAt k g1 st1.data) = _ := (l 88 (by decide)).trans hQ.1.g88
    rw [ProverAsm.Bus.X64.Sort.ev_eq, e1, e2, Nat.add_comm 96]
    simp
  refine At2.walkR hl hp hA1 (hR1.cutIn h.toGood hA1.fixed) w1028 ⟨trivial, trivial, trivial⟩ ⟨?_, ?_, trivial⟩
  · rintro st2 ⟨-, hc, -⟩
    exact absurd (ev hc.1) (by decide)
  · rintro st2 ⟨hm, -, hpc⟩
    refine .done _ ⟨_, h.edgeS (B := c78) hA1 hB hR1 hm hpc k1028_78 (by decide +kernel) (by decide +kernel) fun hB' hN ↦ ?_⟩
    exact { hB' with
      g62 := (l 62 (by decide)).trans hQ.1.g62, g57 := (l 57 (by decide)).trans hQ.1.g57, g56 := (l 56 (by decide)).trans hQ.1.g56
      g58 := (l 58 (by decide)).trans hQ.1.g58, g59 := (l 59 (by decide)).trans hQ.1.g59
      t1 := hQ.1.t1, t2 := hQ.1.t2
      accR := fun i hi h0 ↦ (l _ (by omega)).trans (hQ.1.accR i hi h0)
      accS := fun i hi ↦ (l _ (by omega)).trans (hQ.1.accS i hi)
      rows := by rw [← hs]; exact hN _ hrows }

/-- **Past a chunk's pairs.** -/
theorem s780 (hp : Placed code k) (h : Hyp x A) (hl : Lift tr x.Rd x.Wr) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 x.fsz x.Out noH c780 (P780 x A t) g st) :
    Eventually tr (fun st' ↦ AtC k x c78 (P78 x A t) st' ∨ ∃ s, AtC k x c806 (P806 x A t s) st') st := by
  have hP := hA.p
  have hB := hP.toBase
  have hR := h.regsS hB.cs (B := c780) (by decide +kernel)
  have hn := h.nums hP.t2
  have vv : ∀ {j : Nat} {v : BitVec 64}, g j = v → (Sym.var j).eval (c780.envAt k g st.data) = v := fun h ↦ h
  generalize hlen : chunkLen x.n t = m at hn
  have g64 := vv (hlen ▸ hP.g64)
  have g61 := vv (hlen ▸ hP.g61)
  have hc8 : (SBool.cmp .eq .W8 (.bin .and .W8 (.var 64) (.lit 1)) (.lit 0)).eval (c780.envAt k g st.data) = decide (m % 2 = 0) := by
    have := nv_and (w := .W8) (m := 1) g64 (by decide) (by decide)
    rw [Nat.and_one_is_mod] at this
    exact nv_eq8 this (nv_lit 0) (by omega) (by decide)
  refine At2.walkR hl hp hA (hR.cutIn h.toGood hA.fixed) w780 ⟨trivial, trivial, trivial⟩ ⟨?_, ?_, trivial⟩
  · rintro st1 ⟨hm, hc, hpc⟩
    have h0 : m % 2 = 0 := of_decide_eq_true (hc8.symm.trans hc.1)
    refine .done _ (.inl ⟨_, h.edgeS (B := c78) hA hB hR hm hpc k780_78 (by decide +kernel) (by decide +kernel) fun hB' hN ↦ ?_⟩)
    exact { hB' with
      g62 := hP.g62, g57 := hP.g57, g56 := hP.g56, g58 := hP.g58, g59 := hP.g59, t1 := hP.t1, t2 := hP.t2
      accR := hP.accR, accS := hP.accS
      rows := by
        have := hN _ hP.rows
        rwa [hlen, show 2 * (m / 2) = m by omega, ← hlen] at this }
  · rintro st1 ⟨hm, hc, hpc⟩
    have h1 : ¬ m % 2 = 0 := of_decide_eq_false (hc8.symm.trans hc.1)
    obtain ⟨-, k2⟩ := even_masks m (by omega)
    have e2 := nv_and (w := .W64) (m := 144115188075855870) g64 (by decide) (by decide)
    rw [k2] at e2
    have e79 := (pv_add' (nv_shl (nv_add e2 (nv_mul e2 2)) (n := 5) (by decide)) (vv hP.g54)).trans
      (congrArg _ (num_eq (show (2 * (m / 2) + 2 * (m / 2) * 2) * 2 ^ 5 + 96 * (1024 * t) = 96 * (1024 * t + 2 * (m / 2)) by omega)))
    refine .done _ (.inr ⟨1024 * t + 2 * (m / 2), _, h.edgeS (B := c806) hA hB hR hm hpc k780_806 (by decide +kernel) (by decide +kernel) fun hB' hN ↦ ?_⟩)
    exact { hB' with
      g62 := hP.g62, g57 := hP.g57, g56 := hP.g56, g58 := hP.g58, g59 := hP.g59, t1 := hP.t1, t2 := hP.t2
      hs := by rw [hlen]; unfold rowChunk; omega
      accR := fun i hi h0 ↦ by have := hP.accR i hi h0; interval_cases i <;> exact this
      accS := fun i hi ↦ by have := hP.accS i hi; interval_cases i <;> exact this
      rows := by
        have := hN _ hP.rows
        rwa [hlen] at this
      g76 := (nv_add (vv hP.g56) (nv_mul g61 4)).trans (num_eq (by omega))
      g77 := (nv_add (vv hP.g57) (nv_shl (nv_add g61 (nv_mul g61 2)) (n := 7) (by decide))).trans (num_eq (by omega))
      g78 := (nv_add (vv hP.g58) (nv_mul g61 4)).trans (num_eq (by omega))
      g79 := e79
      g88 := by
        refine Eq.trans (b := if (SBool.cmp .eq .W8 (.bin .and .W8 (.var 64) (.lit 1)) (.lit 0)).eval (c780.envAt k g st.data) then _ else _) rfl ?_
        rw [hc8]
        simp only [h1, decide_false, Bool.false_eq_true, ite_false]
        exact pv_add e79 (nv_lit 96) }

end

end ProverX64V3Clmul.KeccakGkr.RowsSums.C1
