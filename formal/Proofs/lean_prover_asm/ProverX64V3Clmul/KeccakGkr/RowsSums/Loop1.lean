module

public import ProverX64V3Clmul.KeccakGkr.RowsSums.Inv1
public import ProverX64V3Clmul.KeccakGkr.RowsSums.ChunkEval
import all ProverX64V3Clmul.KeccakGkr.RowsSums.Ctl1

/-!
# `Closure1`: the loop over the claim's chunks

`s45`, `s78`: to a chunk's start, or to the claim's end; `s89`: the chunk's rows' address and count (the division `n / 1024`), to its first pair or
past its pairs; `s780`: past the pairs, to the last single row or the chunk's end; `s1035`: the return.
-/

namespace ProverX64V3Clmul.KeccakGkr.RowsSums.C1

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift)
open ProverX64V3Clmul.KeccakGkr.OpenRowsAndSumsClosure1 (code)

public section

variable [Host] {x : Cx} {A : PairsIn} {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop}

omit [Host] in
theorem Hyp.nums [Kraken.Labels] (h : Hyp x A) {t : Nat} (ht : t < x.c.stop) : 96 * x.n < 2 ^ 64 ∧ 1024 * t < x.n ∧ 0 < chunkLen x.n t ∧
    chunkLen x.n t ≤ 1024 ∧ 1024 * t + chunkLen x.n t ≤ x.n ∧ (t + 1 < x.c.stop → chunkLen x.n t = 1024) ∧
    (chunkLen x.n t = if 1024 ≤ x.n - 1024 * t then 1024 else x.n - 1024 * t) := h.toGood.nums ht

/-- The next chunk's offsets, from the claim's first chunk. -/
theorem s45 (hp : Placed code k) (h : Hyp x A) (hl : Lift tr x.Rd x.Wr) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 x.fsz x.Out noH c45 (P45 x A) g st) : Eventually tr (AtC k x c89 (P89 x A x.c.start)) st := by
  have hB := hA.p.toBase
  have hR := h.regsS hB.cs (B := c45) (by decide +kernel)
  have h4 : g 4 = BitVec.ofNat 64 x.c.start := h.toGood.start_eq hA.fixed
  refine At2.walkR hl hp hA (hR.cutIn h.toGood hA.fixed) w45 ⟨trivial, trivial⟩ ⟨?_, trivial⟩
  rintro st1 ⟨hm, -, hpc⟩
  refine .done _ ⟨_, h.edgeS (B := c89) hA hB hR hm hpc k45_89 (by decide +kernel) (by decide +kernel) fun hB' _ ↦ ?_⟩
  have e4 : (Sym.var 4).eval (c45.envAt k g st.data) = BitVec.ofNat 64 x.c.start := h4
  have o1 : ∀ {y z : Nat}, y = z → BitVec.ofNat 64 y = BitVec.ofNat 64 z := fun h ↦ by rw [h]
  have hs := hA.p.acc
  refine { hB' with
    t1 := Nat.le_refl _, t2 := h.st, rows := .zero (Nat.le_refl _), accS := fun i hi ↦ by have := hs i hi; interval_cases i <;> exact this
    accR := fun i hi h0 ↦ ?_, g62 := e4
    g57 := (nv_add (nv_shl e4 (by decide)) (nv_mul (nv_shl e4 (by decide)) 2)).trans (o1 (by omega))
    g56 := (nv_shl e4 (by decide)).trans (o1 (by omega))
    g58 := (nv_add (nv_shl e4 (by decide)) (nv_lit 1)).trans (o1 (by omega))
    g59 := (nv_add (nv_lit 188) (nv_add (nv_shl e4 (by decide)) (nv_mul (nv_shl e4 (by decide)) 2))).trans (o1 (by omega)) }
  have hi := hs i hi
  interval_cases i <;> first
    | exact hi
    | exact (halves_sound (env := c45.envAt k g st.data) (.var _)).trans hi

/-- The end of a chunk. -/
theorem s78 (hp : Placed code k) (h : Hyp x A) (hl : Lift tr x.Rd x.Wr) {t : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 x.fsz x.Out noH c78 (P78 x A t) g st) : Eventually tr (fun st' ↦
      (t + 1 = x.c.stop ∧ AtC k x c1035 (P1035 x A) st') ∨ (t + 1 < x.c.stop ∧ AtC k x c89 (P89 x A (t + 1)) st')) st := by
  have hP := hA.p
  have hB := hP.toBase
  have hR := h.regsS hB.cs (B := c78) (by decide +kernel)
  have hn := h.nums hP.t2
  have hle := h.le
  have h55 : g 55 = BitVec.ofNat 64 x.c.stop := hB.cs (55, BitVec.ofNat 64 x.c.stop) (by simp [cstS, cst, cstH, cstW])
  have hstop : x.c.stop < 2 ^ 64 := h.rdx ▸ (reg x.m0 .rdx).isLt
  have o1 : ∀ {y z : Nat}, y = z → BitVec.ofNat 64 y = BitVec.ofNat 64 z := fun h ↦ by rw [h]
  have vv : ∀ {j : Nat} {v : BitVec 64}, g j = v → (Sym.var j).eval (c78.envAt k g st.data) = v := fun h ↦ h
  have ev {b : Bool} (hc : SBool.eval (c78.envAt k g st.data) (.cmp .eq .W64 (.bin .add .W64 (.var 62) (.lit 1)) (.var 55)) = b) :
      b = decide (t + 1 = x.c.stop) :=
    hc.symm.trans (nv_eq (nv_add (vv hP.g62) (nv_lit 1)) (vv h55) (by have := hP.t2; omega) hstop)
  refine At2.walkR hl hp hA (hR.cutIn h.toGood hA.fixed) w78 ⟨trivial, trivial, trivial⟩ ⟨?_, ?_, trivial⟩
  · rintro st1 ⟨hm, hc, hpc⟩
    have ht : t + 1 = x.c.stop := of_decide_eq_true (ev hc.1).symm
    refine .done _ (.inl ⟨ht, _, h.edgeS (B := c1035) hA hB hR hm hpc k78_1035 (by decide +kernel) (by decide +kernel) fun hB' hN ↦ ?_⟩)
    refine { hB' with accS := ht ▸ hP.accS, rows := ?_ }
    rw [show min (rowChunk * x.c.stop) x.n = rowChunk * t + chunkLen x.n t by
      rw [← ht]; unfold chunkLen rowChunk; omega]
    exact hN _ hP.rows
  · rintro st1 ⟨hm, hc, hpc⟩
    have ht : ¬ t + 1 = x.c.stop := of_decide_eq_false (ev hc.1).symm
    have h2 := hP.t2
    have ht' : t + 1 < x.c.stop := by omega
    refine .done _ (.inr ⟨ht', _, h.edgeS (B := c89) hA hB hR hm hpc k78_89 (by decide +kernel) (by decide +kernel) fun hB' hN ↦ ?_⟩)
    refine { hB' with
      t1 := Nat.le_succ_of_le hP.t1, t2 := ht'
      accS := fun i hi ↦ by have := hP.accS i hi; interval_cases i <;> exact this
      accR := fun i hi h0 ↦ by have := hP.accR i hi h0; interval_cases i <;> exact this
      rows := ?_
      g62 := nv_add (vv hP.g62) (nv_lit 1)
      g57 := (nv_add (nv_lit 196608) (vv hP.g57)).trans (o1 (by omega))
      g56 := (nv_add (nv_lit 2048) (vv hP.g56)).trans (o1 (by omega))
      g58 := (nv_add (nv_lit 2048) (vv hP.g58)).trans (o1 (by omega))
      g59 := (nv_add (nv_lit 98304) (vv hP.g59)).trans (o1 (by omega)) }
    rw [show rowChunk * (t + 1) = rowChunk * t + chunkLen x.n t by rw [hn.2.2.2.2.2.1 ht']; rfl]
    exact hN _ hP.rows

/-- **The return.** -/
theorem s1035 (hp : Placed code k) (h : Hyp x A) (hl : Lift tr x.Rd x.Wr) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 x.fsz x.Out noH c1035 (P1035 x A) g st) : Eventually tr (fun st' ↦ st'.pc = retOf x.m0 ∧ rspOf st'.data = rspOf x.m0 + 8#64 ∧
      Saved x.m0 st'.data ∧ Keep x st'.data ∧ ∀ q, x.Own q → st'.data.dmem.get? q = (rsEff x.E x.T x.src.row x.n x.c x.m0.dmem).get? q) st := by
  have hP := hA.p
  have hB := hP.toBase
  have hR := h.regsS hB.cs (B := c1035) (by decide +kernel)
  refine At2.walkR hl hp hA (hR.cutIn h.toGood hA.fixed) w1035 ⟨trivial, trivial⟩ ⟨?_, trivial⟩
  rintro st1 ⟨hm, -, hpc⟩
  have hx : exitOk x.fsz c1035.toCut w1035.S0 (.var 16) limF = true := by rw [h.hfsz]; exact kX
  obtain ⟨e1, e2, e3, -⟩ := hA.exit hm hpc hx
  have hw : writesWithin w1035.S0 limF = true := by
    have := kX; simp only [exitOk, Bool.and_eq_true] at this; exact this.2
  obtain ⟨hK, hs⟩ := h.leafS hA hR hm hw
  refine .done _ ⟨e1, e2, e3, hK hB.keep, fun q hq ↦ claim_end h.toGood (h.rowsF hs hP.rows) hB.tag ⟨fun i hi ↦ ?_, fun j hj i hi ↦ ?_⟩ hq⟩
  all_goals
    have g26 : g 26 = x.sl := hB.cs (26, x.sl) (by simp [cstS, cst, cstH, cstW])
    have hb : (c1035.envAt k g st.data).base 10 = x.sl := g26
    have hso : ∀ o < 104, st1.data.dmem.get? (x.sl + BitVec.ofNat 64 o) = st.data.dmem.get? (x.sl + BitVec.ofNat 64 o) := fun o ho ↦
      hs _ fun hc ↦ (h.toGood.own (h.toGood.slotW.2.2 o ho)).2.1 (LibcWitness.scratch_scratchRet hc)
  · rw [hso i (by omega)]
    have := hA.m.known ⟨10, 0, 8, .var 80⟩ (by decide) i hi
    rw [hb, Nat.zero_add] at this
    exact this
  · rw [hso _ (by omega)]
    have := hA.m.known ⟨10, 8 + 8 * j, 8, .var (180 + j)⟩ (by interval_cases j <;> decide) i hi
    rw [hb] at this
    rw [← hP.accS j hj]
    exact this

end

end ProverX64V3Clmul.KeccakGkr.RowsSums.C1
