module

public import ProverX64V3Clmul.KeccakGkr.RowsSums.Loop12
public import Elf.X64.Sym.Div
public import ProverX64V3Clmul.KeccakGkr.RowsSums.ChunkEval
import all ProverX64V3Clmul.KeccakGkr.RowsSums.Ctl12

/-!
# `Closure12`: the start of a chunk

`s96`: the chunks' count is `⌈n / 1024⌉` (the division, of `64` bits, or of `32` bits when `n` is below `2 ^ 32`), so the claim's chunk `t` is one of
them; its rows are from `96 · 1024 t` on, `min 1024 (n - 1024 t)` of them; to its first pair, or past its pairs if it has a single row.
-/

namespace ProverX64V3Clmul.KeccakGkr.RowsSums.C12

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift)
open ProverX64V3Clmul.KeccakGkr.OpenRowsAndSumsClosure12 (code)
open ProverAsm.Bus.X64.Sort (ev_eq)

public section

variable [Host] {x : Cx} {A : OpenAddrs} {I : OpenIn} {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop} {t : Nat}

omit [Host] in
/-- The division's ghosts are not the chunk's. -/
theorem P96.set [Kraken.Labels] {g g' : Nat → BitVec 64} {d : MachineData} (hP : P96 x A I t g d) (e : ∀ j, j ≠ 86 → j ≠ 87 → g' j = g j) :
    P96 x A I t g' d where
  keep := hP.keep
  cs := hP.cs.keep fun p hp ↦ by
    have hk : (cstS x A I).map (·.1) ++ [80] = keysS := rfl
    have : p.1 ∈ keysS := by rw [← hk]; exact List.mem_append_left _ (List.mem_map_of_mem hp)
    have hb : ∀ j ∈ keysS, j ≠ 86 ∧ j ≠ 87 := by decide
    exact e _ (hb _ this).1 (hb _ this).2
  tag := (e 80 (by decide) (by decide)).symm ▸ hP.tag
  g62 := (e 62 (by decide) (by decide)).trans hP.g62
  g57 := (e 57 (by decide) (by decide)).trans hP.g57
  g56 := (e 56 (by decide) (by decide)).trans hP.g56
  g58 := (e 58 (by decide) (by decide)).trans hP.g58
  g59 := (e 59 (by decide) (by decide)).trans hP.g59
  g60 := (e 60 (by decide) (by decide)).trans hP.g60
  t1 := hP.t1
  t2 := hP.t2
  accR i hi h0 := (e _ (by omega) (by omega)).trans (hP.accR i hi h0)
  accS i hi := (e _ (by omega) (by omega)).trans (hP.accS i hi)
  rows := hP.rows

/-- What a chunk's start comes to. -/
@[expose] def AfterHead (k : Nat) (x : Cx) (A : OpenAddrs) (I : OpenIn) (t : Nat) (st : MachineState) : Prop :=
  (0 < chunkLen x.n t / 2 ∧ AtC k x c159 (P159 x A I t 0) st) ∨ (chunkLen x.n t / 2 = 0 ∧ AtC k x c705 (P705 x A I t) st)

/-- **After the division**, at `B`, `c111` or `c131`. -/
theorem afterDivS (h : Hyp x A I) {B : Cut2} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k x.m0 x.fsz x.Out noH B (P111 x A I t) g st) (hR : Regs x B g) {S : SState} (hm : Match (B.envAt k g st.data) S st1.data) :
    ((SBool.cmp .ult .W64 (.var 62) cntS).eval (B.envAt k g st.data) = true) ∧
    ((SBool.cmp .eq .W64 prsS (.lit 0)).eval (B.envAt k g st.data) = decide (chunkLen x.n t / 2 = 0)) ∧
    (∀ {σ : List (Nat × Sym)}, σ = g111_705 ∨ σ = g131_705 → st1.pc = Host.addrOf (k + c705.i) → edgeC σ B c705 16 S limF limF [] = true →
      chunkLen x.n t / 2 = 0 → AtC k x c705 (P705 x A I t) st1) ∧
    (∀ {σ : List (Nat × Sym)}, σ = g111_159 ∨ σ = g131_159 → st1.pc = Host.addrOf (k + c159.i) → edgeC σ B c159 16 S limF limF [] = true →
      0 < chunkLen x.n t / 2 → AtC k x c159 (P159 x A I t 0) st1) := by
  have hP := hA.p
  have hB := hP.toBase
  have hn := h.nums hP.t2
  have hle := h.le
  have h35 : (B.envAt k g st.data).vars 35 = BitVec.ofNat 64 x.n := hB.cs (35, BitVec.ofNat 64 x.n) (by simp [cstS, cst, cstH, cstW])
  have h33 : (B.envAt k g st.data).vars 33 = x.E.rowsP := hB.cs (33, x.E.rowsP) (by simp [cstS, cst, cstH, cstW])
  have h62 : (B.envAt k g st.data).vars 62 = BitVec.ofNat 64 t := hP.g62
  have hT := cntS_ev (E := B.envAt k g st.data) hP.g86 hP.g87 hn.1 (by omega)
  have hlen := lenS_ev h35 h62 hn.1 hn.2.1
  have hprs := prsS_ev h35 h62 hn.1 hn.2.1
  have hrow := rowS_ev h33 h62
  have hTl : tasks x.n < 2 ^ 64 := by have := hn.1; unfold tasks rowChunk; omega
  refine ⟨(nv_lt (a := .var 62) h62 hT (by have := hP.t2; omega) hTl).trans (decide_eq_true (by have := hP.t2; omega)),
    nv_eq hprs (nv_lit 0) (by omega) (by decide), fun {σ} hσ hpc hok h0 ↦ ?_, fun {σ} hσ hpc hok h0 ↦ ?_⟩
  · refine ⟨_, h.edgeS (B := c705) hA hB hR hm hpc hok (by decide +kernel) (by rcases hσ with rfl | rfl <;> decide +kernel) fun hB' hN ↦ ?_⟩
    have ea : accAt x (t + 1) = accAt x t := by rw [accAt_succ hP.t1, h0, pairAt_zero]
    have hN' := hN _ hP.rows
    rcases hσ with rfl | rfl <;>
    exact { hB' with
      t1 := hP.t1, t2 := hP.t2, g62 := hP.g62, g57 := hP.g57, g56 := hP.g56, g58 := hP.g58, g59 := hP.g59, g60 := hP.g60
      g54 := hrow, g64 := hlen
      g61 := (nv_add hprs (nv_mul hprs 2)).trans (num_eq (by omega))
      accR := fun i hi h0 ↦ by rw [ea]; have := hP.accR i hi h0; interval_cases i <;> exact this
      accS := fun i hi ↦ by rw [ea]; have := hP.accS i hi; interval_cases i <;> exact this
      rows := by rw [h0]; exact hN' }
  · refine ⟨_, h.edgeS (B := c159) hA hB hR hm hpc hok (by decide +kernel) (by rcases hσ with rfl | rfl <;> decide +kernel) fun hB' hN ↦ ?_⟩
    have hN' := hN _ hP.rows
    rcases hσ with rfl | rfl <;>
    exact { hB' with
      t1 := hP.t1, t2 := hP.t2, g62 := hP.g62, g57 := hP.g57, g56 := hP.g56, g58 := hP.g58, g59 := hP.g59, g60 := hP.g60, hp := h0
      g54 := hrow, g64 := hlen
      g61 := (nv_add hprs (nv_mul hprs 2)).trans (num_eq (by omega))
      g63 := (pv_add hrow (nv_shl (nv_add hprs (nv_mul hprs 2)) (by decide))).trans (congrArg _ (num_eq (by omega)))
      g65 := rfl, g66 := rfl
      accR := fun i hi ↦ by
        rcases Nat.eq_zero_or_pos i with rfl | h1
        · exact hP.accS 0 (by decide)
        · have := hP.accR i hi h1
          interval_cases i <;> exact this
      accS := fun i hi ↦ by have := hP.accS i hi; interval_cases i <;> exact this
      rows := hN' }

/-- **The division** at `A'`, to `B`, the next directive. -/
theorem divX (h : Hyp x A I) (hl : Lift tr x.Rd x.Wr) {g : Nat → BitVec 64} {st : MachineState} {A' B : Cut2}
    (hA : At2 k x.m0 x.fsz x.Out noH A' (P96 x A I t) g st) (hrA : regsC fsz A' rosS [(26, 104)] = true) (hrB : regsC fsz B rosS [(26, 104)] = true)
    (hi : B.i = A'.i + 1) (hok : edgeC [] A' B 16 (afterDiv 86 87 A'.S) limF limF [] = true) (hrs : A'.rs.all (fun p ↦ decide (p.1 < 86)) = true)
    (f1 : stFree (some 86) A'.S = true) (f2 : stFree (some 87) A'.S = true) {w : Width} (hw : w = .W32 ∨ w = .W64)
    (hin : [divDir w .rdi].IsInfixAt Host.prog (k + A'.i)) (hdx : low w (st.data.regs.get64 .rdx) = 0)
    (hax : (low w (st.data.regs.get64 .rax)).toNat = x.n) (hdi : (low w (st.data.regs.get64 .rdi)).toNat = 1024) :
    Eventually tr (AtC k x B (P111 x A I t)) st := by
  have hset : ∀ {g : Nat → BitVec 64} {d : MachineData} {j : Nat} {v : BitVec 64}, j = 86 ∨ j = 87 → P96 x A I t g d → P96 x A I t (setG g j v) d :=
    fun hj hP ↦ hP.set fun i h1 h2 ↦ setG_ne (by omega)
  refine div1024 hl hA hi hrs f1 f2 hw hin hdx hax hdi hset fun {g' st1} h2 g86 g87 hm1 hpc1 ↦ ?_
  have hB := h2.p.toBase
  exact ⟨_, h.edgeS (B := B) h2 hB (h.regsS hB.cs hrA) hm1 hpc1 hok hrB (by decide +kernel) fun hB' hN ↦
    { hB' with
      t1 := h2.p.t1, t2 := h2.p.t2, g62 := h2.p.g62, g57 := h2.p.g57, g56 := h2.p.g56, g58 := h2.p.g58, g59 := h2.p.g59, g60 := h2.p.g60
      accR := h2.p.accR, accS := h2.p.accS, rows := hN _ h2.p.rows, g86 := g86, g87 := g87 }⟩

/-- **The start of a chunk.** -/
theorem s96 (hp : Placed code k) (h : Hyp x A I) (hl : Lift tr x.Rd x.Wr) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 x.fsz x.Out noH c96 (P96 x A I t) g st) : Eventually tr (AfterHead k x A I t) st := by
  have hP := hA.p
  have hB := hP.toBase
  have hR := h.regsS hB.cs (B := c96) (by decide +kernel)
  have hn := h.nums hP.t2
  have h35 : g 35 = BitVec.ofNat 64 x.n := hB.cs (35, BitVec.ofNat 64 x.n) (by simp [cstS, cst, cstH, cstW])
  have next : ∀ {B : Cut2} {S : SState} {st1 : MachineState}, Match (c96.envAt k g st.data) S st1.data → st1.pc = Host.addrOf (k + B.i) →
      edgeC [] c96 B 16 S limF limF [] = true → regsC fsz B rosS [(26, 104)] = true →
      At2 k x.m0 x.fsz x.Out noH B (P96 x A I t) (gOf [] (c96.envAt k g st.data)) st1 := fun hm hpc hok hr ↦
    h.edgeS hA hB hR hm hpc hok hr (by decide +kernel) fun hB' hN ↦ { hB' with
      t1 := hP.t1, t2 := hP.t2, g62 := hP.g62, g57 := hP.g57, g56 := hP.g56, g58 := hP.g58, g59 := hP.g59, g60 := hP.g60
      accR := hP.accR, accS := hP.accS, rows := hN _ hP.rows }
  have hn' : (BitVec.ofNat 64 x.n).toNat = x.n := by rw [BitVec.toNat_ofNat]; omega
  refine At2.walkR hl hp hA (hR.cutIn h.toGood hA.fixed) w96 ⟨trivial, trivial, trivial⟩ ⟨?_, ?_, trivial⟩
  · -- `n` below `2 ^ 32`
    rintro st1 ⟨hm, hc, hpc⟩
    have h2 := next (B := c130) hm hpc k96_130 (by decide +kernel)
    have h32 : x.n < 2 ^ 32 := by
      have hc := hc.1
      exact n32_of (E := c96.envAt k g st.data) h35 (by omega) hc
    refine Eventually.bindR (divX (B := c131) h hl h2 (by decide +kernel) (by decide +kernel) rfl k130 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (.inl rfl) (placed_infix hp (by decide +kernel)) ?_ ?_ ?_) fun st2 ⟨g2, h3⟩ ↦ ?_
    · rw [reg_at h2 (r := .rdx) (v := .lit 0) (by decide +kernel)]; rfl
    · rw [reg_at h2 (r := .rax) (v := .un .trunc .W32 (.var 35)) (by decide +kernel)]
      show (low .W32 (UnOp.apply .trunc .W32 (g 35))).toNat = _
      rw [h35]
      simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    · rw [reg_at h2 (r := .rdi) (v := .lit 1024) (by decide +kernel)]; rfl
    · have hR3 := h.regsS h3.p.cs (B := c131) (by decide +kernel)
      refine At2.walkR hl hp h3 (hR3.cutIn h.toGood h3.fixed) w131 ⟨trivial, trivial, trivial, trivial⟩ ⟨?_, ?_, ?_, trivial⟩
      · rintro st3 ⟨hm3, hc3, hpc3⟩
        obtain ⟨-, a2, a3, -⟩ := afterDivS h h3 hR3 hm3
        have h0 : chunkLen x.n t / 2 = 0 := of_decide_eq_true (a2.symm.trans hc3.1)
        exact .done _ (.inr ⟨h0, a3 (.inr rfl) hpc3 k131_705 h0⟩)
      · rintro st3 ⟨hm3, hc3, hpc3⟩
        obtain ⟨-, a2, -, a4⟩ := afterDivS h h3 hR3 hm3
        have h0 : 0 < chunkLen x.n t / 2 := Nat.pos_of_ne_zero (of_decide_eq_false (a2.symm.trans hc3.1))
        exact .done _ (.inl ⟨h0, a4 (.inr rfl) hpc3 k131_159 h0⟩)
      · rintro st3 ⟨hm3, hc3, -⟩
        obtain ⟨a1, -⟩ := afterDivS h h3 hR3 hm3
        exact absurd (a1.symm.trans hc3.1) (by decide)
  · rintro st1 ⟨hm, -, hpc⟩
    have h2 := next (B := c110) hm hpc k96_110 (by decide +kernel)
    refine Eventually.bindR (divX (B := c111) h hl h2 (by decide +kernel) (by decide +kernel) rfl k110 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (.inr rfl) (placed_infix hp (by decide +kernel)) ?_ ?_ ?_) fun st2 ⟨g2, h3⟩ ↦ ?_
    · rw [reg_at h2 (r := .rdx) (v := .lit 0) (by decide +kernel)]; rfl
    · rw [reg_at h2 (r := .rax) (v := .var 35) (by decide +kernel)]
      show (low .W64 (g 35)).toNat = _
      rw [h35, low_W64, hn']
    · rw [reg_at h2 (r := .rdi) (v := .lit 1024) (by decide +kernel)]; rfl
    · have hR3 := h.regsS h3.p.cs (B := c111) (by decide +kernel)
      refine At2.walkR hl hp h3 (hR3.cutIn h.toGood h3.fixed) w111 ⟨trivial, trivial, trivial, trivial⟩ ⟨?_, ?_, ?_, trivial⟩
      · rintro st3 ⟨hm3, hc3, -⟩
        obtain ⟨a1, -⟩ := afterDivS h h3 hR3 hm3
        exact absurd ((congrArg (!·) a1).symm.trans hc3.1) (by decide)
      · rintro st3 ⟨hm3, hc3, hpc3⟩
        obtain ⟨-, a2, a3, -⟩ := afterDivS h h3 hR3 hm3
        have h0 : chunkLen x.n t / 2 = 0 := of_decide_eq_true (a2.symm.trans hc3.1)
        exact .done _ (.inr ⟨h0, a3 (.inl rfl) hpc3 k111_705 h0⟩)
      · rintro st3 ⟨hm3, hc3, hpc3⟩
        obtain ⟨-, a2, -, a4⟩ := afterDivS h h3 hR3 hm3
        have h0 : 0 < chunkLen x.n t / 2 := Nat.pos_of_ne_zero (of_decide_eq_false (a2.symm.trans hc3.1))
        exact .done _ (.inl ⟨h0, a4 (.inl rfl) hpc3 k111_159 h0⟩)

end

end ProverX64V3Clmul.KeccakGkr.RowsSums.C12
