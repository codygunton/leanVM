module

public import ProverX64V3Clmul.KeccakGkr.RowsSums.Loop1
public import Elf.X64.Sym.Div
public import ProverX64V3Clmul.KeccakGkr.RowsSums.ChunkEval
import all ProverX64V3Clmul.KeccakGkr.RowsSums.Ctl1

/-!
# `Closure1`: the start of a chunk

`s89`: the chunks' count is `⌈n / 1024⌉` (the division, of `64` bits, or of `32` bits when `n` is below `2 ^ 32`), so the claim's chunk `t` is one of
them; its rows are from `96 · 1024 t` on, `min 1024 (n - 1024 t)` of them; to its first pair, or past its pairs if it has a single row.
-/

namespace ProverX64V3Clmul.KeccakGkr.RowsSums.C1

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift)
open ProverX64V3Clmul.KeccakGkr.OpenRowsAndSumsClosure1 (code)
open ProverAsm.Bus.X64.Sort (ev_eq)

public section

variable [Host] {x : Cx} {A : PairsIn} {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop} {t : Nat}

omit [Host] in
/-- The division's ghosts are not the chunk's. -/
theorem P89.set [Kraken.Labels] {g g' : Nat → BitVec 64} {d : MachineData} (hP : P89 x A t g d) (e : ∀ j, j ≠ 86 → j ≠ 87 → g' j = g j) :
    P89 x A t g' d where
  keep := hP.keep
  cs := hP.cs.keep fun p hp ↦ by
    have hk : (cstS x A).map (·.1) ++ [80] = keysS := rfl
    have : p.1 ∈ keysS := by rw [← hk]; exact List.mem_append_left _ (List.mem_map_of_mem hp)
    have hb : ∀ j ∈ keysS, j ≠ 86 ∧ j ≠ 87 := by decide
    exact e _ (hb _ this).1 (hb _ this).2
  tag := (e 80 (by decide) (by decide)).symm ▸ hP.tag
  g62 := (e 62 (by decide) (by decide)).trans hP.g62
  g57 := (e 57 (by decide) (by decide)).trans hP.g57
  g56 := (e 56 (by decide) (by decide)).trans hP.g56
  g58 := (e 58 (by decide) (by decide)).trans hP.g58
  g59 := (e 59 (by decide) (by decide)).trans hP.g59
  t1 := hP.t1
  t2 := hP.t2
  accR i hi h0 := (e _ (by omega) (by omega)).trans (hP.accR i hi h0)
  accS i hi := (e _ (by omega) (by omega)).trans (hP.accS i hi)
  rows := hP.rows

/-- What a chunk's start comes to. -/
@[expose] def AfterHead (k : Nat) (x : Cx) (A : PairsIn) (t : Nat) (st : MachineState) : Prop :=
  (0 < chunkLen x.n t / 2 ∧ AtC k x c150 (P150 x A t 0) st) ∨ (chunkLen x.n t / 2 = 0 ∧ AtC k x c780 (P780 x A t) st)

/-- **After the division**, at `B`, `c103` or `c124`. -/
theorem afterDivS (h : Hyp x A) {B : Cut2} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k x.m0 x.fsz x.Out noH B (P103 x A t) g st) (hR : Regs x B g) {S : SState} (hm : Match (B.envAt k g st.data) S st1.data) :
    ((SBool.cmp .ult .W64 (.var 62) cntS).eval (B.envAt k g st.data) = true) ∧
    ((SBool.cmp .eq .W64 prsS (.lit 0)).eval (B.envAt k g st.data) = decide (chunkLen x.n t / 2 = 0)) ∧
    (∀ {σ : List (Nat × Sym)}, σ = g103_780 ∨ σ = g124_780 → st1.pc = Host.addrOf (k + c780.i) → edgeC σ B c780 13 S limF limF [] = true →
      chunkLen x.n t / 2 = 0 → AtC k x c780 (P780 x A t) st1) ∧
    (∀ {σ : List (Nat × Sym)}, σ = g103_150 ∨ σ = g124_150 → st1.pc = Host.addrOf (k + c150.i) → edgeC σ B c150 13 S limF limF [] = true →
      0 < chunkLen x.n t / 2 → AtC k x c150 (P150 x A t 0) st1) := by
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
  · refine ⟨_, h.edgeS (B := c780) hA hB hR hm hpc hok (by decide +kernel) (by rcases hσ with rfl | rfl <;> decide +kernel) fun hB' hN ↦ ?_⟩
    have ea : accAt x (t + 1) = accAt x t := by rw [accAt_succ hP.t1, h0, pairAt_zero]
    have hN' := hN _ hP.rows
    rcases hσ with rfl | rfl <;>
    exact { hB' with
      t1 := hP.t1, t2 := hP.t2, g62 := hP.g62, g57 := hP.g57, g56 := hP.g56, g58 := hP.g58, g59 := hP.g59
      g54 := hrow, g64 := hlen
      g61 := hprs
      accR := fun i hi h0 ↦ by rw [ea]; have := hP.accR i hi h0; interval_cases i <;> exact this
      accS := fun i hi ↦ by rw [ea]; have := hP.accS i hi; interval_cases i <;> exact this
      rows := by rw [h0]; exact hN' }
  · refine ⟨_, h.edgeS (B := c150) hA hB hR hm hpc hok (by decide +kernel) (by rcases hσ with rfl | rfl <;> decide +kernel) fun hB' hN ↦ ?_⟩
    have hN' := hN _ hP.rows
    rcases hσ with rfl | rfl <;>
    exact { hB' with
      t1 := hP.t1, t2 := hP.t2, g62 := hP.g62, g57 := hP.g57, g56 := hP.g56, g58 := hP.g58, g59 := hP.g59, hp := h0
      g54 := hrow, g64 := hlen
      g61 := hprs
      g63 := (pv_add hrow (nv_shl (nv_add hprs (nv_mul hprs 2)) (by decide))).trans (congrArg _ (num_eq (by omega)))
      g65 := (show _ = _ from hP.g56).trans (num_eq (by omega)), g66 := (show _ = _ from hP.g59).trans (num_eq (by omega)), g67 := hrow
      accR := fun i hi ↦ by
        rcases Nat.eq_zero_or_pos i with rfl | h1
        · exact hP.accS 0 (by decide)
        · have := hP.accR i hi h1
          interval_cases i <;> exact this
      accS := fun i hi ↦ by have := hP.accS i hi; interval_cases i <;> exact this
      rows := hN' }

/-- **The division** at `A'`, to `B`, the next directive. -/
theorem divX (h : Hyp x A) (hl : Lift tr x.Rd x.Wr) {g : Nat → BitVec 64} {st : MachineState} {A' B : Cut2}
    (hA : At2 k x.m0 x.fsz x.Out noH A' (P89 x A t) g st) (hrA : regsC fsz A' rosS [(26, 104)] = true) (hrB : regsC fsz B rosS [(26, 104)] = true)
    (hi : B.i = A'.i + 1) (hok : edgeC [] A' B 13 (afterDiv 86 87 A'.S) limF limF [] = true) (hrs : A'.rs.all (fun p ↦ decide (p.1 < 86)) = true)
    (f1 : stFree (some 86) A'.S = true) (f2 : stFree (some 87) A'.S = true) {w : Width} (hw : w = .W32 ∨ w = .W64)
    (hin : [divDir w .rdi].IsInfixAt Host.prog (k + A'.i)) (hdx : low w (st.data.regs.get64 .rdx) = 0)
    (hax : (low w (st.data.regs.get64 .rax)).toNat = x.n) (hdi : (low w (st.data.regs.get64 .rdi)).toNat = 1024) :
    Eventually tr (AtC k x B (P103 x A t)) st := by
  have hset : ∀ {g : Nat → BitVec 64} {d : MachineData} {j : Nat} {v : BitVec 64}, j = 86 ∨ j = 87 → P89 x A t g d → P89 x A t (setG g j v) d :=
    fun hj hP ↦ hP.set fun i h1 h2 ↦ setG_ne (by omega)
  refine div1024 hl hA hi hrs f1 f2 hw hin hdx hax hdi hset fun {g' st1} h2 g86 g87 hm1 hpc1 ↦ ?_
  have hB := h2.p.toBase
  exact ⟨_, h.edgeS (B := B) h2 hB (h.regsS hB.cs hrA) hm1 hpc1 hok hrB (by decide +kernel) fun hB' hN ↦
    { hB' with
      t1 := h2.p.t1, t2 := h2.p.t2, g62 := h2.p.g62, g57 := h2.p.g57, g56 := h2.p.g56, g58 := h2.p.g58, g59 := h2.p.g59
      accR := h2.p.accR, accS := h2.p.accS, rows := hN _ h2.p.rows, g86 := g86, g87 := g87 }⟩

/-- **The start of a chunk.** -/
theorem s89 (hp : Placed code k) (h : Hyp x A) (hl : Lift tr x.Rd x.Wr) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 x.fsz x.Out noH c89 (P89 x A t) g st) : Eventually tr (AfterHead k x A t) st := by
  have hP := hA.p
  have hB := hP.toBase
  have hR := h.regsS hB.cs (B := c89) (by decide +kernel)
  have hn := h.nums hP.t2
  have h35 : g 35 = BitVec.ofNat 64 x.n := hB.cs (35, BitVec.ofNat 64 x.n) (by simp [cstS, cst, cstH, cstW])
  have next : ∀ {B : Cut2} {S : SState} {st1 : MachineState}, Match (c89.envAt k g st.data) S st1.data → st1.pc = Host.addrOf (k + B.i) →
      edgeC [] c89 B 13 S limF limF [] = true → regsC fsz B rosS [(26, 104)] = true →
      At2 k x.m0 x.fsz x.Out noH B (P89 x A t) (gOf [] (c89.envAt k g st.data)) st1 := fun hm hpc hok hr ↦
    h.edgeS hA hB hR hm hpc hok hr (by decide +kernel) fun hB' hN ↦ { hB' with
      t1 := hP.t1, t2 := hP.t2, g62 := hP.g62, g57 := hP.g57, g56 := hP.g56, g58 := hP.g58, g59 := hP.g59
      accR := hP.accR, accS := hP.accS, rows := hN _ hP.rows }
  have hn' : (BitVec.ofNat 64 x.n).toNat = x.n := by rw [BitVec.toNat_ofNat]; omega
  refine At2.walkR hl hp hA (hR.cutIn h.toGood hA.fixed) w89 ⟨trivial, trivial, trivial⟩ ⟨?_, ?_, trivial⟩
  · -- `n` below `2 ^ 32`
    rintro st1 ⟨hm, hc, hpc⟩
    have h2 := next (B := c123) hm hpc k89_123 (by decide +kernel)
    have h32 : x.n < 2 ^ 32 := by
      have hc := hc.1
      exact n32_of (E := c89.envAt k g st.data) h35 (by omega) hc
    refine Eventually.bindR (divX (B := c124) h hl h2 (by decide +kernel) (by decide +kernel) rfl k123 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (.inl rfl) (placed_infix hp (by decide +kernel)) ?_ ?_ ?_) fun st2 ⟨g2, h3⟩ ↦ ?_
    · rw [reg_at h2 (r := .rdx) (v := .lit 0) (by decide +kernel)]; rfl
    · rw [reg_at h2 (r := .rax) (v := .un .trunc .W32 (.var 35)) (by decide +kernel)]
      show (low .W32 (UnOp.apply .trunc .W32 (g 35))).toNat = _
      rw [h35]
      simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    · rw [reg_at h2 (r := .rdi) (v := .lit 1024) (by decide +kernel)]; rfl
    · have hR3 := h.regsS h3.p.cs (B := c124) (by decide +kernel)
      refine At2.walkR hl hp h3 (hR3.cutIn h.toGood h3.fixed) w124 ⟨trivial, trivial, trivial, trivial⟩ ⟨?_, ?_, ?_, trivial⟩
      · rintro st3 ⟨hm3, hc3, hpc3⟩
        obtain ⟨-, a2, a3, -⟩ := afterDivS h h3 hR3 hm3
        have h0 : chunkLen x.n t / 2 = 0 := of_decide_eq_true (a2.symm.trans hc3.1)
        exact .done _ (.inr ⟨h0, a3 (.inr rfl) hpc3 k124_780 h0⟩)
      · rintro st3 ⟨hm3, hc3, hpc3⟩
        obtain ⟨-, a2, -, a4⟩ := afterDivS h h3 hR3 hm3
        have h0 : 0 < chunkLen x.n t / 2 := Nat.pos_of_ne_zero (of_decide_eq_false (a2.symm.trans hc3.1))
        exact .done _ (.inl ⟨h0, a4 (.inr rfl) hpc3 k124_150 h0⟩)
      · rintro st3 ⟨hm3, hc3, -⟩
        obtain ⟨a1, -⟩ := afterDivS h h3 hR3 hm3
        exact absurd (a1.symm.trans hc3.1) (by decide)
  · rintro st1 ⟨hm, -, hpc⟩
    have h2 := next (B := c102) hm hpc k89_102 (by decide +kernel)
    refine Eventually.bindR (divX (B := c103) h hl h2 (by decide +kernel) (by decide +kernel) rfl k102 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (.inr rfl) (placed_infix hp (by decide +kernel)) ?_ ?_ ?_) fun st2 ⟨g2, h3⟩ ↦ ?_
    · rw [reg_at h2 (r := .rdx) (v := .lit 0) (by decide +kernel)]; rfl
    · rw [reg_at h2 (r := .rax) (v := .var 35) (by decide +kernel)]
      show (low .W64 (g 35)).toNat = _
      rw [h35, low_W64, hn']
    · rw [reg_at h2 (r := .rdi) (v := .lit 1024) (by decide +kernel)]; rfl
    · have hR3 := h.regsS h3.p.cs (B := c103) (by decide +kernel)
      refine At2.walkR hl hp h3 (hR3.cutIn h.toGood h3.fixed) w103 ⟨trivial, trivial, trivial, trivial⟩ ⟨?_, ?_, ?_, trivial⟩
      · rintro st3 ⟨hm3, hc3, -⟩
        obtain ⟨a1, -⟩ := afterDivS h h3 hR3 hm3
        exact absurd ((congrArg (!·) a1).symm.trans hc3.1) (by decide)
      · rintro st3 ⟨hm3, hc3, hpc3⟩
        obtain ⟨-, a2, a3, -⟩ := afterDivS h h3 hR3 hm3
        have h0 : chunkLen x.n t / 2 = 0 := of_decide_eq_true (a2.symm.trans hc3.1)
        exact .done _ (.inr ⟨h0, a3 (.inl rfl) hpc3 k103_780 h0⟩)
      · rintro st3 ⟨hm3, hc3, hpc3⟩
        obtain ⟨-, a2, -, a4⟩ := afterDivS h h3 hR3 hm3
        have h0 : 0 < chunkLen x.n t / 2 := Nat.pos_of_ne_zero (of_decide_eq_false (a2.symm.trans hc3.1))
        exact .done _ (.inl ⟨h0, a4 (.inl rfl) hpc3 k103_150 h0⟩)

end

end ProverX64V3Clmul.KeccakGkr.RowsSums.C1
