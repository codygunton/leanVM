module

public import ProverX64V3Clmul.Whir.FoldLsb.Pairs

/-!
# `fold_lsb`'s job meets its contract

- `chunk`: from a chunk's start to the next one, or to the epilogue.
- `loop`: the claim's loop as the family takes it (`Loop`).
- `foldLsb_run`: **the contract** (`FoldLsbRun`): each claim folds its chunks' pairs at `r`, and none stops.
-/

namespace ProverX64V3Clmul.Whir.FoldLsb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.ChunkWalk
  ProverX64V3Clmul.Whir.Kernels
open ProverX64V3Clmul.Whir.Closure0Closure0Closure0

public section

variable [Host] {tr : MachineState → (MachineState → Prop) → Prop} {k : Nat} {A : FoldLsbAt} {xs : List E} {r : E} {n : Nat} {c : Claim} {m : MachineData}
  {S t a b : Nat} {dT : DataMem} {g : Nat → BitVec 64} {st : MachineState}

/-- The claim's first chunk and its end, in the entry's registers. -/
theorem claim_regs (R : Rn tr k A xs r n c m S) (hf : Fixed m L.F g) : (g 4).toNat = c.start ∧ (g 3).toNat = c.stop := by
  refine ⟨?_, ?_⟩
  · rw [show g 4 = m.regs.get64 .rsi from hf.regs .rsi]; exact R.h.rsi
  · rw [show g 3 = m.regs.get64 .rdx from hf.regs .rdx]; exact R.h.rdx

theorem stop_lt (R : Rn tr k A xs r n c m S) : c.stop < 2 ^ 64 := by
  have := R.h.rdx
  rw [← show (m.regs.get64 .rdx).toNat = c.stop from this]; exact BitVec.isLt _

/-- **The trampoline's entry**: to the claim's first chunk. -/
theorem entry (R : Rn tr k A xs r n c m S) : Eventually tr (fun st ↦ ∃ g, At k A xs r n c m S cH m.dmem ((foldLsbJob A xs r n).lo c.start)
    ((foldLsbJob A xs r n).lo c.start) (Qt c.start) g st) ⟨m, Host.addrOf k⟩ := by
  have hf := g0_fixed (Xc A xs r n c m S) L.F (G A xs r n)
  have hc : ∀ j, 18 ≤ j → j < L.N → g0 (Xc A xs r n c m S) L.F (G A xs r n) j = G A xs r n j := fun j h1 _ ↦ ite_eq_right (by omega)
  have hE := enter (k := k) R.h (con_ok R.h) (al := [(.var 5, 1, 0)]) (bd := tabB) ((foldLsbJob A xs r n).lo c.start) (ChunkJob.lo_le _)
    (words_at R.h (fun j hj ↦ by
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) hc)
    (fun p hp ↦ by
      simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> rfl)
    (fun p hp ↦ by
      obtain rfl : p = (.var 5, 1, 0) := List.mem_singleton.mp hp
      exact ((hf.regs .rdi).trans R.h.rdi).trans (BitVec.add_zero _).symm)
    (bds R.h hf hc rfl rfl rfl)
  obtain ⟨h4, h3⟩ := claim_regs R hf
  have hlt := R.h.st
  have hst := stop_lt R
  refine walk R.hl R.hp R.h (con_ok R.h) (Lay.cut_shape ..) hE (by simp) (by simp) wE ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · have h0 : (!SBool.eval _ (.cmp .ult .W64 (.var 4) (.var 3))) = true := hcd.1
    rw [ev_ult, show Sym.eval _ (.var 4) = g0 (Xc A xs r n c m S) L.F (G A xs r n) 4 from rfl,
      show Sym.eval _ (.var 3) = g0 (Xc A xs r n c m S) L.F (G A xs r n) 3 from rfl, h4, h3, decide_eq_true hlt] at h0
    cases h0
  · have e4 : g0 (Xc A xs r n c m S) L.F (G A xs r n) 4 = BitVec.ofNat 64 c.start := by rw [← h4, ofNat_toNat]
    exact .done _ ⟨_, step R.h (con_ok R.h) hE (Lay.cut_shape ..) (Lay.cut_shape ..) hm hpc eE (by simp) (by simp) (fun _ hq ↦ by cases hq)
      (bdsN R hE (edgeB_all eE) rfl rfl rfl) ⟨e4, by
        have e : Sym.eval ((L.entry [(.var 5, 1, 0)] tabB).envAt k (g0 (Xc A xs r n c m S) L.F (G A xs r n)) m) (.var 4) = BitVec.ofNat 64 c.start := e4
        refine (x3_eval (shl_eval (k := 15) (by decide) e)).trans ?_
        congr 1; omega⟩⟩

/-- **From a chunk's bounds to its first block**, or to its last pairs when it has no block. -/
theorem first (R : Rn tr k A xs r n c m S) (hst : c.start ≤ t) (ht : t < c.stop) (hA : At k A xs r n c m S cK dT a (2048 * t) (Qk A n t) g st) :
    Eventually tr (fun st' ↦ ∃ g', (cnt n t / 8 = 0 ∧ At k A xs r n c m S cT dT a (2048 * t) (Qk A n t) g' st') ∨
      At k A xs r n c m S cV dT a (2048 * t + 8 * 0) (Qv A n t 0) g' st') st := by
  have hq := hA.p.q
  obtain ⟨⟨h50, h51⟩, h52, h53⟩ := hA.p.q
  have hc : cnt n t ≤ 2048 := Nat.min_le_right _ _
  obtain ⟨-, -, -, a4, -, a6, a7, a8⟩ := nums R.h ht
  have h29 : g 29 = BitVec.ofNat 64 xs.length := hA.p.con 29 (by decide) (by decide)
  have h28 : g 28 = A.xp := hA.p.con 28 (by decide) (by decide)
  have e1 : BinOp.apply .shl .W64 (g 50) (BitVec.ofNat 64 12) = BitVec.ofNat 64 (t * 4096) := by rw [h50, shl64 _ (by decide), nshl]; rfl
  have e2 : BinOp.apply .add .W64 (g 52) (g 52) = BitVec.ofNat 64 (cnt n t + cnt n t) := by rw [h52, add64, nadd]
  -- the two bounds checks hold
  have c1 : (SBool.cmp .addC .W64 (.bin .shl .W64 (.var 50) (.lit 12)) (.bin .add .W64 (.var 52) (.var 52))).eval (cK.envAt k g st.data) = false := by
    show CmpOp.apply .addC .W64 (BinOp.apply .shl .W64 (g 50) (BitVec.ofNat 64 12)) (BinOp.apply .add .W64 (g 52) (g 52)) = false
    rw [e1, e2]
    simp only [CmpOp.apply, low_W64, nadd]
    have z : ∀ v < 2 ^ 64, (BitVec.ofNat 64 v).unsigned = v := fun v hv ↦ congrArg Int.ofNat (toNat_ofNat_of hv)
    rw [z _ (by omega), z _ (by omega), z _ (by omega)]
    simp
  have c2 : (SBool.and (.not (.cmp .ult .W64 (.bin .add .W64 (.bin .shl .W64 (.var 50) (.lit 12)) (.bin .add .W64 (.var 52) (.var 52))) (.var 29)))
      (.not (.cmp .eq .W64 (.bin .add .W64 (.bin .shl .W64 (.var 50) (.lit 12)) (.bin .add .W64 (.var 52) (.var 52))) (.var 29)))).eval
        (cK.envAt k g st.data) = false := by
    have es : Sym.eval (cK.envAt k g st.data) (.bin .add .W64 (.bin .shl .W64 (.var 50) (.lit 12)) (.bin .add .W64 (.var 52) (.var 52))) =
        BitVec.ofNat 64 (t * 4096 + (cnt n t + cnt n t)) := by
      show BinOp.apply .add .W64 (BinOp.apply .shl .W64 (g 50) (BitVec.ofNat 64 12)) (BinOp.apply .add .W64 (g 52) (g 52)) = _
      rw [e1, e2, add64, nadd]
    show (!SBool.eval _ _ && !SBool.eval _ _) = false
    rw [ev_ult, ev_eq, es, show Sym.eval _ (.var 29) = g 29 from rfl, h29, toNat_ofNat_of (by omega), toNat_ofNat_of (by omega)]
    by_cases h : t * 4096 + (cnt n t + cnt n t) = xs.length
    · simp [h]
    · rw [decide_eq_true (by omega)]; rfl
  have hb : Sym.eval (cK.envAt k g st.data) blocksS = BitVec.ofNat 64 (cnt n t / 8) := by
    show BinOp.apply .shr .W64 (g 52) (BitVec.ofNat 64 3) = _
    rw [shr64 _ (by decide), h52, nshr 3 (by omega)]; rfl
  have hz : (SBool.cmp .eq .W64 blocksS (.lit 0)).eval (cK.envAt k g st.data) = decide (cnt n t / 8 = 0) := by
    rw [ev_eq, hb]
    exact decide_eq_decide.mpr ⟨fun h ↦ ofNat_inj (by omega) (by decide) h, fun h ↦ congrArg _ h⟩
  refine walk R.hl R.hp R.h (con_ok R.h) (Lay.cut_shape ..) hA (by simp) (by simp) wK ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · exact absurd (c1.symm.trans hcd.1) (by decide)
  · exact absurd (c2.symm.trans hcd.1) (by decide)
  · exact .done _ ⟨_, .inl ⟨of_decide_eq_true (hz.symm.trans hcd.1), step R.h (con_ok R.h) hA (Lay.cut_shape ..) (Lay.cut_shape ..) hm hpc eKT (by simp) (by simp)
      (fun _ hq ↦ by cases hq) (bdsN R hA (edgeB_all eKT) rfl rfl rfl) hq⟩⟩
  · have h0 := of_decide_eq_false (hz.symm.trans hcd.1)
    have hQ' : Qv A n t 0 (gOf σK (cK.envAt k g st.data)) := by
      refine ⟨hq, by omega, hb, rfl, ?_, h53⟩
      show BinOp.apply .add .W64 (g 28) (g 51) = _
      rw [add64, h28, h51]; congr 2; omega
    obtain ⟨rx', rw'⟩ := regV R hst ht hQ'
    exact .done _ ⟨_, .inr (step R.h (con_ok R.h) hA (Lay.cut_shape ..) (Lay.cut_shape ..) hm hpc eKV rx' rw' (alV h28 hQ' rfl rfl)
      (bdsN R hA (edgeB_all eKV) rfl rfl rfl) hQ')⟩

/-- **From a chunk's start to its bounds.** -/
theorem bounds (R : Rn tr k A xs r n c m S) (ht : t < c.stop) (hA : At k A xs r n c m S cH dT a b (Qt t) g st) :
    Eventually tr (fun st' ↦ ∃ g', At k A xs r n c m S cK dT a b (Qk A n t) g' st') st := by
  obtain ⟨a1, -, -, a4, -, a6, -, -⟩ := nums R.h ht
  refine (bcode.bounds R.hp R.hl R.h (con_ok R.h) (show 0 < 2048 by decide) (show 2048 < 2 ^ 64 by decide) (show n < 2 ^ 64 by omega) rfl rfl
    (fun g j v hj hq ↦ ⟨(setG_ne (by omega)).trans hq.1, (setG_ne (by omega)).trans hq.2⟩) (Nat.lt_of_lt_of_le ht R.h.le) (fun _ hq ↦ hq.1) hA).bindR
    fun st1 ⟨g1, h1⟩ ↦ ?_
  have hq := h1.p.q
  have g23 : g1 23 = A.base := h1.p.con 23 (by decide) (by decide)
  have g24 : g1 24 = BitVec.ofNat 64 2048 := h1.p.con 24 (by decide) (by decide)
  have g25 : g1 25 = BitVec.ofNat 64 n := h1.p.con 25 (by decide) (by decide)
  have el : loS.eval (cC.envAt k g1 st1.data) = BitVec.ofNat 64 (2048 * t) := by
    show BinOp.apply .mul .W64 (g1 24) (g1 50) = _
    rw [mul64, g24, hq.1, nmul]
  have er : restS.eval (cC.envAt k g1 st1.data) = BitVec.ofNat 64 (n - 2048 * t) := by
    show BinOp.apply .sub .W64 (g1 25) (loS.eval (cC.envAt k g1 st1.data)) = _
    rw [el, sub64, g25, nsub (by omega)]
  refine walk R.hl R.hp R.h (con_ok R.h) (Lay.cut_shape ..) h1 (by simp) (by simp) wC ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  refine .done _ ⟨_, step R.h (con_ok R.h) h1 (Lay.cut_shape ..) (Lay.cut_shape ..) hm hpc eC (by simp) (by simp) (fun _ hq ↦ by cases hq)
    (bdsN R h1 (edgeB_all eC) rfl rfl rfl) ⟨hq, ?_, ?_⟩⟩
  · show (if (!SBool.eval (cC.envAt k g1 st1.data) (.cmp .ult .W64 restS (.var 24))) then g1 24 else restS.eval (cC.envAt k g1 st1.data)) = _
    rw [ev_ult, er, show Sym.eval _ (.var 24) = g1 24 from rfl, g24, toNat_ofNat_of (by omega), toNat_ofNat_of (by decide)]
    unfold cnt
    by_cases h : n - 2048 * t < 2048
    · rw [decide_eq_true h, Nat.min_eq_left (by omega)]; rfl
    · rw [decide_eq_false h, Nat.min_eq_right (by omega)]; rfl
  · show BinOp.apply .add .W64 (g1 23) ((shl (x3 loS) 3).eval (cC.envAt k g1 st1.data)) = _
    rw [shl_eval (by decide) (x3_eval el), add64, g23]; congr 2; omega

/-- **A chunk of the claim.** -/
theorem chunk (R : Rn tr k A xs r n c m S) (hst : c.start ≤ t) (ht : t < c.stop)
    (hA : At k A xs r n c m S cH dT (2048 * t) (2048 * t) (Qt t) g st) :
    Eventually tr (fun st' ↦ ∃ g', At k A xs r n c m S cN dT (2048 * t) (2048 * t + cnt n t) (Qt t) g' st') st := by
  have tail : ∀ {g st}, At k A xs r n c m S cT dT (2048 * t) (tl n t) (Qk A n t) g st →
      Eventually tr (fun st' ↦ ∃ g', At k A xs r n c m S cN dT (2048 * t) (2048 * t + cnt n t) (Qt t) g' st') st := fun hT ↦
    (t_next R hst ht hT).bindR fun _ ⟨_, h⟩ ↦ by
      rcases h with ⟨h0, h⟩ | h
      · rw [show tl n t = 2048 * t + cnt n t by have := (tl_add n t).1; omega] at h; exact .done _ ⟨_, h⟩
      · exact pairs R hst ht (cnt n t % 8) 0 _ _ (by omega) h
  refine (bounds R ht hA).bindR fun _ ⟨_, h1⟩ ↦ (first R hst ht h1).bindR fun _ ⟨_, h2⟩ ↦ ?_
  rcases h2 with ⟨h0, h2⟩ | h2
  · exact tail (by rw [tl, h0]; exact h2)
  · exact (blocks R hst ht (cnt n t / 8) 0 _ _ (by omega) h2).bindR fun _ ⟨_, h3⟩ ↦ tail h3

/-- **After a chunk**: the next one, or the epilogue. -/
theorem n_next (R : Rn tr k A xs r n c m S) (ht : t < c.stop) (hA : At k A xs r n c m S cN dT a b (Qt t) g st) :
    Eventually tr (fun st' ↦ ∃ g', (t + 1 < c.stop ∧ At k A xs r n c m S cH dT a b (Qt (t + 1)) g' st') ∨
      (t + 1 = c.stop ∧ At k A xs r n c m S cX dT a b (fun _ ↦ True) g' st')) st := by
  obtain ⟨h50, h51⟩ := hA.p.q
  have h3 := (claim_regs R hA.fixed).2
  have hst := stop_lt R
  have e50 : BinOp.apply .add .W64 (g 50) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (t + 1) := by rw [h50, add64, nadd]
  have hz : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 50) (.lit 1)) (.var 3)).eval (cN.envAt k g st.data) = decide (t + 1 = c.stop) := by
    rw [ev_eq]
    show decide (BinOp.apply .add .W64 (g 50) (BitVec.ofNat 64 1) = g 3) = _
    rw [e50, ← ofNat_toNat (g 3), h3]
    exact decide_eq_decide.mpr ⟨fun h ↦ ofNat_inj (by omega) hst h, fun h ↦ congrArg _ h⟩
  refine walk R.hl R.hp R.h (con_ok R.h) (Lay.cut_shape ..) hA (by simp) (by simp) wN ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · exact .done _ ⟨_, .inr ⟨of_decide_eq_true (hz.symm.trans hcd.1), step R.h (con_ok R.h) hA (Lay.cut_shape ..) (Lay.cut_shape ..) hm hpc eNX (by simp)
      (by simp) (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) trivial⟩⟩
  · have h0 := of_decide_eq_false (hz.symm.trans hcd.1)
    exact .done _ ⟨_, .inl ⟨by omega, step R.h (con_ok R.h) hA (Lay.cut_shape ..) (Lay.cut_shape ..) hm hpc eNH (by simp) (by simp)
      (fun _ hq ↦ by cases hq) (bdsN R hA (edgeB_all eNH) rfl rfl rfl) ⟨e50, by
        show BinOp.apply .add .W64 (BitVec.ofNat 64 98304) (g 51) = _
        rw [add64, h51, nadd]; congr 1; omega⟩⟩⟩

/-- **The claim's loop.** -/
theorem loop (R : Rn tr k A xs r n c m S) : Loop (Xc A xs r n c m S) L k tr (G A xs r n) cH cX Qt fun _ ↦ True where
  enter := entry R
  turn t g st hst ht hA := by
    obtain ⟨-, a2, a3, -⟩ := nums R.h ht
    rw [show (Xc A xs r n c m S).J.lo t = 2048 * t from a2] at hA ⊢
    rw [show (Xc A xs r n c m S).J.lo (t + 1) = 2048 * t + cnt n t from a3]
    exact (chunk R hst ht hA).bindR fun _ ⟨_, h⟩ ↦ n_next R ht h
  leave g dT a b st hA := by
    refine walk R.hl R.hp R.h (con_ok R.h) (Lay.cut_shape ..) hA (by simp) (by simp) wX ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
    exact .done _ (ChunkWalk.leave hA hm hpc eX)

/-- **`fold_lsb`'s trampoline meets its contract**: each claim writes the folds of its chunks' pairs at `r`, and no claim stops. -/
theorem foldLsb_run : FoldLsbRun := fun k hp rt S T vt cell A xs r n Stp hS ↦ by
  have he : (Kraken.label! foldLsbLabel : Int64) = Host.addrOf k := hp.label (j := 0) rfl
  rw [he]
  exact chunksRun_of (foldLsb_ok A xs r n) hS mapped fun c m h tr hl _ ↦ loop ⟨hp, hl, h⟩

#guard_axioms foldLsb_run

end

end ProverX64V3Clmul.Whir.FoldLsb
