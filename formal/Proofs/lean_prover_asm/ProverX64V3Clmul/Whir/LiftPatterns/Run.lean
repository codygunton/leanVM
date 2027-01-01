module

public import ProverX64V3Clmul.Whir.LiftPatterns.Pattern

/-!
# `Terms::lift`'s pattern weights: the job meets its contract

`entry`, `bounds`, `first`, `n_next`: the code around the patterns of a block. `loop`: the claim's loop as the family takes it (`Loop`). `liftPatterns_run`: **the
contract** (`LiftPatternsRun`).
-/

namespace ProverX64V3Clmul.Whir.LiftPatterns

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.ChunkWalk
  ProverX64V3Clmul.Whir.Kernels
open ProverX64V3Clmul.Whir.BasisTermsClosure03

public section

variable [Host] {tr : MachineState → (MachineState → Prop) → Prop} {k : Nat} {A : LiftPatternsAt} {T : Tms} {a : List E} {c : Claim} {m : MachineData}
  {S t i e : Nat} {dT : DataMem} {g : Nat → BitVec 64} {st : MachineState}

/-- The claim's first chunk and its end, in the entry's registers. -/
theorem claim_regs (R : Rn tr k A T a c m S) (hf : Fixed m L.F g) : (g 4).toNat = c.start ∧ (g 3).toNat = c.stop := by
  refine ⟨?_, ?_⟩
  · rw [show g 4 = m.regs.get64 .rsi from hf.regs .rsi]; exact R.h.rsi
  · rw [show g 3 = m.regs.get64 .rdx from hf.regs .rdx]; exact R.h.rdx

theorem stop_lt (R : Rn tr k A T a c m S) : c.stop < 2 ^ 64 := by
  have := R.h.rdx
  rw [← show (m.regs.get64 .rdx).toNat = c.stop from this]; exact BitVec.isLt _

/-- **The trampoline's entry**: to the claim's first block. -/
theorem entry (R : Rn tr k A T a c m S) : Eventually tr (fun st ↦ ∃ g, At k A T a c m S cH m.dmem ((liftPatternsJob A T a).lo c.start)
    ((liftPatternsJob A T a).lo c.start) (Qt c.start) g st) ⟨m, Host.addrOf k⟩ := by
  have hf := g0_fixed (Xc A T a c m S) L.F (G A T a)
  have hc : ∀ j, 18 ≤ j → j < L.N → g0 (Xc A T a c m S) L.F (G A T a) j = G A T a j := fun j h1 _ ↦ ite_eq_right (by omega)
  have hE := enter (k := k) R.h (con_ok R.h) (al := [(.var 5, 1, 0)]) (bd := tabB) ((liftPatternsJob A T a).lo c.start) (ChunkJob.lo_le _)
    (words_at R.h (fun j hj ↦ by
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) hc)
    (fun p hp ↦ by
      simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp; rfl)
    (fun p hp ↦ by
      obtain rfl : p = (.var 5, 1, 0) := List.mem_singleton.mp hp
      exact ((hf.regs .rdi).trans R.h.rdi).trans (BitVec.add_zero _).symm)
    (fun q hq ↦ by
      obtain rfl : q = alignFact 7 16 := List.mem_singleton.mp hq
      exact align_ok (k := 4) (by decide) R.h.inv.src.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
  obtain ⟨h4, h3⟩ := claim_regs R hf
  have hlt := R.h.st
  refine walk R.hl R.hp R.h (con_ok R.h) (Lay.cut_shape ..) hE (by simp) (by simp) wE ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · have h0 : (!SBool.eval _ (.cmp .ult .W64 (.var 4) (.var 3))) = true := hcd.1
    rw [ev_ult, show Sym.eval _ (.var 4) = g0 (Xc A T a c m S) L.F (G A T a) 4 from rfl,
      show Sym.eval _ (.var 3) = g0 (Xc A T a c m S) L.F (G A T a) 3 from rfl, h4, h3, decide_eq_true hlt] at h0
    cases h0
  · have e4 : g0 (Xc A T a c m S) L.F (G A T a) 4 = BitVec.ofNat 64 c.start := by rw [← h4, ofNat_toNat]
    exact .done _ ⟨_, step R.h (con_ok R.h) hE (Lay.cut_shape ..) (Lay.cut_shape ..) hm hpc eE (by simp) (by simp) (fun _ hq ↦ by cases hq)
      (fun _ hq ↦ by cases hq) e4⟩

/-- **From a block's start to its bounds.** -/
theorem bounds (R : Rn tr k A T a c m S) (ht : t < c.stop) (hA : At k A T a c m S cH dT i e (Qt t) g st) :
    Eventually tr (fun st' ↦ ∃ g', At k A T a c m S cK dT i e (Qk A T t) g' st') st := by
  obtain ⟨hP, ht', -, -, a4, a5⟩ := nums R.h ht
  have hw : max T.patterns.length 1 < 2 ^ 64 := LibcWitness.WordAt.lt64 R.h.inv.widthAt
  have hm : max T.patterns.length 1 = T.patterns.length := by omega
  refine (bcode.bounds R.hp R.hl R.h (con_ok R.h) R.h.inv.width hw (show T.nBlocks * T.patterns.length < 2 ^ 64 by omega) rfl rfl
    (fun g j v hj hq ↦ (setG_ne (by omega)).trans hq) (Nat.lt_of_lt_of_le ht R.h.le) (fun _ hq ↦ hq) hA).bindR
    fun st1 ⟨g1, h1⟩ ↦ ?_
  have hq := h1.p.q
  have g23 : g1 23 = A.base := h1.p.con 23 (by decide) (by decide)
  have g24 : g1 24 = BitVec.ofNat 64 T.patterns.length := (h1.p.con 24 (by decide) (by decide)).trans (by
    show BitVec.ofNat 64 (max T.patterns.length 1) = _
    rw [hm])
  have g25 : g1 25 = BitVec.ofNat 64 (T.nBlocks * T.patterns.length) := h1.p.con 25 (by decide) (by decide)
  have el : loS.eval (cC.envAt k g1 st1.data) = BitVec.ofNat 64 (T.patterns.length * t) := by
    show BinOp.apply .mul .W64 (g1 24) (g1 50) = _
    rw [mul64, g24, hq, nmul]
  have er : restS.eval (cC.envAt k g1 st1.data) = BitVec.ofNat 64 (T.nBlocks * T.patterns.length - T.patterns.length * t) := by
    show BinOp.apply .sub .W64 (g1 25) (loS.eval (cC.envAt k g1 st1.data)) = _
    rw [el, sub64, g25, nsub (by omega)]
  refine walk R.hl R.hp R.h (con_ok R.h) (Lay.cut_shape ..) h1 (by simp) (by simp) wC ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  refine .done _ ⟨_, step R.h (con_ok R.h) h1 (Lay.cut_shape ..) (Lay.cut_shape ..) hm hpc eC (by simp) (by simp) (fun _ hq ↦ by cases hq)
    (fun _ hq ↦ by cases hq) ⟨hq, ?_, ?_⟩⟩
  · show (if (!SBool.eval (cC.envAt k g1 st1.data) (.cmp .ult .W64 restS (.var 24))) then g1 24 else restS.eval (cC.envAt k g1 st1.data)) = _
    rw [ev_ult, er, show Sym.eval _ (.var 24) = g1 24 from rfl, g24, toNat_ofNat_of (by omega), toNat_ofNat_of (by omega), decide_eq_false (by omega)]; rfl
  · show BinOp.apply .add .W64 (g1 23) ((shl (x3 loS) 3).eval (cC.envAt k g1 st1.data)) = _
    rw [shl_eval (by decide) (x3_eval el), add64, g23, ent]; congr 2; omega

/-- **From a block's bounds to its first pattern.** -/
theorem first (R : Rn tr k A T a c m S) (ht : t < c.stop) (hA : At k A T a c m S cK dT i e (Qk A T t) g st) :
    Eventually tr (fun st' ↦ ∃ g', At k A T a c m S cP dT i e (Qp A T t 0) g' st') st := by
  obtain ⟨h50, h52, h53⟩ := hA.p.q
  obtain ⟨hP, -⟩ := nums R.h ht
  have hlt : T.patterns.length < 2 ^ 64 := word_lt R.h.inv.src.1.2.2.2.2.2.2.2.1
  have ec : cntS.eval (cK.envAt k g st.data) = BitVec.ofNat 64 T.patterns.length := by
    show (if SBool.eval (cK.envAt k g st.data) (.cmp .ult .W64 (.var 34) (.var 52)) then g 34 else g 52) = _
    rw [show g 34 = BitVec.ofNat 64 T.patterns.length from hA.p.con 34 (by decide) (by decide), h52]; split <;> rfl
  have hz : (SBool.cmp .eq .W64 (.bin .and .W64 cntS cntS) (.lit 0)).eval (cK.envAt k g st.data) = false := by
    rw [ev_eq]
    show decide (BinOp.apply .and .W64 (cntS.eval _) (cntS.eval _) = BitVec.ofNat 64 0) = _
    rw [and64, BitVec.and_self, ec]
    exact decide_eq_false fun h ↦ by have := ofNat_inj hlt (by decide) h; omega
  refine walk R.hl R.hp R.h (con_ok R.h) (Lay.cut_shape ..) hA (by simp) (by simp) wK ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · exact absurd (hz.symm.trans hcd.1) Bool.false_ne_true
  · have h55 := pat_eval (env := cK.envAt k g st.data) (s := .lit 0) (p := 0) (hA.p.con 33 (by decide) (by decide)) rfl
    exact .done _ ⟨_, step R.h (con_ok R.h) hA (Lay.cut_shape ..) (Lay.cut_shape ..) hm hpc eK (one h55 (pat_reg R.h hP)) (by simp)
      (al_pat (hA.p.con 33 (by decide) (by decide)) rfl h55 rfl) (fun _ hq ↦ by cases hq) ⟨h50, hP, h53, rfl, h55, ec⟩⟩

/-- **After a block**: the next one, or the epilogue. -/
theorem n_next (R : Rn tr k A T a c m S) (ht : t < c.stop) (hA : At k A T a c m S cN dT i e (Qt t) g st) :
    Eventually tr (fun st' ↦ ∃ g', (t + 1 < c.stop ∧ At k A T a c m S cH dT i e (Qt (t + 1)) g' st') ∨
      (t + 1 = c.stop ∧ At k A T a c m S cX dT i e (fun _ ↦ True) g' st')) st := by
  have h50 : g 50 = _ := hA.p.q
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
      (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) e50⟩⟩

/-- **The claim's loop.** -/
theorem loop (R : Rn tr k A T a c m S) : Loop (Xc A T a c m S) L k tr (G A T a) cH cX Qt fun _ ↦ True where
  enter := entry R
  turn t g st hst ht hA := by
    obtain ⟨-, -, a2, a3, -⟩ := nums R.h ht
    rw [show (Xc A T a c m S).J.lo t = T.patterns.length * t from a2] at hA ⊢
    rw [show (Xc A T a c m S).J.lo (t + 1) = T.patterns.length * t + T.patterns.length from a3]
    exact (bounds R ht hA).bindR fun _ ⟨_, h1⟩ ↦ (first R ht h1).bindR fun _ ⟨_, h2⟩ ↦
      (block R hst ht T.patterns.length 0 _ _ (Nat.zero_add _) h2).bindR fun _ ⟨_, h3⟩ ↦ n_next R ht h3
  leave g dT a b st hA := by
    refine walk R.hl R.hp R.h (con_ok R.h) (Lay.cut_shape ..) hA (by simp) (by simp) wX ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
    exact .done _ (ChunkWalk.leave hA hm hpc eX)

/-- **The trampoline meets its contract**: each claim writes the pattern weights of its blocks, and no claim stops. -/
theorem liftPatterns_run : LiftPatternsRun := fun k hp rt S T vt cell A Tm a Stp hS ↦ by
  have he : (Kraken.label! liftPatternsLabel : Int64) = Host.addrOf k := hp.label (j := 0) rfl
  rw [he]
  exact chunksRun_of (liftPatterns_ok A Tm a) hS liftPatterns_mapped fun c m h tr hl _ ↦ loop ⟨hp, hl, h⟩

#guard_axioms liftPatterns_run

end

end ProverX64V3Clmul.Whir.LiftPatterns
