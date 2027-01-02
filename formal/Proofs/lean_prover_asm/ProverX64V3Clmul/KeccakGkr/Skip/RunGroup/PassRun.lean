module

public import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.PassFrame
import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.Checks.Head0
import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.Checks.Head1
import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.Checks.First0
import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.Checks.First1
import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.Checks.Second00
import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.Checks.Second01
import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.Checks.Second02
import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.Checks.Second03
import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.Checks.Second10
import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.Checks.Second11
import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.Checks.Second12
import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.Checks.Second13
import ProverAsm.Heavy

/-!
# `run_group`'s two parts, run (x86-64)

- `head_run`: from the prologue at `T90` to the cofactor loop at `T91`;
- `first_run`: from after the loop at `T92` to the second pass's head (`Q1`), over the sums of packs and the nine vectors of the first pass;
- `rebase`: there the block's words become the variables (`reV`), so that the second pass's values are small;
- `second_run`: the second pass's 36 vectors, to `b124` (`S124`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1

@[expose] public section

/-- **The second pass's variables**: the block's words are the first pass's values in `env`, the others stay. -/
def reV [Kraken.Labels] (h : Nat) (env : Env) (V : Nat → BitVec 64) (i : Nat) : BitVec 64 :=
  if 788 ≤ i ∧ i < 4540 then (block1 h 9 (i - 788)).eval env else V i

/-- No variable of a block's word is in the value, which is closed. -/
def noBlk : Sym → Bool
  | .lit _ | .ptr _ _ | .label _ => true
  | .var i => !(decide (788 ≤ i) && decide (i < 4540))
  | .bin _ _ a b => noBlk a && noBlk b
  | .un _ _ a => noBlk a
  | .tern _ _ a b c => noBlk a && noBlk b && noBlk c
  | _ => false

end

public section

/-! ## The checks, together -/

theorem first_all {h : Nat} (hh : h < 2) {m : Nat} (hm : m < 9) : step1Ok h m = true := by
  interval_cases h
  · interval_cases m
    exacts [first0_0, first0_1, first0_2, first0_3, first0_4, first0_5, first0_6, first0_7, first0_8]
  · interval_cases m
    exacts [first1_0, first1_1, first1_2, first1_3, first1_4, first1_5, first1_6, first1_7, first1_8]

theorem second_all {h : Nat} (hh : h < 2) {n : Nat} (hn : n < 36) : step2Ok h n = true := by
  interval_cases h
  · interval_cases n
    exacts [second0_0, second0_1, second0_2, second0_3, second0_4, second0_5, second0_6, second0_7, second0_8, second0_9, second0_10, second0_11,
      second0_12, second0_13, second0_14, second0_15, second0_16, second0_17, second0_18, second0_19, second0_20, second0_21, second0_22, second0_23,
      second0_24, second0_25, second0_26, second0_27, second0_28, second0_29, second0_30, second0_31, second0_32, second0_33, second0_34, second0_35]
  · interval_cases n
    exacts [second1_0, second1_1, second1_2, second1_3, second1_4, second1_5, second1_6, second1_7, second1_8, second1_9, second1_10, second1_11,
      second1_12, second1_13, second1_14, second1_15, second1_16, second1_17, second1_18, second1_19, second1_20, second1_21, second1_22, second1_23,
      second1_24, second1_25, second1_26, second1_27, second1_28, second1_29, second1_30, second1_31, second1_32, second1_33, second1_34, second1_35]

section
variable [Host] {C : Conf} {V : Nat → BitVec 64} {h k : Nat}

/-- A step to a cut asks nothing of the jumps. -/
theorem jumps_at : JumpsOk V [.at] := fun s hs ↦ by
  rw [List.mem_singleton] at hs
  subst hs
  trivial

/-- The jumps go where the tables say. -/
theorem jumps_to (hJ : JtOk V) {t j : Nat} (ht : t < 2) (hj : j < 4) : JumpsOk V [jumpTo t j] := fun s hs ↦ by
  rw [List.mem_singleton] at hs
  subst hs
  show ∀ env : Env, env.vars = V → _
  intro env hv
  rw [hJ t ht j hj env hv, blk_tgt t ht j hj]

/-- **From the prologue to the cofactor loop.** -/
theorem head_run (hp : Placed code k) (hh : h < 2) (st : MachineState) (hpc : st.pc = Host.addrOf (k + b90Offset)) (hA : AtCut lay (T90 h) V st.data) (hC : RgIn C.Rd C.Wr lay V st.data) :
    Eventually C.tr (fun st' ↦ st'.pc = Host.addrOf (k + b91Offset) ∧ AtCut lay (T91 h) V st'.data ∧ Keeps lay V st.data st'.data) st := by
  have c1 : step90Ok h = true := by interval_cases h; exacts [head90_0, head90_1]
  have c2 : step90mOk h = true := by interval_cases h; exacts [head90m_0, head90m_1]
  refine (seg_ok hp c1 keep_90 jumps_at hpc (at_S90 hh hA) hC).bindR fun st1 ⟨h1, h2, h3⟩ ↦ ?_
  exact (seg_ok hp c2 (keep_90m hh) jumps_at h1 h2 (hC.keeps h3)).monoR fun st2 ⟨g1, g2, g3⟩ ↦ ⟨g1, at_T91 g2, h3.trans g3⟩

/-- **One vector of the first pass.** -/
theorem first_step (hp : Placed code k) (hh : h < 2) (hJ : JtOk V) {m : Nat} (hm : m < 9) (st : MachineState) (hpc : st.pc = Host.addrOf (k + 1336))
    (hA : AtSt (P1 h m) V st.data) (hC : RgIn C.Rd C.Wr lay V st.data) :
    Eventually C.tr (fun st' ↦ st'.pc = Host.addrOf (k + if m = 8 then 1758 else 1336) ∧ AtSt (if m = 8 then Q1 h else P1 h (m + 1)) V st'.data ∧
      Keeps lay V st.data st'.data) st := by
  have c := first_all hh hm
  unfold step1Ok at c
  dsimp only at c
  split at c
  · next h4 =>
    obtain ⟨c1, c2⟩ := Bool.and_eq_true_iff.mp c
    refine (seg_ok hp c1 keep_J1 (jumps_to hJ (by decide) (by omega)) hpc hA hC).bindR fun st1 ⟨h1, h2, h3⟩ ↦ ?_
    exact (seg_ok hp c2 (keep_1J hh hm) jumps_at h1 h2 (hC.keeps h3)).monoR fun st2 ⟨g1, g2, g3⟩ ↦ ⟨g1, g2, h3.trans g3⟩
  · exact seg_ok hp c (keep_1 hh hm) jumps_at hpc hA hC

/-- The first pass from vector `8 - n`. -/
theorem first_from (hp : Placed code k) (hh : h < 2) (hJ : JtOk V) : ∀ n ≤ 8, ∀ st : MachineState, st.pc = Host.addrOf (k + 1336) → AtSt (P1 h (8 - n)) V st.data → RgIn C.Rd C.Wr lay V st.data →
    Eventually C.tr (fun st' ↦ st'.pc = Host.addrOf (k + 1758) ∧ AtSt (Q1 h) V st'.data ∧ Keeps lay V st.data st'.data) st
  | 0, _, st, hpc, hA, hC => first_step hp hh hJ (m := 8) (by decide) st hpc hA hC
  | n + 1, hn, st, hpc, hA, hC => by
    have s := first_step hp hh hJ (m := 8 - (n + 1)) (by omega) st hpc hA hC
    rw [ite_eq_right (by omega), ite_eq_right (by omega), show 8 - (n + 1) + 1 = 8 - n by omega] at s
    exact s.bindR fun st1 ⟨h1, h2, h3⟩ ↦ (first_from hp hh hJ n (by omega) st1 h1 h2 (hC.keeps h3)).monoR fun st2 ⟨g1, g2, g3⟩ ↦ ⟨g1, g2, h3.trans g3⟩

/-- **From after the cofactor loop to the second pass's head.** -/
theorem first_run (hp : Placed code k) (hh : h < 2) (hJ : JtOk V) (st : MachineState) (hpc : st.pc = Host.addrOf (k + b92Offset)) (hA : AtCut lay (T92 h) V st.data) (hC : RgIn C.Rd C.Wr lay V st.data) :
    Eventually C.tr (fun st' ↦ st'.pc = Host.addrOf (k + 1758) ∧ AtSt (Q1 h) V st'.data ∧ Keeps lay V st.data st'.data) st := by
  have c : step92Ok h = true := by interval_cases h; exacts [head92_0, head92_1]
  refine (seg_ok hp c (keep_92 hh) jumps_at hpc (at_S92 hh hA) hC).bindR fun st1 ⟨h1, h2, h3⟩ ↦ ?_
  exact (first_from hp hh hJ 8 (Nat.le_refl _) st1 h1 h2 (hC.keeps h3)).monoR fun st2 ⟨g1, g2, g3⟩ ↦ ⟨g1, g2, h3.trans g3⟩

/-- **One vector of the second pass.** -/
theorem second_step (hp : Placed code k) (hh : h < 2) (hJ : JtOk V) {n : Nat} (hn : n < 36) (st : MachineState) (hpc : st.pc = Host.addrOf (k + 1758))
    (hA : AtSt (P2 h n) V st.data) (hC : RgIn C.Rd C.Wr lay V st.data) :
    Eventually C.tr (fun st' ↦ st'.pc = Host.addrOf (k + if n = 35 then 2012 else 1758) ∧ AtSt (if n = 35 then S124 h else P2 h (n + 1)) V st'.data ∧
      Keeps lay V st.data st'.data) st := by
  have c := second_all hh hn
  unfold step2Ok at c
  dsimp only at c
  split at c
  · next h4 =>
    obtain ⟨c1, c2⟩ := Bool.and_eq_true_iff.mp c
    refine (seg_ok hp c1 (fun _ _ _ _ hv ↦ hv) (jumps_to hJ (by decide) (by omega)) hpc hA hC).bindR fun st1 ⟨h1, h2, h3⟩ ↦ ?_
    exact (seg_ok hp c2 (keep_2 hh) jumps_at h1 h2 (hC.keeps h3)).monoR fun st2 ⟨g1, g2, g3⟩ ↦ ⟨g1, g2, h3.trans g3⟩
  · exact seg_ok hp c (keep_2 hh) jumps_at hpc hA hC

/-- **The second pass from step `35 - n`.** -/
theorem second_run (hp : Placed code k) (hh : h < 2) (hJ : JtOk V) : ∀ n ≤ 35, ∀ st : MachineState, st.pc = Host.addrOf (k + 1758) → AtSt (P2 h (35 - n)) V st.data → RgIn C.Rd C.Wr lay V st.data →
    Eventually C.tr (fun st' ↦ st'.pc = Host.addrOf (k + b124Offset) ∧ AtSt (S124 h) V st'.data ∧ Keeps lay V st.data st'.data) st
  | 0, _, st, hpc, hA, hC => second_step hp hh hJ (n := 35) (by decide) st hpc hA hC
  | n + 1, hn, st, hpc, hA, hC => by
    have s := second_step hp hh hJ (n := 35 - (n + 1)) (by omega) st hpc hA hC
    rw [ite_eq_right (by omega), ite_eq_right (by omega), show 35 - (n + 1) + 1 = 35 - n by omega] at s
    exact s.bindR fun st1 ⟨h1, h2, h3⟩ ↦ (second_run hp hh hJ n (by omega) st1 h1 h2 (hC.keeps h3)).monoR fun st2 ⟨g1, g2, g3⟩ ↦ ⟨g1, g2, h3.trans g3⟩

end

/-! ## The variables between the passes -/

theorem eval_noBlk [Kraken.Labels] {e1 e2 : Env} (hv : ∀ i, ¬ (788 ≤ i ∧ i < 4540) → e1.vars i = e2.vars i) (hr : e1.regions = e2.regions) :
    ∀ s : Sym, noBlk s = true → s.eval e1 = s.eval e2
  | .lit _, _ => rfl
  | .var i, h => by
    simp only [Sym.eval]
    exact hv i fun hi ↦ by simp [noBlk, hi.1, hi.2] at h
  | .ptr _ _, _ => by simp only [Sym.eval, Env.base, hr]
  | .label _, _ => rfl
  | .bin _ _ a b, h => by
    simp only [noBlk, Bool.and_eq_true] at h
    simp only [Sym.eval, eval_noBlk hv hr a h.1, eval_noBlk hv hr b h.2]
  | .un _ _ a, h => by
    simp only [noBlk] at h
    simp only [Sym.eval, eval_noBlk hv hr a h]
  | .tern _ _ a b c, h => by
    simp only [noBlk, Bool.and_eq_true] at h
    simp only [Sym.eval, eval_noBlk hv hr a h.1.1, eval_noBlk hv hr b h.1.2, eval_noBlk hv hr c h.2]
  | .reg _, h | .load _ _ _, h | .loadx _ _ _ _, h | .retAddr, h | .vreg _ _, h | .ite _ _ _, h => by simp [noBlk] at h

/-- The place of a word does not depend on its value. -/
theorem wAt_val {i : Nat} (v v' : Sym) : wAt i v' = { wAt i v with v := v' } := by
  unfold wAt
  split <;> rfl

/-- The frame's words at the second pass's head are known at the first one's end. -/
theorem frame_re : ∀ h < 2, (List.range 788).all (fun i ↦ match frame2 h 0 i with
    | none => true
    | some v => closedB v && noBlk v && (Q1 h).f i == some v) = true := by
  decide +kernel

theorem regs_re : ∀ h < 2, ∀ p ∈ (P2 h 0).regs, (Q1 h).regs.lookup p.1 = some p.2 ∧ noBlk p.2 = true := by decide +kernel

section
variable [Kraken.Labels] {V : Nat → BitVec 64} {m : MachineData} {h : Nat}

theorem reV_off {env : Env} {i : Nat} (hi : ¬ (788 ≤ i ∧ i < 4540)) : reV h env V i = V i := ite_eq_right hi

/-- **The block's words as the variables**: the same machine, at the second pass's first state. -/
theorem rebase (hh : h < 2) (hA : AtSt (Q1 h) V m) : AtSt (P2 h 0) (reV h (lay.env m V) V) m := by
  have hreg : (lay.env m (reV h (lay.env m V) V)).regions = (lay.env m V).regions := rfl
  have hev : ∀ s, noBlk s = true → s.eval (lay.env m (reV h (lay.env m V) V)) = s.eval (lay.env m V) := eval_noBlk (fun i hi ↦ reV_off hi) hreg
  have hb : ∀ r, (lay.env m (reV h (lay.env m V) V)).base r = (lay.env m V).base r := fun r ↦ rfl
  have hf : ∀ i < 4540, ∀ v, (P2 h 0).f i = some v → closedB v = true ∧ ∃ v', (Q1 h).f i = some v' ∧
      v.eval (lay.env m (reV h (lay.env m V) V)) = v'.eval (lay.env m V) := fun i hi v hv ↦ by
    simp only [P2, f2, Nat.zero_div] at hv
    split at hv
    · next h7 =>
      have := List.all_eq_true.mp (frame_re h hh) i (List.mem_range.mpr h7)
      rw [hv] at this
      simp only [Bool.and_eq_true, beq_iff_eq] at this
      exact ⟨this.1.1, v, this.2, hev v this.1.2⟩
    · next h7 =>
      have e : block2 h 0 (i - 788) = .var i := by
        unfold block2
        simp only [Nat.not_lt_zero, decide_false, Bool.and_false, Bool.false_eq_true, ite_false]
        rw [Nat.add_sub_cancel' (by omega)]
      rw [e] at hv
      cases hv
      refine ⟨rfl, block1 h 9 (i - 788), ?_, ?_⟩
      · simp only [Q1, f1]
        rw [ite_eq_right (by omega), ite_eq_right h7]
      · show reV h (lay.env m V) V i = _
        exact ite_eq_left ⟨by omega, hi⟩
  refine ⟨AtCut.of ⟨hA.1.1.noWrap, hA.1.1.mapped, hA.1.1.disjointOf⟩ (fun p hp ↦ ?_) (fun w hw t ht ↦ ?_) (fun _ hp ↦ nomatch hp) fun q hq ↦ hA.1.align hq,
    fun i hi v hv ↦ (hf i hi v hv).1⟩
  · obtain ⟨h1, h2⟩ := regs_re h hh p hp
    rw [hev _ h2]
    exact hA.1.reg h1
  · rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨i, hi, v, hv, rfl⟩ := mem_wordsOf hw
      obtain ⟨-, v', hv', he⟩ := hf i (List.mem_range.mp hi) v hv
      have h1 := hA.1.word (List.mem_append_left _ (wordsOf_mem hi hv')) (i := t)
      obtain ⟨r, o, sz, b, e, -⟩ := wAt_place m V (List.mem_range.mp hi) v
      have e' : wAt i v' = ⟨r, 8 * o, 8, v'⟩ := by
        rw [wAt_val v v', e]
      rw [e'] at h1
      rw [e] at ht ⊢
      dsimp only at h1 ht ⊢
      rw [he, hb]
      exact h1 ht
    · have h1 := hA.1.word (List.mem_append_right _ hw) ht
      rw [hb, hev w.v ?_]
      · exact h1
      · simp only [jtWords, List.mem_flatMap, List.mem_map, List.mem_range] at hw
        obtain ⟨t, ht, j, hj, rfl⟩ := hw
        simp [noBlk, jtVar, show ¬ 4540 + 4 * t + j < 4540 by omega]

end

end

end ProverX64V3Clmul.KeccakGkr.Skip
