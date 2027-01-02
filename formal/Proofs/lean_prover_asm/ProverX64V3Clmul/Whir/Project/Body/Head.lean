module

public import ProverX64V3Clmul.Whir.Project.Body.Alloc
public import ProverX64V3Clmul.Whir.Project.Body.Checks1
import all ProverX64V3Clmul.Whir.Project.Body.Checks1

/-!
# The closure of `Terms::project`: from the entry to the first allocation

`head`: the division of the task by the number of ranges, the range's words, its repeat tags and the number of dots, up to `c83`. The code's panics do not occur: `Nums`.
-/

namespace ProverX64V3Clmul.Whir.Project.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Whir.Project.Walk

public section

/-- The numbers of an expression over the ghosts, as the task's numbers. -/
macro "nums_at " n:term:max p:term:max " at " h:ident : tactic => `(tactic| (simp only [nv, nb, ok, okB, env_vars, Nat.reduceLeDiff, Nat.reduceSub, Nat.reducePow, ite_true, ite_false, Nat.reduceLT, true_and, and_true,
  false_implies, true_implies, implies_true, forall_const, Nat.not_lt_zero, Nat.and_self, decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_true', Bool.not_eq_false', Nat.le_refl,
  Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_false_iff, Bool.or_eq_false_iff, ($n).v24, ($n).v25, ($n).v26, ($n).v27, ($n).v29, ($n).v30, ($n).v31, ($n).v33, ($n).v53, ($n).v60, ($n).v61,
  ($n).v62, ($n).v63, ($n).v64, ($n).v65, ($n).v69, ($p).lane, ($p).lo, ($p).hi, ($p).blk'] at $h:ident))
macro "nums " n:term:max p:term:max : tactic => `(tactic| (simp only [nv, nb, ok, okB, env_vars, Nat.reduceLeDiff, Nat.reduceSub, Nat.reducePow, ite_true, ite_false, Nat.reduceLT, true_and, and_true,
  false_implies, true_implies, implies_true, forall_const, Nat.not_lt_zero, Nat.and_self, decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_true', Bool.not_eq_false', Nat.le_refl,
  Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_false_iff, Bool.or_eq_false_iff, ($n).v24, ($n).v25, ($n).v26, ($n).v27, ($n).v29, ($n).v30, ($n).v31, ($n).v33, ($n).v53, ($n).v60, ($n).v61,
  ($n).v62, ($n).v63, ($n).v64, ($n).v65, ($n).v69, ($p).lane, ($p).lo, ($p).hi, ($p).blk']))

/-- What a condition of a leaf says of the numbers. -/
theorem cond_nb [Kraken.Labels] {E : Env} {c : SBool} {v : Bool} (h : c.eval E = v) (ho : okB E c) : nb E c = v := (nb_eval c ho).symm.trans h

def hiS : Sym := .ite (.cmp .ult .W64 (.var 27) (.bin .mul .W64 (.bin .add .W64 (.var 61) (.lit 1)) (.var 26))) (.var 27) (.bin .mul .W64 (.bin .add .W64 (.var 61) (.lit 1)) (.var 26))
def loS : Sym := .bin .mul .W64 (.var 26) (.var 61)
theorem sQ_eq : ∀ b : Bool, sQ (if b then WQt.S2 else WQf.S2) = [(62, loS), (63, hiS), (69, .bin .sub .W64 (.bin .shl .W64 hiS (.lit 10)) (.bin .shl .W64 loS (.lit 10)))] := by
  intro b; cases b <;> decide +kernel
theorem s56_eq : s56 W56.S0 = [(67, .lit 0), (68, .lit 1)] ∧
    s56 W56.S1 = [(67, .bin .sub .W64 (.var 63) (.var 62)), (68, .bin .add .W64 (.var 32) (.bin .add .W64 (.bin .mul .W64 (.var 27) (.var 60)) (.var 62)))] := by decide +kernel
def lenS : Sym := .ite (.not (.cmp .ult .W64 (.var 63) (.var 62))) (.bin .sub .W64 (.var 63) (.var 62)) (.lit 0)
theorem s74_eq : s74 = [(64, lenS), (65, .bin .mul .W64 (.var 31) lenS)] := by decide +kernel

variable {y : Project.Lay} {t : Nat}

/-- The products of the task's numbers, as the code computes them. -/
structure Prods (y : Project.Lay) (t : Nat) : Prop where
  lane : 2 ^ y.T.laneVars * ln y t = w0 y t
  lo : y.per * (t % y.nR) = lo y t
  hi : (if nB y < (t % y.nR + 1) * y.per then nB y else (t % y.nR + 1) * y.per) = hi y t
  blk : nB y * ln y t ≤ w0 y t
  blk' : ln y t * nB y = nB y * ln y t
  top : (t % y.nR + 1) * y.per ≤ 2 * nB y

theorem Nums.prods (n : Nums y t) : Prods y t := by
  have h1 := n.loS
  have h2 := n.lohi
  have h3 := n.hiB
  have h4 := n.per
  refine ⟨Nat.mul_comm _ _, h1.symm, ?_, ?_, Nat.mul_comm _ _, ?_⟩
  · rw [n.hiS]; split <;> omega
  · unfold w0; rw [n.lane, Nat.mul_comm (ln y t), Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by decide)
  · rw [Nat.succ_mul, Nat.mul_comm (t % y.nR)]; omega

variable [Host] {x : Fx} {k kf ka kd : Nat} {o : BitVec 64} {b : Pt} {g : Nat → BitVec 64} {st : MachineState}

/-- The division. -/
theorem head_div (T : Tk x k kf ka kd y t o) (h : HAt x k c0 [] (fun g _ ↦ Gh y t o b g) g st) :
    Eventually (x.c.tr ([] ++ x.old)) (fun st' ↦ ∃ c g', HAt x k (cQ c) [] (fun g _ ↦ Gh y t o b g) g' st') st := by
  have n := T.nums
  have v := h.p.nv n
  have p := n.prods
  have h0 := n.nR0
  have h1 := n.nRl
  have h2 := n.PB
  have h3 := n.tt
  have h4 : nB y ≤ nB y * y.P := Nat.le_mul_of_pos_right _ n.P0
  have next : ∀ c g st, (c = true → y.nR < 2 ^ 32 ∧ t < 2 ^ 32) → HAt x k (cD c) [] (fun g _ ↦ Gh y t o b g) g st →
      Eventually (x.c.tr ([] ++ x.old)) (fun st' ↦ ∃ c g', HAt x k (cQ c) [] (fun g _ ↦ Gh y t o b g) g' st') st := fun c g st hc h ↦ by
    have v := h.p.nv n
    have hv : ∀ d : MachineData, Gh y t o b (setG (setG g 60 (BitVec.ofNat 64 (t / y.nR))) 61 (BitVec.ofNat 64 (t % y.nR))) := fun _ j h5 h6 ↦ by
      by_cases e1 : j = 61
      · subst e1; exact setG_eq
      · by_cases e2 : j = 60
        · subst e2; exact (setG_ne (by decide)).trans setG_eq
        · rw [setG_ne e1, setG_ne e2]; exact h.p j h5 h6
    refine (h.div (i := 60) (j := 61) (N := t) (D := y.nR) (a := .var 24) (d := .var 25) (b32 := c) (r := .rcx) T.ok T.pc (by decide) (by decide) (by decide) (by rw [T.F]; exact dv c)
      (h.p 24 (by decide) (by decide)) (h.p 25 (by decide) (by decide)) h0 (by omega) h3 hc (P' := fun g _ ↦ Gh y t o b g) (T.good0 (L.cut_shape _ _ _ _ _ _ _ _ _) rfl fun _ _ h ↦ ⟨b, h⟩)
      fun d _ _ ↦ hv d).monoR fun st' h' ↦ ⟨c, _, h'⟩
  have hor : t ||| y.nR < 2 ^ 64 := Nat.or_lt_two_pow h3 (by omega)
  refine h.walk T.ok T.pc W0 ⟨rfl, trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
  · have := cond_nb hl.2.1.1 (by nums v p; omega)
    nums_at v p at this
    omega
  · have hc := cond_nb hl.2.1.1 (by nums v p; exact ⟨hor, by omega⟩)
    nums_at v p at hc
    refine next true _ st' (fun _ ↦ ?_) (h.to T.ok (T.good0 (L.cut_shape _ _ _ _ _ _ _ _ _) rfl fun _ _ h ↦ ⟨b, h⟩) T.F hl e0t fun _ _ ↦ h.p)
    have h5 : t ≤ t ||| y.nR := Nat.left_le_or
    have h6 : y.nR ≤ t ||| y.nR := Nat.right_le_or
    omega
  · exact next false _ st' (fun h ↦ by cases h) (h.to T.ok (T.good0 (L.cut_shape _ _ _ _ _ _ _ _ _) rfl fun _ _ h ↦ ⟨b, h⟩) T.F hl e0f fun _ _ ↦ h.p)

/-- The ghosts that the edge to `c56` sets. -/
theorem range_gh (n : Nums y t) (h : Gh y t o b g) {E : Env} (hE : E.vars = g) :
    Gh y t o b (gOf [(62, loS), (63, hiS), (69, .bin .sub .W64 (.bin .shl .W64 hiS (.lit 10)) (.bin .shl .W64 loS (.lit 10)))] E) := by
  subst hE
  have v := h.nv n
  have p := n.prods
  have h1 := n.lohi
  have h2 := n.hiB
  have h3 := p.blk
  have h4 := n.lnB
  have h5 := n.st
  have h6 := p.top
  refine h.next rfl fun q hq _ ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · rw [nv_eval _ (by unfold loS; nums v p)]; unfold loS; nums v p; rfl
  · rw [nv_eval _ (by unfold hiS; nums v p; omega)]; unfold hiS; nums v p; rfl
  · rw [nv_eval _ (by unfold loS hiS; nums v p; omega)]; unfold loS hiS; nums v p
    show _ = BitVec.ofNat 64 (1024 * len y t)
    congr 1; unfold len; omega

/-- The range's words. -/
theorem head_range (T : Tk x k kf ka kd y t o) {c : Bool} (h : HAt x k (cQ c) [] (fun g _ ↦ Gh y t o b g) g st) :
    Eventually (x.c.tr ([] ++ x.old)) (fun st' ↦ ∃ g', HAt x k c56 [] (fun g _ ↦ Gh y t o b g) g' st') st := by
  have n := T.nums
  have v := h.p.nv n
  have p := n.prods
  have h1 := n.lohi
  have h2 := n.hiB
  have h3 := p.blk
  have h4 := n.lnB
  have h5 := n.st
  have h6 := p.top
  cases c with
  | false =>
    refine h.walk T.ok T.pc WQf ⟨trivial, trivial, trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
    · have := cond_nb hl.2.1.1 (by nums v p; omega)
      nums_at v p at this; omega
    · have := cond_nb hl.2.1.1 (by nums v p; omega)
      nums_at v p at this; omega
    · have := cond_nb hl.2.1.1 (by nums v p; omega)
      nums_at v p at this; omega
    · refine .done _ ⟨_, h.to T.ok (T.good0 (L.cut_shape _ _ _ _ _ _ _ _ _) rfl fun _ _ h ↦ ⟨b, h⟩) T.F hl eQf fun _ _ ↦ ?_⟩
      rw [show sQ WQf.S2 = _ from sQ_eq false]; exact range_gh n h.p rfl
  | true =>
    refine h.walk T.ok T.pc WQt ⟨trivial, trivial, trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
    · have := cond_nb hl.2.1.1 (by nums v p; omega)
      nums_at v p at this; omega
    · have := cond_nb hl.2.1.1 (by nums v p; omega)
      nums_at v p at this; omega
    · have := cond_nb hl.2.1.1 (by nums v p; omega)
      nums_at v p at this; omega
    · refine .done _ ⟨_, h.to T.ok (T.good0 (L.cut_shape _ _ _ _ _ _ _ _ _) rfl fun _ _ h ↦ ⟨b, h⟩) T.F hl eQt fun _ _ ↦ ?_⟩
      rw [show sQ WQt.S2 = _ from sQ_eq true]; exact range_gh n h.p rfl

/-- The repeat tags, and the number of dots. -/
theorem head_tags (T : Tk x k kf ka kd y t o) (h : HAt x k c56 [] (fun g _ ↦ Gh y t o b g) g st) :
    Eventually (x.c.tr ([] ++ x.old)) (fun st' ↦ ∃ g', HAt x k c83 [] (fun g _ ↦ Gh y t o b g) g' st') st := by
  have n := T.nums
  have v := h.p.nv n
  have p := n.prods
  have h1 := n.lohi
  have h2 := n.hiB
  have h3 := p.blk
  have h4 := n.lnB
  have h5 := n.st
  have h7 := n.rep
  have hln : hi y t + nB y * ln y t < 2 ^ 64 := by omega
  have hb : hasRep y t ↔ hi y t + nB y * ln y t ≤ y.T.repeats.size := by unfold hasRep; rw [p.blk', Nat.add_comm]
  -- the two places of the tags
  have no : ∀ {g : Nat → BitVec 64} {E : Env}, Gh y t o b g → E.vars = g → ¬ hasRep y t → Gh y t o b (gOf (s56 W56.S0) E) := fun {g E} hg hE hr ↦ by
    rw [s56_eq.1]
    refine hg.next hE fun q hq _ ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · show BitVec.ofNat 64 0 = BitVec.ofNat 64 (nRep y t); rw [nRep, ite_eq_right hr]
    · show BitVec.ofNat 64 1 = repP y t; rw [repP, ite_eq_right hr]; rfl
  have yes : ∀ {g : Nat → BitVec 64} {E : Env}, Gh y t o b g → E.vars = g → hasRep y t → Gh y t o b (gOf (s56 W56.S1) E) := fun {g E} hg hE hr ↦ by
    subst hE
    have v := hg.nv n
    rw [s56_eq.2]
    refine hg.next rfl fun q hq _ ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [nv_eval _ (by nums v p; omega)]; nums v p
      show _ = BitVec.ofNat 64 (nRep y t); rw [nRep, ite_eq_left hr]; rfl
    · show BinOp.apply .add .W64 (E.vars 32) (Sym.eval E (.bin .add .W64 (.bin .mul .W64 (.var 27) (.var 60)) (.var 62))) = repP y t
      rw [nv_eval _ (by nums v p)]; nums v p
      rw [ChunkWalk.add64, hg 32 (by decide) (by decide), repP, ite_eq_left hr, p.blk']; rfl
  have next : ∀ g st, HAt x k c74 [] (fun g _ ↦ Gh y t o b g) g st → Eventually (x.c.tr ([] ++ x.old)) (fun st' ↦ ∃ g', HAt x k c83 [] (fun g _ ↦ Gh y t o b g) g' st') st := fun g st h ↦ by
    have v := h.p.nv n
    refine h.walk T.ok T.pc W74 ⟨trivial, trivial⟩ ⟨fun st' hl ↦ .done _ ⟨_, h.to T.ok (T.good0 (L.cut_shape _ _ _ _ _ _ _ _ _) rfl fun _ _ h ↦ ⟨b, h⟩) T.F hl e74 fun _ _ ↦ ?_⟩, trivial⟩
    rw [s74_eq]
    have hc : ¬ hi y t < lo y t := by omega
    refine h.p.next rfl fun q hq _ ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [nv_eval _ (by unfold lenS; nums v p; omega)]; unfold lenS; nums v p; rw [ite_eq_left hc]; rfl
    · rw [nv_eval _ (by unfold lenS; nums v p; omega)]; unfold lenS; nums v p; rw [ite_eq_left hc]; rfl
  refine h.walk T.ok T.pc W56 ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
  · have := cond_nb hl.2.1.1 (by nums v p; omega)
    nums_at v p at this; omega
  · have := cond_nb hl.2.1.1 (by nums v p; omega)
    nums_at v p at this
    exact next _ st' (h.to T.ok (T.good0 (L.cut_shape _ _ _ _ _ _ _ _ _) rfl fun _ _ h ↦ ⟨b, h⟩) T.F hl e56b fun _ _ ↦ yes h.p rfl (hb.2 (by omega)))
  · have := cond_nb hl.2.1.1 (by nums v p; omega)
    nums_at v p at this
    exact next _ st' (h.to T.ok (T.good0 (L.cut_shape _ _ _ _ _ _ _ _ _) rfl fun _ _ h ↦ ⟨b, h⟩) T.F hl e56a fun _ _ ↦ no h.p rfl fun h' ↦ by have := hb.1 h'; omega)

/-- **From the entry to the number of dots.** -/
theorem head (T : Tk x k kf ka kd y t o) (h : HAt x k c0 [] (fun g _ ↦ Gh y t o b g) g st) :
    Eventually (x.c.tr ([] ++ x.old)) (fun st' ↦ ∃ g', HAt x k c83 [] (fun g _ ↦ Gh y t o b g) g' st') st :=
  (head_div T h).bindR fun _ ⟨_, _, h⟩ ↦ (head_range T h).bindR fun _ ⟨_, h⟩ ↦ head_tags T h

end

end ProverX64V3Clmul.Whir.Project.Body
