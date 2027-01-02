module

public import ProverX64V3Clmul.Whir.Project.Body.Alloc
public import ProverX64V3Clmul.Whir.Project.Body.Checks1

/-!
# The closure of `Terms::project`: from the entry to the first allocation

`head`: the division of the task by the number of ranges, the range's words, its repeat tags and the number of dots, up to `c83`. The code's panics do not occur: `Nums`.
-/

namespace ProverX64V3Clmul.Whir.Project.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Whir.Project.Walk

public section

/-- The numbers of an expression over the ghosts, as the task's numbers. -/
macro "nums_at " n:term " at " h:ident : tactic => `(tactic| (simp only [nv, nb, ok, okB, env_vars, Nat.reduceLeDiff, Nat.reduceSub, Nat.reducePow, ite_true, ite_false, Nat.reduceLT, true_and, and_true,
  false_implies, true_implies, implies_true, forall_const, Nat.not_lt_zero, Nat.and_self, decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_true', Bool.not_eq_false', Nat.le_refl,
  Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_false_iff, Bool.or_eq_false_iff, ($n).v24, ($n).v25, ($n).v26, ($n).v27, ($n).v29, ($n).v30, ($n).v31, ($n).v33, ($n).v53, ($n).v60, ($n).v61,
  ($n).v62, ($n).v63, ($n).v64, ($n).v65] at $h:ident))
macro "nums " n:term : tactic => `(tactic| (simp only [nv, nb, ok, okB, env_vars, Nat.reduceLeDiff, Nat.reduceSub, Nat.reducePow, ite_true, ite_false, Nat.reduceLT, true_and, and_true,
  false_implies, true_implies, implies_true, forall_const, Nat.not_lt_zero, Nat.and_self, decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_true', Bool.not_eq_false', Nat.le_refl,
  Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_false_iff, Bool.or_eq_false_iff, ($n).v24, ($n).v25, ($n).v26, ($n).v27, ($n).v29, ($n).v30, ($n).v31, ($n).v33, ($n).v53, ($n).v60, ($n).v61,
  ($n).v62, ($n).v63, ($n).v64, ($n).v65]))

def hiS : Sym := .ite (.cmp .ult .W64 (.var 27) (.bin .mul .W64 (.bin .add .W64 (.var 61) (.lit 1)) (.var 26))) (.var 27) (.bin .mul .W64 (.bin .add .W64 (.var 61) (.lit 1)) (.var 26))
def loS : Sym := .bin .mul .W64 (.var 26) (.var 61)
theorem sQ_eq : ∀ b : Bool, sQ (if b then WQt.S2 else WQf.S2) = [(62, loS), (63, hiS), (69, .bin .sub .W64 (.bin .shl .W64 hiS (.lit 10)) (.bin .shl .W64 loS (.lit 10)))] := by
  intro b; cases b <;> decide +kernel
theorem s56_eq : s56 W56.S0 = [(67, .lit 0), (68, .lit 1)] ∧
    s56 W56.S1 = [(67, .bin .sub .W64 (.var 63) (.var 62)), (68, .bin .add .W64 (.var 32) (.bin .add .W64 (.bin .mul .W64 (.var 27) (.var 60)) (.var 62)))] := by decide +kernel
def lenS : Sym := .ite (.not (.cmp .ult .W64 (.var 63) (.var 62))) (.bin .sub .W64 (.var 63) (.var 62)) (.lit 0)
theorem s74_eq : s74 = [(64, lenS), (65, .bin .mul .W64 (.var 31) lenS)] := by decide +kernel

variable [Host] {x : Fx} {k kf ka kd : Nat} {y : Project.Lay} {t : Nat} {o : BitVec 64} {b : Pt} {g : Nat → BitVec 64} {st : MachineState}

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

/-- The division. -/
theorem head_div (T : Tk x k kf ka kd y t o) (h : HAt x k c0 [] (fun g _ ↦ Gh y t o b g) g st) :
    Eventually (x.c.tr ([] ++ x.old)) (fun st' ↦ ∃ c g', HAt x k (cQ c) [] (fun g _ ↦ Gh y t o b g) g' st') st := by
  have n := T.nums
  have v := h.p.nv n
  have h0 := n.nR0
  have h1 := n.nRl
  have h2 := n.PB
  have h3 := n.tt
  have h4 : nB y ≤ nB y * y.P := Nat.le_mul_of_pos_right _ n.P0
  have next : ∀ c g st, (c = true → y.nR < 2 ^ 32 ∧ t < 2 ^ 32) → HAt x k (cD c) [] (fun g _ ↦ Gh y t o b g) g st →
      Eventually (x.c.tr ([] ++ x.old)) (fun st' ↦ ∃ c g', HAt x k (cQ c) [] (fun g _ ↦ Gh y t o b g) g' st') st := fun c g st hc h ↦ by
    have v := h.p.nv n
    refine (h.div (i := 60) (j := 61) (N := t) (D := y.nR) (a := .var 24) (d := .var 25) (b32 := c) (r := .rcx) T.ok T.pc (by decide) (by decide) (by decide) (by rw [T.F]; exact dv c)
      (h.p 24 (by decide) (by decide)) (h.p 25 (by decide) (by decide)) h0 (by omega) h3 hc (P' := fun g _ ↦ Gh y t o b g) (T.good0 (L.cut_shape _ _ _ _ _ _ _ _ _) rfl fun _ _ h ↦ ⟨b, h⟩)
      fun _ _ _ j h5 h6 ↦ ?_).monoR fun st' h' ↦ ⟨c, _, h'⟩
    by_cases e1 : j = 61
    · subst e1; exact setG_eq
    · refine (setG_ne (Ne.symm e1)).trans ?_
      by_cases e2 : j = 60
      · subst e2; exact setG_eq
      · exact (setG_ne (Ne.symm e2)).trans (h.p j h5 h6)
  refine h.walk T.ok T.pc W0 ⟨rfl, trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
  · have := hl.2.1.1
    rw [nb_eval _ (by nums v)] at this
    nums_at v at this
    omega
  · have hc := hl.2.1.1
    refine next true _ st' (fun _ ↦ ?_) (h.to T.ok (T.good0 (L.cut_shape _ _ _ _ _ _ _ _ _) rfl fun _ _ h ↦ ⟨b, h⟩) T.F hl e0t fun _ _ ↦ h.p)
    sorry
  · exact next false _ st' (fun h ↦ by cases h) (h.to T.ok (T.good0 (L.cut_shape _ _ _ _ _ _ _ _ _) rfl fun _ _ h ↦ ⟨b, h⟩) T.F hl e0f fun _ _ ↦ h.p)

/-- The range's words. -/
theorem head_range (T : Tk x k kf ka kd y t o) {c : Bool} (h : HAt x k (cQ c) [] (fun g _ ↦ Gh y t o b g) g st) :
    Eventually (x.c.tr ([] ++ x.old)) (fun st' ↦ ∃ g', HAt x k c56 [] (fun g _ ↦ Gh y t o b g) g' st') st := by
  sorry

end

end ProverX64V3Clmul.Whir.Project.Body
