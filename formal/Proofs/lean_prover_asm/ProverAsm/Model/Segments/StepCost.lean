module

public import ProverAsm.Model.Segments.UsedBound
import ProverAsm.Heavy

/-!
# What a computation of the loop adds to a measure of the machine

`CostS μ n x`: the computation `x` raises the measure `μ` of the machine by at most `n`, with a rule for each way to build a computation. `ListCount.lean` uses it for the lengths of a
segment's lists.
-/

namespace ProverAsm.Model.Execute

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover Machine

@[expose] public section

variable {M : Type} {α β γ : Type} {μ : M → Nat}

/-- Where `x` succeeds, it raises `μ` by at most `n`. -/
def CostS (μ : M → Nat) (n : Nat) (x : MachineM M α) : Prop := ∀ m a m', x m = .ok (a, m') → μ m' ≤ μ m + n

namespace CostS

theorem mono {n n' : Nat} {x : MachineM M α} (h : CostS μ n x) (hn : n ≤ n') : CostS μ n' x :=
  fun m a m' hx ↦ (h m a m' hx).trans (Nat.add_le_add_left hn _)

theorem pure (n : Nat) (a : α) : CostS μ n (Pure.pure a : MachineM M α) := by
  intro m _ m' h; cases h; exact Nat.le_add_right _ _

theorem throw (n : Nat) (e : Fault) : CostS μ n (MonadExcept.throw e : MachineM M α) := by
  intro _ _ _ h; cases h

theorem lift (n : Nat) (x : Except Fault α) : CostS μ n (MonadLiftT.monadLift x : MachineM M α) := by
  intro m a m' h
  cases x with
  | error => cases h
  | ok => cases h; exact Nat.le_add_right _ _

/-- What `x` costs comes off what is left for the rest. -/
theorem bind {n a : Nat} {x : MachineM M α} {f : α → MachineM M β} (hx : CostS μ a x) (ha : a ≤ n)
    (hf : ∀ v, CostS μ (n - a) (f v)) : CostS μ n (x >>= f) := by
  intro m b m' h
  rw [MachineM.bind_apply] at h
  cases hxm : x m with
  | error => rw [hxm] at h; cases h
  | ok p =>
    rw [hxm] at h
    have h1 := hx m p.1 p.2 hxm
    have h2 := hf p.1 p.2 b m' h
    omega

/-- After a computation that leaves the machine alone, with its result. -/
theorem liftBind {n : Nat} {x : Except Fault α} {f : α → MachineM M β} (hf : ∀ v, x = .ok v → CostS μ n (f v)) :
    CostS μ n ((MonadLiftT.monadLift x : MachineM M α) >>= f) := by
  intro m b m' h
  rw [MachineM.bind_apply] at h
  cases x with
  | error => cases h
  | ok v => exact hf v rfl m b m' h

theorem discard {n : Nat} {x : MachineM M α} (hx : CostS μ n x) : CostS μ n (Functor.discard x) := by
  intro m b m' h
  rw [MachineM.discard_apply] at h
  cases hxm : x m with
  | error => rw [hxm] at h; cases h
  | ok p => rw [hxm] at h; cases h; exact hx m p.1 p.2 hxm

theorem forM {f : γ → MachineM M PUnit} (hf : ∀ a, CostS μ 0 (f a)) : ∀ l : List γ, CostS μ 0 (l.forM f)
  | [] => pure 0 _
  | a :: l => bind (hf a) (Nat.le_refl 0) fun _ ↦ forM hf l

theorem foldlM {f : β → γ → MachineM M β} (w : γ → Nat) (hf : ∀ b a, CostS μ (w a) (f b a)) :
    ∀ (l : List γ) (b : β), CostS μ (l.map w).sum (l.foldlM f b)
  | [], b => pure _ b
  | a :: l, b => by
    rw [List.foldlM_cons, List.map_cons, List.sum_cons]
    refine bind (hf b a) (Nat.le_add_right _ _) fun b' ↦ ?_
    rw [Nat.add_sub_cancel_left]
    exact foldlM w hf l b'

theorem mapM {f : γ → MachineM M β} (hf : ∀ a, CostS μ 1 (f a)) : ∀ l : List γ, CostS μ l.length (l.mapM f)
  | [] => by rw [List.mapM_nil]; exact pure _ _
  | a :: l => by
    rw [List.mapM_cons, List.length_cons]
    refine bind (hf a) (Nat.le_add_left _ _) fun b ↦ ?_
    rw [Nat.add_sub_cancel]
    exact bind (mapM hf l) (Nat.le_refl _) fun _ ↦ pure _ _

/-- A `mapM` that succeeds gives one result for each element. -/
theorem mapM_len {f : γ → Except Fault β} : ∀ {l : List γ} {bs : List β}, l.mapM f = .ok bs → bs.length = l.length
  | [], bs, h => by
    rw [List.mapM_nil] at h
    cases h
    rfl
  | a :: l, bs, h => by
    rw [List.mapM_cons] at h
    simp only [Bind.bind, Except.bind] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i xs hxs
        cases h
        exact congrArg (· + 1) (mapM_len hxs)

end CostS

end

end ProverAsm.Model.Execute

#guard_axioms ProverAsm.Model.Execute.CostS.mapM_len
