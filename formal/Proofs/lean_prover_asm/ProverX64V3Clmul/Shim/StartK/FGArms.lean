module

public import ProverX64V3Clmul.Shim.StartK.FGModel

/-!
# `decode_hint` leaves a suffix of the arm sizes

`AllocArm` takes its sizes from the front of `arm_sizes`; every other kind leaves them.
-/

namespace ProverX64V3Clmul.Shim.StartK

open ProverX64V3Clmul.Shim.Start
open ProverAsm.Model.Shim ProverAsm.Model.Execute

@[expose] public section

/-! ## `decode_hint`'s arm sizes -/

/-- Every result of `x` that succeeds leaves a suffix of `arms`. -/
def Suf (arms : List Nat) (x : Dec (RHint × List Nat)) : Prop :=
  ∀ o p o', x o = .ok (p, o') → ∃ n, p.2 = arms.drop n

theorem Suf.bind {β : Type} {arms : List Nat} {x : Dec β} {f : β → Dec (RHint × List Nat)}
    (hf : ∀ b, Suf arms (f b)) : Suf arms (x >>= f) := fun o p o' h ↦ by
  obtain ⟨a, o1, -, h2⟩ := bind_ok h
  exact hf a o1 p o' h2

theorem Suf.bind_pure {β : Type} {arms : List Nat} {a : β} {f : β → Dec (RHint × List Nat)}
    (hf : Suf arms (f a)) : Suf arms (Pure.pure a >>= f) := fun o p o' h ↦ by
  obtain ⟨a', o1, h1, h2⟩ := bind_ok h
  have e : (Except.ok (a, o) : Except Nat (β × List Bool)) = .ok (a', o1) := h1
  cases e
  exact hf o p o' h2

theorem Suf.bind_fail {β : Type} {arms : List Nat} {s : Nat} {f : β → Dec (RHint × List Nat)} :
    Suf arms (ProverAsm.Model.Shim.fail s >>= f) := fun o p o' h ↦ by
  obtain ⟨a', o1, h1, -⟩ := bind_ok h
  have e : (Except.error s : Except Nat (β × List Bool)) = .ok (a', o1) := h1
  cases e

theorem Suf.pure {arms : List Nat} {a : RHint × List Nat} (h : ∃ n, a.2 = arms.drop n) :
    Suf arms (Pure.pure a) := fun o p o' he ↦ by
  have e : (Except.ok (a, o) : Except Nat _) = .ok (p, o') := he
  cases e
  exact h

theorem Suf.fail {arms : List Nat} (s : Nat) : Suf arms (ProverAsm.Model.Shim.fail s) :=
  fun o p o' he ↦ by
    have e : (Except.error s : Except Nat ((RHint × List Nat) × List Bool)) = .ok (p, o') := he
    cases e

set_option linter.unusedTactic false in
/-- **`decode_hint`'s arm sizes left** are a suffix of those it is given. -/
theorem decodeHint_arms {rec : List Nat} {names : List String} {arms : List Nat} {o o' : List Bool}
    {h : RHint} {a : List Nat} (he : decodeHint rec names arms o = .ok ((h, a), o')) :
    ∃ n, a = arms.drop n := by
  have key : ∀ X : Dec (RHint × List Nat), Suf arms X → X o = .ok ((h, a), o') →
      ∃ n, a = arms.drop n := fun X hX hx ↦ hX o _ o' hx
  refine key _ ?_ he
  unfold decodeHint
  dsimp only
  split <;>
    repeat (first
      | with_reducible exact Suf.fail _
      | with_reducible exact Suf.bind_fail
      | with_reducible exact Suf.pure ⟨_, rfl⟩
      | with_reducible exact Suf.pure ⟨0, (List.drop_zero).symm⟩
      | with_reducible apply Suf.bind_pure
      | (with_reducible apply Suf.bind; intro _)
      | split
      | dsimp only)

/-- The run of the arm sizes a successful `decode_hint` leaves: as many dropped as it used. -/
theorem decodeHint_drop {rec : List Nat} {names : List String} {arms : List Nat} {orc : List Bool}
    {h : RHint} {a : List Nat} (he : Consumes (decodeHint rec names arms) orc (.ok (h, a))) :
    a = arms.drop (arms.length - a.length) := by
  obtain ⟨n, rfl⟩ := decodeHint_arms (he.run)
  rw [List.length_drop]
  by_cases hn : n ≤ arms.length
  · rw [show arms.length - (arms.length - n) = n by omega]
  · rw [List.drop_eq_nil_of_le (show arms.length ≤ n by omega), show arms.length - n = 0 by omega,
      Nat.sub_zero, List.drop_length]

end

end ProverX64V3Clmul.Shim.StartK
