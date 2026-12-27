module

import ProverAsm.Heavy

/-!
# Sets of small numbers as the bits of one number

A check that all numbers of a list are different costs a comparison for each pair. With the numbers seen so far as the
bits of one `Nat`, it costs one test for each number, and the kernel does the arithmetic with big numbers. The names are
those of `Nat` itself, with no instances, so the kernel has less to unfold.

- `hasBit`, `addBit`: the test and the step. `hasBit_self`, `hasBit_old`: what they mean together.
- `scanOwn`: the numbers of `os` are different, and none is one of `ks`. `scanOwn_sound` is its meaning. The bit of a
  number is its rest modulo `m`. Two numbers with one rest make the check fail, so a good `m` must be found outside.
-/

namespace ProverAsm.Witness.Bits

@[expose] public section

/-- The bit `r` of `s`. -/
def hasBit (s r : Nat) : Bool := !(Nat.beq (Nat.land 1 (Nat.shiftRight s r)) 0)

/-- `s` with the bit `r`. -/
def addBit (s r : Nat) : Nat := Nat.lor s (Nat.shiftLeft 1 r)

theorem hasBit_eq (s r : Nat) : hasBit s r = s.testBit r := by
  show (!(Nat.beq (Nat.land 1 (Nat.shiftRight s r)) 0)) = (Nat.land 1 (Nat.shiftRight s r) != 0)
  generalize Nat.land 1 (Nat.shiftRight s r) = x
  cases x <;> rfl

theorem hasBit_add (s r k : Nat) : hasBit (addBit s r) k = (hasBit s k || decide (r = k)) := by
  have e : addBit s r = s ||| 2 ^ r := congrArg (s ||| ·) (Nat.one_shiftLeft r)
  rw [hasBit_eq, hasBit_eq, e, Nat.testBit_or, Nat.testBit_two_pow]

theorem hasBit_self (s r : Nat) : hasBit (addBit s r) r = true := by
  rw [hasBit_add, decide_eq_true (rfl : r = r), Bool.or_true]

theorem hasBit_old {s r k : Nat} (h : hasBit (addBit s r) k = false) : hasBit s k = false := by
  rw [hasBit_add] at h
  exact (Bool.or_eq_false_iff.mp h).1

/-- The numbers of `os` are different, not among the bits `seen`, and not in `ks`. -/
noncomputable def scanOwn (m : Nat) (ks os : List Nat) : Nat → Bool :=
  @List.rec Nat (fun _ ↦ Nat → Bool) (fun seen ↦ ks.all fun k ↦ !(hasBit seen (Nat.mod k m)))
    (fun o _ ih seen ↦ !(hasBit seen (Nat.mod o m)) && ih (addBit seen (Nat.mod o m))) os

theorem scanOwn_sound {m : Nat} {ks : List Nat} : ∀ {os : List Nat} {seen : Nat}, scanOwn m ks os seen = true →
    os.Nodup ∧ (∀ o ∈ os, hasBit seen (Nat.mod o m) = false) ∧
      ∀ k ∈ ks, k ∉ os ∧ hasBit seen (Nat.mod k m) = false
  | [], seen, h => by
    have h : (ks.all fun k ↦ !(hasBit seen (Nat.mod k m))) = true := h
    refine ⟨List.nodup_nil, fun _ ho => absurd ho List.not_mem_nil, fun k hk => ⟨List.not_mem_nil, ?_⟩⟩
    have hb : (!(hasBit seen (Nat.mod k m))) = true := List.all_eq_true.mp h k hk
    rwa [Bool.not_eq_true'] at hb
  | o :: os, seen, h => by
    have h : (!(hasBit seen (Nat.mod o m)) && scanOwn m ks os (addBit seen (Nat.mod o m))) = true := h
    rw [Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨g1, g2, g3⟩ := scanOwn_sound h.2
    refine ⟨List.nodup_cons.mpr ⟨fun hm => ?_, g1⟩, fun o' ho' => ?_,
      fun k hk => ⟨fun hm => ?_, hasBit_old (g3 k hk).2⟩⟩
    · exact Bool.noConfusion ((hasBit_self seen (Nat.mod o m)).symm.trans (g2 o hm))
    · rcases List.mem_cons.mp ho' with e | ho'
      · rw [e]
        exact h.1
      · exact hasBit_old (g2 o' ho')
    · rcases List.mem_cons.mp hm with e | hm
      · have := (g3 k hk).2
        rw [e, hasBit_self] at this
        exact Bool.noConfusion this
      · exact (g3 k hk).1 hm

end

#guard_axioms scanOwn_sound

end ProverAsm.Witness.Bits
