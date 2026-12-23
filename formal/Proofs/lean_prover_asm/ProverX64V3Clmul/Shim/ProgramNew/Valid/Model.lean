module

public import ProverAsm.Model.Shim.Decode

/-!
# `Program::new`'s check, as the machine code makes it

`instructionValid` (the verifier's check of one instruction's slots) is `asmValid`: slots `0` to `2`
zero, slot `3` the opcode `2^t` for `t ≤ 5`, then by `t` the slots the opcode leaves zero
(`zeroFrom`), a `DEREF`'s flags, a `KECCAK`'s flag word.

`pow2Test`: the machine code's test that `x` is a power of two, `x ^^^ (x - 1) > x - 1` (`x - 1`
wrapping at `0`); `kecModes`: its count of a `KECCAK` flag word's write modes, a population count
of the word's bits `5` to `12` plus bits `3` and `4`.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Valid

open ProverAsm.Model.Shim

@[expose] public section

/-- Slots `k` to `15` zero. -/
def zeroFrom (v : Nat → Nat) (k : Nat) : Bool := (List.range 16).all fun s ↦ s < k || v s == 0

/-- **The check of one instruction, by the opcode's index**: the arms of `.LJTI188_1`. -/
def asmValid (v : Nat → Nat) : Bool :=
  v 0 == 0 && v 1 == 0 && v 2 == 0 &&
    if v 3 = 1 ∨ v 3 = 2 ∨ v 3 = 16 then zeroFrom v 7
    else if v 3 = 4 then zeroFrom v 8
    else if v 3 = 8 then
      ((v 7, v 8) == (0, 0) || (v 7, v 8) == (1, 0) || (v 7, v 8) == (0, 1)) && zeroFrom v 9
    else if v 3 = 32 then keccakFlagsAreValid (v 14) && zeroFrom v 15
    else false

theorem instructionValid_eq (v : Nat → Nat) : instructionValid v = asmValid v := by
  have hr6 : List.range 6 = [0, 1, 2, 3, 4, 5] := rfl
  unfold instructionValid asmValid zeroFrom
  simp only [hr6, List.find?_cons, List.find?_nil]
  by_cases h1 : v 3 = 1
  · simp [h1]
  by_cases h2 : v 3 = 2
  · simp [h2]
  by_cases h4 : v 3 = 4
  · simp [h4]
  by_cases h8 : v 3 = 8
  · simp [h8]
  by_cases h16 : v 3 = 16
  · simp [h16]
  by_cases h32 : v 3 = 32
  · simp [h32]
  simp [h1, h2, h4, h8, h16, h32, beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2,
    beq_eq_false_iff_ne.mpr h4, beq_eq_false_iff_ne.mpr h8, beq_eq_false_iff_ne.mpr h16,
    beq_eq_false_iff_ne.mpr h32]

/-- A positive `x` below `2^(L+1)` and at least `2^L` has bit `L` set. -/
theorem testBit_log2_of_range {L y : Nat} (h1 : 2 ^ L ≤ y) (h2 : y < 2 ^ (L + 1)) :
    y.testBit L = true := by
  have hd : y / 2 ^ L = 1 := Nat.div_eq_of_lt_le (by omega) (by rw [Nat.pow_succ] at h2; omega)
  rw [Nat.testBit_eq_decide_div_mod_eq, hd]
  rfl

/-- A positive `x` that is not `2^(log2 x)` has bit `log2 x` set in `x - 1` too. -/
theorem testBit_pred_log2 {x : Nat} (h0 : 0 < x) (hne : x ≠ 2 ^ x.log2) :
    x.testBit x.log2 = true ∧ (x - 1).testBit x.log2 = true := by
  have hL1 : 2 ^ x.log2 ≤ x := Nat.log2_self_le (by omega)
  have hL2 : x < 2 ^ (x.log2 + 1) := Nat.lt_log2_self
  exact ⟨testBit_log2_of_range hL1 hL2, testBit_log2_of_range (by omega) (by omega)⟩

/-- A power of two is `2^(log2 x)`. -/
theorem eq_two_pow_log2 {x : Nat} (h : x.isPowerOfTwo) : x = 2 ^ x.log2 := by
  have h0 : 0 < x := Nat.pos_of_isPowerOfTwo h
  have hz := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo (by omega)).mpr h
  refine Classical.byContradiction fun hne => ?_
  obtain ⟨b1, b2⟩ := testBit_pred_log2 h0 hne
  have : (x &&& (x - 1)).testBit x.log2 = true := by rw [Nat.testBit_and, b1, b2]; rfl
  rw [hz, Nat.zero_testBit] at this
  cases this

/-- `2^k` is a power of two. -/
theorem isPowerOfTwo_two_pow (k : Nat) : (2 ^ k).isPowerOfTwo :=
  (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo (by have := Nat.one_le_two_pow (n := k); omega)).mp
    (by rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_self])

/-- **The machine code's power-of-two test** (`.LBB188_90`, `.LBB188_92`): for a positive `x`,
`x - 1 < x ^^^ (x - 1)` exactly when `x` is a power of two. -/
theorem pow2_test {x : Nat} (h0 : 0 < x) : x - 1 < x ^^^ (x - 1) ↔ x.isPowerOfTwo := by
  constructor
  · intro h
    refine Classical.byContradiction fun hp => ?_
    have hL2 : x < 2 ^ (x.log2 + 1) := Nat.lt_log2_self
    have hne : x ≠ 2 ^ x.log2 := fun he => hp (he ▸ isPowerOfTwo_two_pow _)
    obtain ⟨b1, b2⟩ := testBit_pred_log2 h0 hne
    have hlt : x ^^^ (x - 1) < 2 ^ x.log2 := Nat.lt_pow_two_of_testBit _ fun i hi => by
      rw [Nat.testBit_xor]
      rcases Nat.lt_or_ge x.log2 i with hi' | hi'
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hL2 (Nat.pow_le_pow_right (by omega) hi')),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by omega) hi'))]
        rfl
      · have hi2 : i = x.log2 := by omega
        subst hi2
        rw [b1, b2]
        rfl
    have := Nat.log2_self_le (n := x) (by omega)
    omega
  · intro hp
    have hx := eq_two_pow_log2 hp
    generalize x.log2 = k at hx
    subst hx
    have hk : (2 ^ k ^^^ (2 ^ k - 1)).testBit k = true := by
      rw [Nat.testBit_xor, Nat.testBit_two_pow_self,
        Nat.testBit_lt_two_pow (by have := Nat.one_le_two_pow (n := k); omega)]
      rfl
    have := Nat.ge_two_pow_of_testBit hk
    omega

end

end ProverX64V3Clmul.Shim.ProgramNew.Valid
