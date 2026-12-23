module

public import ProverX64V3Clmul.Shim.ProgramNew.Enc.Flags

/-!
# An instruction's tuple, word by word

`encode` puts the opcode's power first, then the powers of the offsets the arm hands `g_pow`
(`opnds`), then the words the arm reads from the instruction (`extraOf`: a `SET`'s limbs, a
`DEREF`'s flags, a `KECCAK`'s flag word), zeros after (`tupOf_eq`). `tupOf_getD` reads word `i`.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Enc

open ProverAsm.Model.Shim (encode gPowWord flagNat keccakFlagWord_lane decodeFlags_word)
open ProverAsm.Model.Execute (Op)
open ProverX64V3Clmul.Shim.ProgramNew

@[expose] public section

/-- The words an arm reads from the instruction, after the offsets' powers. -/
def extraOf : Op → List Nat
  | .set _ k => [k.c0.lane.toNat, k.c1.lane.toNat, k.c2.lane.toNat]
  | .deref _ _ _ mode => [if mode = .pc then 1 else 0, if mode = .fp then 1 else 0]
  | .keccak _ _ _ _ _ _ f => [flagNat f.toKeccakFlagBits]
  | _ => []

/-- The tuple's words before the zeros. -/
def headOf (op : Op) : List Nat := gPowWord (opTag op) :: (opnds op).map gPowWord ++ extraOf op

theorem headOf_length (op : Op) : (headOf op).length ≤ 12 := by
  cases op <;> simp [headOf, opnds, extraOf]

/-- **An instruction's tuple**: its head, then zeros. -/
theorem tupOf_eq (op : Op) : tupOf op = headOf op ++ List.replicate (12 - (headOf op).length) 0 := by
  cases op with
  | keccak m tail b8 cap out x f =>
    have hv := (decodeFlags_word f).2
    rw [keccakFlagWord_lane] at hv
    simp only [tupOf, encode, keccakFlagWord_lane, hv, ↓reduceIte, Option.getD_some]
    rfl
  | _ => rfl

/-- **Word `i` of the tuple**: the opcode's power, an offset's power, a word the arm reads, or `0`. -/
theorem tupOf_getD (op : Op) (i : Nat) :
    (tupOf op).getD i 0 = (headOf op).getD i 0 := by
  rw [tupOf_eq, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  by_cases h : i < (headOf op).length
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_append_right (by omega), List.getElem?_eq_none (l := headOf op) (by omega),
      List.getElem?_replicate]
    split <;> rfl

/-- Word `0` is the opcode's power. -/
theorem tup_zero (op : Op) : (tupOf op).getD 0 0 = gPowWord (opTag op) := by
  rw [tupOf_getD]; rfl

/-- Word `s + 1` is offset `s`'s power. -/
theorem tup_opnd (op : Op) {s : Nat} (hs : s < (opnds op).length) :
    (tupOf op).getD (s + 1) 0 = gPowWord (opnds op)[s] := by
  rw [tupOf_getD, headOf, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simpa using hs), List.getElem?_cons_succ]
  simp [hs]

/-- Word `1 + L + e` is the arm's read word `e`, `L` the offsets' count. -/
theorem tup_extra (op : Op) {e : Nat} (he : e < (extraOf op).length) :
    (tupOf op).getD ((opnds op).length + 1 + e) 0 = (extraOf op)[e] := by
  rw [tupOf_getD, headOf, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
  simp [he]

/-- The tuple's words are below `2^64`. -/
theorem tupOf_lt (op : Op) (i : Nat) : (tupOf op).getD i 0 < 2 ^ 64 := by
  have hg : ∀ e, gPowWord e < 2 ^ 64 := fun e => UInt64.toNat_lt _
  have hmem : ∀ x ∈ headOf op, x < 2 ^ 64 := by
    intro x hx
    simp only [headOf, List.mem_cons, List.mem_append, List.mem_map] at hx
    rcases hx with (rfl | ⟨e, -, rfl⟩) | hx
    · exact hg _
    · exact hg _
    · cases op with
      | set o k =>
        simp only [extraOf, List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> exact UInt64.toNat_lt _
      | deref o1 o2 o3 mode =>
        simp only [extraOf, List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl <;> split <;> decide
      | keccak m tail b8 cap out x f =>
        simp only [extraOf, List.mem_cons, List.mem_nil_iff, or_false] at hx
        subst hx
        exact lt_trans (ProverAsm.Model.Shim.flagNat_lt _) (by decide)
      | _ => simp [extraOf] at hx
  rw [tupOf_getD, List.getD_eq_getElem?_getD]
  by_cases h : i < (headOf op).length
  · rw [List.getElem?_eq_getElem h]
    exact hmem _ (List.getElem_mem h)
  · rw [List.getElem?_eq_none (by omega)]
    exact Nat.two_pow_pos 64

/-- The words past the head are zero. -/
theorem tup_zeroes (op : Op) {i : Nat} (hi : (headOf op).length ≤ i) : (tupOf op).getD i 0 = 0 := by
  rw [tupOf_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]
  rfl

end

end ProverX64V3Clmul.Shim.ProgramNew.Enc
