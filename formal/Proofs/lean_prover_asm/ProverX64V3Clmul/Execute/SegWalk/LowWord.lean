module

public import ProverX64V3Clmul.Execute.LoopEnv

/-!
# A word's low bytes (x86-64)
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

public section

theorem wordOf_split (d : DataMem) (a : BitVec 64) (n m : Nat) :
    wordOf d a (n + m) = wordOf d a n + 256 ^ n * wordOf d (a + BitVec.ofNat 64 n) m := by
  unfold wordOf
  rw [List.range_add, List.map_append, List.sum_append, List.map_map, ← List.sum_map_mul_left]
  congr 2
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, BitVec.add_assoc, ← BitVec.ofNat_add, pow_add]
  ring

theorem wordOf_lt_pow (d : DataMem) (a : BitVec 64) (n : Nat) : wordOf d a n < 256 ^ n := by
  induction n with
  | zero => simp [wordOf]
  | succ n ih =>
    rw [wordOf_split, pow_succ]
    have h1 : wordOf d (a + BitVec.ofNat 64 n) 1 < 256 := by
      simp only [wordOf, List.range_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        pow_zero, mul_one, add_zero]
      exact UInt8.toNat_lt _
    nlinarith

/-- **A word's low bytes**: the first `n` of its `n + m` bytes hold it modulo `256 ^ n`. -/
theorem wordAt_low {d : DataMem} {a : BitVec 64} {n m v : Nat} (h : WordAt d a (n + m) v) :
    WordAt d a n (v % 256 ^ n) := by
  refine ⟨fun i hi ↦ h.1 i (by omega), ?_⟩
  rw [← h.2, wordOf_split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (wordOf_lt_pow d a n)]

end

end ProverX64V3Clmul.Execute.SegWalk
