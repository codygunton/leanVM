module

public import Bridge.ProverAsm.Statement.Runtime.Basic

/-!
# A word whose bytes moved, a word's bound

- `WordAt.move`: the `n` bytes at `a'` of `d'` those at `a` of `d` hold the same word;
- `WordAt.lt_pow`: a word of `n` bytes is below `256 ^ n`.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- **A word moved with its bytes**: the `n` bytes at `a'` of `d'` those at `a` of `d`. -/
theorem WordAt.move {d d' : DataMem} {a a' : BitVec 64} {n v : Nat} (h : WordAt d a n v)
    (he : ∀ i < n, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    WordAt d' a' n v := by
  refine ⟨fun i hi ↦ by rw [he i hi]; exact h.1 i hi, ?_⟩
  rw [← h.2]
  unfold wordOf
  congr 1
  exact List.map_congr_left fun i hi ↦ by rw [he i (List.mem_range.mp hi)]

/-- The little-endian number in `n` bytes is below `256 ^ n`. -/
theorem wordOf_lt_pow (d : DataMem) (a : BitVec 64) : ∀ n, wordOf d a n < 256 ^ n
  | 0 => by simp [wordOf]
  | n + 1 => by
    have ih := wordOf_lt_pow d a n
    have e : wordOf d a (n + 1) = wordOf d a n +
        ((d.get? (a + BitVec.ofNat 64 n)).getD 0).toNat * 256 ^ n := by
      simp only [wordOf, List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton]
    have hb := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 n)).getD 0)
    have h1 : ((d.get? (a + BitVec.ofNat 64 n)).getD 0).toNat * 256 ^ n ≤ 255 * 256 ^ n :=
      Nat.mul_le_mul_right _ (by omega)
    rw [e, Nat.pow_succ]
    omega

/-- A word of `n` bytes is below `256 ^ n`. -/
theorem WordAt.lt_pow {d : DataMem} {a : BitVec 64} {n v : Nat} (h : WordAt d a n v) :
    v < 256 ^ n :=
  h.2 ▸ wordOf_lt_pow d a n

end

end ProverAsm.Runtime
