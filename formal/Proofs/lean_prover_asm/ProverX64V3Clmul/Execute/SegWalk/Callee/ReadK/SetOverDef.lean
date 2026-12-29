module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.ReadK.WritesDef

/-!
# Part of `SetOver` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegWalk.Callee.ReadK.SetOver`:
`bucket_off`, `bucket_base`, `probeAt_val`, `bytesAt_bytesOf`, `bytesAt_append_left`, `bytesAt_append`.
-/

namespace ProverAsm.Model.Segments.RawTable

@[expose] public section

variable {V : Type} {t : RawTable V} {m : Nat → Option V}

/-- The probe sequence reads only the mask, not the values. -/
theorem probeAt_val (f : Nat → V) (hh n : Nat) :
    ({ t with val := f } : RawTable V).probeAt hh n = t.probeAt hh n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [probeAt, ih]

end

end ProverAsm.Model.Segments.RawTable

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints

@[expose] public section

/-- Bucket `i` of `mask + 1`, from the block's base: `48·(mask - i)` bytes in. -/
theorem bucket_base {ctrl : BitVec 64} {mask i : Nat} (hi : i ≤ mask) :
    bucketAt ctrl i =
      (ctrl - BitVec.ofNat 64 (48 * (mask + 1))) + BitVec.ofNat 64 (48 * (mask - i)) := by
  unfold bucketAt
  rw [sub_eq_base_add ctrl (c := 48 * (mask + 1)) (x := 48 * (i + 1)) (by omega),
    show 48 * (mask + 1) - 48 * (i + 1) = 48 * (mask - i) by omega]

/-- Byte `o` of bucket `i`, from the block's base. -/
theorem bucket_off {ctrl : BitVec 64} {mask i : Nat} (hi : i ≤ mask) (o : Nat) :
    bucketAt ctrl i + BitVec.ofNat 64 o =
      (ctrl - BitVec.ofNat 64 (48 * (mask + 1))) + BitVec.ofNat 64 (48 * (mask - i) + o) := by
  rw [bucket_base hi, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem bytesAt_append {d : DataMem} {a : BitVec 64} {xs ys : List UInt8} (h₁ : BytesAt d a xs)
    (h₂ : BytesAt d (a + BitVec.ofNat 64 xs.length) ys) : BytesAt d a (xs ++ ys) := by
  intro j hj
  simp only [List.length_append] at hj
  by_cases hx : j < xs.length
  · rw [List.getElem_append_left hx]
    exact h₁ j hx
  · rw [List.getElem_append_right (by omega)]
    have := h₂ (j - xs.length) (by omega)
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show xs.length + (j - xs.length) = j by omega]
      at this

theorem bytesAt_append_left {d : DataMem} {a : BitVec 64} {xs ys : List UInt8}
    (h : BytesAt d a (xs ++ ys)) : BytesAt d a xs := fun j hj ↦ by
  have := h j (by simp only [List.length_append]; omega)
  rwa [List.getElem_append_left hj] at this

theorem bytesAt_bytesOf {d : DataMem} {a : BitVec 64} {k : Nat} (h : Mapped d a k) :
    BytesAt d a (bytesOf d a k) := by
  intro j hj
  simp only [bytesOf, List.length_map, List.length_range] at hj
  simp only [bytesOf, List.getElem_map, List.getElem_range]
  have := h j hj
  revert this
  cases d.get? (a + BitVec.ofNat 64 j) <;> simp

end

end ProverX64V3Clmul.Execute.SegWalk
