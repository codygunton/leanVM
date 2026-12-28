module

public import ProverAsm.Model.HashTable.Insert
public import ProverX64V3Clmul.Execute.SegWalk.Callee.ReadK.Writes

/-!
# A segment's machine after a write to an overlay cell (x86-64)

An overlay cell lives in its bucket of the overlay table, its 32 bytes at the bucket's `8`
(`Segment::over`'s result). `read`, `bump` and `store` rewrite them in place; `SegMem.setSlot` is
that write in the model, and `SegHdrs.setOver` the tables after it: the bucket's value with the new
cell, the blocks and the static groups the old ones.

- `HashTable.RawTable.Rep.setVal`, `Segments.RawTable.Rep.setVal`: a full bucket's value rewritten
  in place, the map with its key's value the new one;
- `SegHeld.setOver`: an overlay cell's 32 bytes rewritten, the machine `s.setSlot c x`.
-/

namespace ProverAsm.Runtime.HashTable.RawTable

@[expose] public section

variable {K V : Type} [DecidableEq K] {hash : K → Nat} {t : RawTable K V} {m : K → Option V}

end

end ProverAsm.Runtime.HashTable.RawTable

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

open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')

open ProverAsm.Model.Segments (Segment SegMem Over setAt)

open ProverAsm.Model.Execute (Cell)

open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-! ## The overlay's block -/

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

/-! ## The write -/

section

variable [Kraken.Labels] {σ : RtState} {d d' : DataMem} {sa : BitVec 64} {h : SegHdrs}
  {s : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr}
  {tb : Option GPowHdr}

end

end

end ProverX64V3Clmul.Execute.SegWalk
