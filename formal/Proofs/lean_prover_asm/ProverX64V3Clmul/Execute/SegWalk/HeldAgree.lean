module

public import ProverX64V3Clmul.Execute.SegWalk.Agree
public import ProverX64V3Clmul.KeccakGkr.Blocks
public import ProverX64V3Clmul.Hints.Words

/-!
# Tables and vectors where memory agrees (x86-64)

A generic table (`table_agree`) and a `Vec`'s header and elements hold in a memory that agrees on their bytes; two headers at one place are one
(`vecHdr_unique`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open LeanVM LeanVM.Parameters
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverAsm.Model.Execute (Cell)
open ProverAsm.Model.Segments (Segment SegMem Over Event Fixup)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-! ## Ranges -/

section ranges

variable {d d' : DataMem}

/-- `ctrl - x` from the block's base `ctrl - c`, `x ≤ c`. -/
theorem sub_eq_base_add (ctrl : BitVec 64) {c x : Nat} (h : x ≤ c) :
    ctrl - BitVec.ofNat 64 x = (ctrl - BitVec.ofNat 64 c) + BitVec.ofNat 64 (c - x) := by
  have : BitVec.ofNat 64 c = BitVec.ofNat 64 (c - x) + BitVec.ofNat 64 x := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  rw [this]; ring

/-- `ctrl` from the block's base `ctrl - c`. -/
theorem eq_base_add (ctrl : BitVec 64) (c : Nat) :
    ctrl = (ctrl - BitVec.ofNat 64 c) + BitVec.ofNat 64 c := by ring

/-- The table's control bytes and full buckets agree where its block or its static group does. -/
theorem table_agree {size : Nat} {ctrl : BitVec 64} {mask : Nat}
    {ctrlB : Nat → UInt8}
    (hblk : mask ≠ 0 → AgreeAt d d' (ctrl - BitVec.ofNat 64 (size * (mask + 1)))
      (size * (mask + 1) + mask + 1 + 16))
    (hemp : mask = 0 → AgreeAt d d' ctrl 16 ∧ ∀ j < 16, ctrlB j = 0xFF) :
    AgreeAt d d' ctrl (mask + 16) ∧
      ∀ i ≤ mask, (ctrlB i).toNat < 0x80 → AgreeAt d d' (ctrl - BitVec.ofNat 64 (size * (i + 1))) size := by
  by_cases hm : mask = 0
  · obtain ⟨ha, hff⟩ := hemp hm
    subst hm
    refine ⟨ha.sub0 (by omega), fun i hi hf ↦ ?_⟩
    have : i = 0 := by omega
    subst this
    rw [hff 0 (by decide)] at hf
    exact absurd hf (by decide)
  · have hb := hblk hm
    refine ⟨?_, fun i hi _ ↦ ?_⟩
    · rw [eq_base_add ctrl (size * (mask + 1))]
      exact hb.sub (by omega)
    · rw [sub_eq_base_add ctrl (c := size * (mask + 1)) (Nat.mul_le_mul_left _ (by omega))]
      refine hb.sub ?_
      have e1 : size * (mask + 1) = size * (i + 1) + size * (mask - i) := by
        rw [← Nat.mul_add]; congr 1; omega
      have e2 : size * (mask - i) + size ≤ size * (mask + 1) := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
      omega

/-- The elements of a `Vec` of `size`-byte elements agree where its block does. -/
theorem vec_agree {v : VecHdr} {size len : Nat} (hblk : ∀ b ∈ v.block size, AgreeAt d d' b.1 b.2)
    (hle : len ≤ v.cap.toNat) : AgreeAt d d' v.ptr (size * len) := by
  by_cases hl : len = 0
  · subst hl; intro i hi; omega
  have hc : v.cap ≠ 0 := fun e ↦ by rw [e] at hle; simp at hle; omega
  have := hblk (v.ptr, size * v.cap.toNat) (by simpa [VecHdr.block] using hc)
  exact this.sub0 (Nat.mul_le_mul_left _ hle)

/-- Element `i` of a `Vec` agrees where its block does. -/
theorem vec_elem_agree {v : VecHdr} {size len : Nat}
    (hblk : ∀ b ∈ v.block size, AgreeAt d d' b.1 b.2) (hle : len ≤ v.cap.toNat) {i : Nat}
    (hi : i < len) : AgreeAt d d' (v.ptr + BitVec.ofNat 64 (size * i)) size :=
  (vec_agree hblk hle).sub (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi)

/-- Two `Vec` headers at one address are one. -/
theorem vecHdr_unique {a : BitVec 64} {v v' : VecHdr} {len len' : Nat} (h : VecHdrAt d a v len)
    (h' : VecHdrAt d a v' len') : v = v' := by
  obtain ⟨⟨-, hc⟩, ⟨-, hp⟩, -⟩ := h
  obtain ⟨⟨-, hc'⟩, ⟨-, hp'⟩, -⟩ := h'
  cases v; cases v'
  simp only [VecHdr.mk.injEq]
  exact ⟨BitVec.eq_of_toNat_eq (hc.symm.trans hc'), BitVec.eq_of_toNat_eq (hp.symm.trans hp')⟩

/-- `ctrlOff` of a size that is a multiple of 16. -/
theorem ctrlOff_of_dvd {size b : Nat} (h : size % 16 = 0) :
    HashTable.ctrlOff size b = size * b := by
  unfold HashTable.ctrlOff
  have : size * b % 16 = 0 := by rw [Nat.mul_mod, h]; simp
  omega

end ranges

/-! ## The machine where memory agrees -/

end

end ProverX64V3Clmul.Execute.SegWalk
