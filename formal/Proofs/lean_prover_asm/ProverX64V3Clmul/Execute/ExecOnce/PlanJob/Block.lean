module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Kit
public import ProverAsm.Model.HashTable.Insert

/-!
# The block of the names' map

A table of `m + 1` buckets of 24 bytes, a power of two of at least 4, has one block (`tblBlk`): its buckets below the control bytes,
then the control bytes.

- `BlkN`: the block's numbers; its control bytes and buckets apart from each other.
- `BlkN.ctrl_in`, `BlkN.bk_in`: a group's bytes, a bucket's bytes in the block, as a cut's windows.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Statement.TranscriptTier

@[expose] public section

/-- The block of a table of `m + 1` buckets whose control bytes are at `ctrl`. -/
def tblBlk (ctrl : BitVec 64) (m : Nat) : Region := (ctrl - BitVec.ofNat 64 (24 * (m + 1)), 24 * (m + 1) + m + 1 + 16)

/-- **The numbers of the block**, which does not wrap around. -/
structure BlkN (ctrl : BitVec 64) (m : Nat) : Prop where
  le : 24 * (m + 1) ≤ ctrl.toNat
  hi : ctrl.toNat + m + 17 ≤ 2 ^ 64

end

public section

theorem toNat_sub_ofNat {x : BitVec 64} {n : Nat} (h : n ≤ x.toNat) : (x - BitVec.ofNat 64 n).toNat = x.toNat - n := by
  have hx := x.isLt
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact h),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- A table that is not the empty one has its one block. -/
theorem block_eq {ctrl : BitVec 64} {m : Nat} (hp : ∃ n, m + 1 = 2 ^ n) (h3 : 3 ≤ m) :
    HashTable.block 24 ctrl m = [tblBlk ctrl m] := by
  obtain ⟨n, hn⟩ := hp
  have h2 : 2 ≤ n := Classical.byContradiction fun h ↦ by
    have : 2 ^ n ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h4 : (m + 1) % 4 = 0 := by
    rw [hn, show n = 2 + (n - 2) by omega, Nat.pow_add, Nat.mul_mod_right]
  have ho : ctrlOff 24 (m + 1) = 24 * (m + 1) := by unfold ctrlOff; omega
  simp only [HashTable.block, show m ≠ 0 by omega, ↓reduceIte, ho, tblBlk]

theorem blkN_of {ctrl : BitVec 64} {m : Nat} (h : NoWrap (tblBlk ctrl m).1 (tblBlk ctrl m).2) : BlkN ctrl m := by
  unfold NoWrap tblBlk at h
  simp only at h
  have hx := ctrl.isLt
  have hle : 24 * (m + 1) ≤ ctrl.toNat := by
    refine Classical.byContradiction fun hlt ↦ ?_
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat] at h
    omega
  rw [toNat_sub_ofNat hle] at h
  exact ⟨hle, by omega⟩

namespace BlkN

variable {ctrl : BitVec 64} {m : Nat} (h : BlkN ctrl m)
include h

theorem fst : (tblBlk ctrl m).1.toNat = ctrl.toNat - 24 * (m + 1) := toNat_sub_ofNat h.le

theorem noWrap : NoWrap (tblBlk ctrl m).1 (tblBlk ctrl m).2 := by
  have h1 := h.le
  have h2 := h.hi
  unfold NoWrap
  rw [h.fst]
  simp only [tblBlk]
  omega

theorem ctrlN {j : Nat} (hj : j < m + 17) : (ctrl + BitVec.ofNat 64 j).toNat = ctrl.toNat + j :=
  toNat_add_ofNat _ _ (by have := h.hi; omega)

theorem bkN {i k : Nat} (hi : i ≤ m) (hk : k ≤ 24) :
    (bucketAt ctrl 24 i + BitVec.ofNat 64 k).toNat + (24 * i + 24) = ctrl.toNat + k := by
  have h1 := h.le
  have h2 := h.hi
  have h5 : (bucketAt ctrl 24 i).toNat = ctrl.toNat - 24 * (i + 1) := toNat_sub_ofNat (by omega)
  rw [toNat_add_ofNat _ _ (by omega), h5]
  omega

/-- The control bytes from `j` are in the block. -/
theorem ctrl_in {j n : Nat} (hj : j < m + 17) (hn : j + n ≤ m + 17) : Fun.Within (ctrl + BitVec.ofNat 64 j) n (tblBlk ctrl m) := by
  have h1 := h.le
  unfold Fun.Within
  rw [h.fst, h.ctrlN hj]
  simp only [tblBlk]
  omega

/-- A bucket's bytes are in the block. -/
theorem bk_in {i k n : Nat} (hi : i ≤ m) (hk : k + n ≤ 24) :
    Fun.Within (bucketAt ctrl 24 i + BitVec.ofNat 64 k) n (tblBlk ctrl m) := by
  have h1 := h.le
  have := h.bkN hi (k := k) (by omega)
  unfold Fun.Within
  rw [h.fst]
  simp only [tblBlk]
  omega

/-- A bucket does not wrap around. -/
theorem bk_noWrap {i : Nat} (hi : i ≤ m) : NoWrap (bucketAt ctrl 24 i) 24 := by
  have h1 := h.le
  have h2 := h.hi
  have := h.bkN hi (Nat.zero_le 24)
  rw [BitVec.add_zero] at this
  unfold NoWrap
  omega

/-- Two buckets are apart. -/
theorem bk_bk {i i' k : Nat} (hi : i ≤ m) (hi' : i' ≤ m) (hne : i ≠ i') (hk : k < 24) :
    ¬InRange (bucketAt ctrl 24 i') 24 (bucketAt ctrl 24 i + BitVec.ofNat 64 k) := by
  have h1 := h.bkN hi (Nat.le_of_lt hk)
  have h2 := h.bkN hi' (Nat.zero_le 24)
  rw [BitVec.add_zero] at h2
  rw [inRange_iff (h.bk_noWrap hi')]
  omega

/-- A control byte is in no bucket. -/
theorem ctrl_bk {i j : Nat} (hi : i ≤ m) (hj : j < m + 17) : ¬InRange (bucketAt ctrl 24 i) 24 (ctrl + BitVec.ofNat 64 j) := by
  have h2 := h.bkN hi (Nat.zero_le 24)
  rw [BitVec.add_zero] at h2
  rw [inRange_iff (h.bk_noWrap hi), h.ctrlN hj]
  omega

theorem ctrl_ne {j j' : Nat} (hj : j < m + 17) (hj' : j' < m + 17) (hne : j ≠ j') :
    ctrl + BitVec.ofNat 64 j ≠ ctrl + BitVec.ofNat 64 j' := fun he ↦ by
  have := congrArg BitVec.toNat he
  rw [h.ctrlN hj, h.ctrlN hj'] at this
  omega

theorem bk_ctrl {i j k : Nat} (hi : i ≤ m) (hj : j < m + 17) (hk : k < 24) :
    bucketAt ctrl 24 i + BitVec.ofNat 64 k ≠ ctrl + BitVec.ofNat 64 j := fun he ↦
  h.ctrl_bk hi hj (by rw [← he]; exact inRange_base_add hk)

end BlkN

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob
