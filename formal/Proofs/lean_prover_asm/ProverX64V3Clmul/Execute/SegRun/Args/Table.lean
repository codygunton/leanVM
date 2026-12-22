module

public import ProverX64V3Clmul.Execute.SegRun.Args.Facts
public import ProverAsm.Runtime.Bytes

/-!
# `Prediction::args`: the seeds' table in memory

- `emptyTbl_rep`: hashbrown's empty table holds no seed;
- `blk_ctrl`, `blk_bucket`: the control bytes and each bucket lie in the table's block
  (`cellTableBlock`), which does not wrap;
- `TblAt.keep`: memory that agrees on the block holds the same table;
- `TblAt.insert`: memory with the slot's control byte and its mirror the key's `h2` and the slot's
  bucket the new entry, the rest of the block kept, holds `setSlot`'s table.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Args

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Model.Execute (Cell)
open ProverAsm.Model.Segments (foldHash)
open ProverAsm.Runtime.HashTable (RawTable ctrlLen ctrlEmpty)

public section

/-! ## The empty table -/

/-- **hashbrown's empty table holds no seed.** -/
theorem emptyTbl_rep : emptyTbl.Rep foldHash (fun _ ↦ none) where
  pow2 := ⟨0, rfl⟩
  small := .inl rfl
  empty := fun _ ↦ ⟨rfl, rfl, fun _ _ ↦ rfl⟩
  ctrlOk := fun _ _ ↦ .inl rfl
  mirror := fun j _ ↦ by simp [RawTable.trail, emptyTbl]
  full := fun _ _ h ↦ by simp [emptyTbl, RawTable.Full, ctrlEmpty] at h
  h2Ok := fun _ _ h ↦ by simp [emptyTbl, RawTable.Full, ctrlEmpty] at h
  uniq := fun _ _ _ _ h ↦ by simp [emptyTbl, RawTable.Full, ctrlEmpty] at h
  reach := fun _ _ h ↦ by cases h
  items := by decide
  growth := by decide

theorem seedsUpTo_zero (p : ProverAsm.Model.Segments.Prediction ProverAsm.Model.Segments.Arg)
    (k : Nat) : seedsUpTo p k 0 = fun _ ↦ none := by
  funext x; simp [seedsUpTo, seedMap]

/-! ## The block -/

/-- The block does not wrap: `ctrl` at least the buckets' bytes, the control bytes below `2 ^ 64`. -/
theorem blk_bounds {ctrl : BitVec 64} {m : Nat}
    (h : NoWrap (cellTableBlock ctrl m).1 (cellTableBlock ctrl m).2) :
    40 * (m + 1) ≤ ctrl.toNat ∧ ctrl.toNat + m + 17 ≤ 2 ^ 64 ∧
      (cellTableBlock ctrl m).1.toNat = ctrl.toNat - 40 * (m + 1) := by
  unfold NoWrap cellTableBlock at h
  simp only at h
  have hc := ctrl.isLt
  by_cases hle : 40 * (m + 1) ≤ ctrl.toNat
  · have he : (ctrl - BitVec.ofNat 64 (40 * (m + 1))).toNat = ctrl.toNat - 40 * (m + 1) := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (show 40 * (m + 1) < 2 ^ 64 by omega)]
      omega
    rw [he] at h
    refine ⟨hle, by omega, he⟩
  · exfalso
    have hlt : 40 * (m + 1) % 2 ^ 64 = 40 * (m + 1) % 2 ^ 64 := rfl
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat] at h
    have h1 : 40 * (m + 1) % 2 ^ 64 ≤ 40 * (m + 1) := Nat.mod_le _ _
    by_cases hm : 40 * (m + 1) < 2 ^ 64
    · rw [Nat.mod_eq_of_lt hm] at h
      rw [show 2 ^ 64 - 40 * (m + 1) + ctrl.toNat = 2 ^ 64 + ctrl.toNat - 40 * (m + 1) by omega,
        Nat.mod_eq_of_lt (by omega)] at h
      omega
    · omega

/-- Control byte `j` (`j + n ≤ mask + 17`) in the block. -/
theorem blk_ctrl {ctrl : BitVec 64} {m : Nat}
    (h : NoWrap (cellTableBlock ctrl m).1 (cellTableBlock ctrl m).2) {j n : Nat}
    (hj : j + n ≤ m + 17) (hn : 0 < n) : Within (ctrl + BitVec.ofNat 64 j) n (cellTableBlock ctrl m) := by
  obtain ⟨h1, h2, h3⟩ := blk_bounds h
  have hj' : (ctrl + BitVec.ofNat 64 j).toNat = ctrl.toNat + j := toNat_add_ofNat _ _ (by omega)
  have h4 : (cellTableBlock ctrl m).2 = 40 * (m + 1) + m + 1 + 16 := rfl
  unfold Within
  rw [hj', h3, h4]
  omega

/-- Bucket `i ≤ mask`'s 40 bytes in the block. -/
theorem blk_bucket {ctrl : BitVec 64} {m : Nat}
    (h : NoWrap (cellTableBlock ctrl m).1 (cellTableBlock ctrl m).2) {i : Nat} (hi : i ≤ m) :
    Within (HashTable.bucketAt ctrl 40 i) 40 (cellTableBlock ctrl m) ∧
      (HashTable.bucketAt ctrl 40 i).toNat = ctrl.toNat - 40 * (i + 1) := by
  obtain ⟨h1, h2, h3⟩ := blk_bounds h
  have hb : (HashTable.bucketAt ctrl 40 i).toNat = ctrl.toNat - 40 * (i + 1) := by
    unfold HashTable.bucketAt
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show 40 * (i + 1) < 2 ^ 64 by omega)]
    omega
  refine ⟨?_, hb⟩
  unfold Within
  rw [hb, h3]
  simp only [cellTableBlock]
  omega

/-- Byte `q` of a window lies in the block. -/
theorem within_inRange {b : BitVec 64} {n : Nat} {q : BitVec 64 × Nat} (hnw : NoWrap q.1 q.2)
    (hw : Within b n q) {i : Nat} (hi : i < n) : InRange q.1 q.2 (b + BitVec.ofNat 64 i) := by
  obtain ⟨h1, h2⟩ := hw
  unfold NoWrap at hnw
  rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]
  omega

/-! ## Entries -/

/-- An entry survives a change of memory that keeps its 40 bytes. -/
theorem seedEntryAt.of_agree {d d' : DataMem} {b : BitVec 64} {k : Nat} {v : Cell}
    (h : seedEntryAt d b k v) (he : ∀ i < 40, d'.get? (b + BitVec.ofNat 64 i) = d.get? (b + BitVec.ofNat 64 i)) :
    seedEntryAt d' b k v := by
  have hw : ∀ a o n w, a = b + BitVec.ofNat 64 o → o + n ≤ 40 → WordAt d a n w →
      WordAt d' a n w := fun a o n w ha hon hw ↦
    hw.of_agree fun i hi ↦ by rw [ha, addr_add]; exact he _ (by omega)
  obtain ⟨hk, hc⟩ := h
  exact ⟨hw _ 0 4 k (by rw [BitVec.add_zero]) (by omega) hk,
    hw _ 8 8 _ rfl (by omega) hc.c0,
    hw _ 16 8 _ (by rw [BitVec.add_assoc]; rfl) (by omega) hc.c1,
    hw _ 24 8 _ (by rw [BitVec.add_assoc]; rfl) (by omega) hc.c2,
    hw _ 32 4 _ (by rw [BitVec.add_assoc]; rfl) (by omega) hc.count,
    hw _ 36 1 _ (by rw [BitVec.add_assoc]; rfl) (by omega) hc.state⟩

/-! ## The table -/

/-- **Memory that agrees on the block holds the same table.** -/
theorem TblAt.keep {d d' : DataMem} {ctrl : BitVec 64} {t : RawTable Nat Cell}
    (h : TblAt d ctrl t)
    (hnw : NoWrap (cellTableBlock ctrl t.mask).1 (cellTableBlock ctrl t.mask).2)
    (he : ∀ a, InRange (cellTableBlock ctrl t.mask).1 (cellTableBlock ctrl t.mask).2 a →
      d'.get? a = d.get? a) : TblAt d' ctrl t where
  align := h.align
  ctrlBytes j hj := by
    have hw := blk_ctrl hnw (j := j) (n := 1) (by simp only [ctrlLen] at hj; omega) (by decide)
    rw [← h.ctrlBytes j hj]
    have := he _ (within_inRange hnw hw (i := 0) (by decide))
    rwa [BitVec.add_zero] at this
  elems i hi hf := (h.elems i hi hf).of_agree fun q hq ↦
    he _ (within_inRange hnw (blk_bucket hnw hi).1 hq)

/-- Two small offsets from one base differ where the offsets do. -/
theorem add_ofNat_ne {b : BitVec 64} {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : x ≠ y) :
    b + BitVec.ofNat 64 x ≠ b + BitVec.ofNat 64 y := by
  intro he
  have h' : BitVec.ofNat 64 x = BitVec.ofNat 64 y := by simpa using he
  have := congrArg BitVec.toNat h'
  simp only [BitVec.toNat_ofNat] at this
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
  exact h this

open HashTable.RawTable in
/-- **The table after an insert in memory**: the slot's control byte and its mirror `c`, the slot's
bucket the new entry, the rest of the block kept. -/
theorem TblAt.insert {d d' : DataMem} {ctrl : BitVec 64} {t : RawTable Nat Cell} {s key : Nat}
    {v : Cell} {c : UInt8} (h : TblAt d ctrl t)
    (hnw : NoWrap (cellTableBlock ctrl t.mask).1 (cellTableBlock ctrl t.mask).2) (hs : s ≤ t.mask)
    (hmp : mirrorPos t.mask s = s ∨ t.mask < mirrorPos t.mask s)
    (hc : d'.get? (ctrl + BitVec.ofNat 64 s) = some c)
    (hcm : d'.get? (ctrl + BitVec.ofNat 64 (mirrorPos t.mask s)) = some c)
    (hb : seedEntryAt d' (HashTable.bucketAt ctrl 40 s) key v)
    (he : ∀ a, InRange (cellTableBlock ctrl t.mask).1 (cellTableBlock ctrl t.mask).2 a →
      a ≠ ctrl + BitVec.ofNat 64 s → a ≠ ctrl + BitVec.ofNat 64 (mirrorPos t.mask s) →
      ¬ InRange (HashTable.bucketAt ctrl 40 s) 40 a → d'.get? a = d.get? a) :
    TblAt d' ctrl (t.setSlot s key v c) := by
  obtain ⟨h1, h2, h3⟩ := blk_bounds hnw
  have hmle : mirrorPos t.mask s ≤ t.mask + 16 := by
    unfold mirrorPos; have := Nat.mod_lt (s + 16 * t.mask) (show 0 < t.mask + 1 by omega); omega
  obtain ⟨hbW, hbN⟩ := blk_bucket hnw hs
  -- a byte at or above `ctrl` is not in the slot's bucket
  have nb : ∀ j < t.mask + 17, ¬ InRange (HashTable.bucketAt ctrl 40 s) 40 (ctrl + BitVec.ofNat 64 j) :=
    fun j hj hin ↦ by
      rw [inRange_iff (by omega), hbN, toNat_add_ofNat _ _ (by omega)] at hin
      omega
  refine ⟨h.align, fun j hj ↦ ?_, fun j hj hf ↦ ?_⟩
  · simp only [ctrlLen, setSlot_mask] at hj
    show d'.get? _ = some (if j = s ∨ j = mirrorPos t.mask s then c else t.ctrl j)
    by_cases h1' : j = s
    · subst h1'; simp only [true_or, ↓reduceIte]; exact hc
    by_cases h2' : j = mirrorPos t.mask s
    · subst h2'; simp only [or_true, ↓reduceIte]; exact hcm
    simp only [h1', h2', or_self, ↓reduceIte]
    have hin := within_inRange hnw (blk_ctrl hnw (j := j) (n := 1) (by omega) (by decide)) (i := 0)
      (by decide)
    rw [BitVec.add_zero] at hin
    rw [he _ hin (add_ofNat_ne (by omega) (by omega) h1') (add_ofNat_ne (by omega) (by omega) h2')
      (nb j (by omega))]
    exact h.ctrlBytes j (by simp only [ctrlLen]; omega)
  · simp only [setSlot_mask] at hj
    by_cases hjs : j = s
    · subst hjs
      show seedEntryAt d' _ (if j = j then key else t.key j) (if j = j then v else t.val j)
      simpa using hb
    have hjm : j ≠ mirrorPos t.mask s := by rcases hmp with h' | h' <;> omega
    have hft : t.Full j := by
      unfold Full at hf ⊢
      simpa [setSlot, hjs, hjm] using hf
    show seedEntryAt d' _ (if j = s then key else t.key j) (if j = s then v else t.val j)
    simp only [hjs, ↓reduceIte]
    obtain ⟨hjW, hjN⟩ := blk_bucket hnw hj
    refine (h.elems j hj hft).of_agree fun q hq ↦ he _ (within_inRange hnw hjW hq) ?_ ?_ ?_
    · intro hq'
      have := congrArg BitVec.toNat hq'
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega), hjN] at this
      omega
    · intro hq'
      have := congrArg BitVec.toNat hq'
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega), hjN] at this
      omega
    · rw [inRange_iff (by omega), hbN, toNat_add_ofNat _ _ (by omega), hjN]
      rcases Nat.lt_or_gt_of_ne hjs with hl | hl
      · have : 40 * (j + 1) + 40 ≤ 40 * (s + 1) := by omega
        omega
      · have : 40 * (s + 1) + 40 ≤ 40 * (j + 1) := by omega
        omega

end

end ProverX64V3Clmul.Execute.SegRun.Args
