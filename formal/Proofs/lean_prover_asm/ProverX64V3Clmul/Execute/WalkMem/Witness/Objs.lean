module

public import ProverX64V3Clmul.Execute.WalkMem.Witness.Layout

/-!
# The witness's objects

The state the witness's walk starts from, in `wmem`:

- the `Mem` at `memA` (`wMem`): no page, no link (the links' table hashbrown's empty one, its
  control bytes the static group at `emptyA`), nothing read unwritten, its g-power table `wGPow`
  (one stride, `first[i] = g^i`, both indices `Index.new`), in the blocks `wHm`;
- the `Run` at `runA` (`wRun`): no stream, one bytecode count (`0`), an empty `RowSet`, the
  profile `None`;
- the `Vec<Lanes>` at `lanesA`, empty.

`objsAt`: `ObjsAt` of these, owning the six heap blocks `wBl`, for any kit whose `Held` holds of
nothing pushed and whose `Entries` is not asked (no stream).
-/

@[expose] public section

namespace ProverX64V3Clmul.Execute.WalkMem.Witness

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints
open LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (Mem Run Cell)
open ProverAsm.Model.Hints (GPow Index)
open ProverX64V3Clmul.Execute.SegRun

/-- An address. -/
abbrev A (n : Nat) : BitVec 64 := BitVec.ofNat 64 n

/-! ## The model's objects -/

/-- The g-power table: one stride, the first powers, both indices empty. -/
def wGPow : GPow := ⟨#[1], Array.ofFn fun i : Fin 64 ↦ g ^ i.val, Index.new, Index.new⟩

def wMem : Mem GPow := ⟨fun _ ↦ Cell.unwritten, 0, 0, 0, fun _ ↦ [], #[], wGPow⟩

def wRun : Run := ⟨0, 0, 0, 0, #[], fun _ ↦ 0⟩

/-- hashbrown's empty table, as the segments' model has it. -/
def wLinks : ProverAsm.Model.Segments.RawTable (List Nat) := ⟨0, 0, fun _ ↦ 0xFF, fun _ ↦ 0, fun _ ↦ []⟩

/-- hashbrown's empty table, as the generic model has it. -/
def wLinksG : HashTable.RawTable UInt32 (Vector UInt8 28) :=
  ⟨0, 0, 0, fun _ ↦ 0xFF, fun _ ↦ 0, fun _ ↦ Vector.replicate 28 0⟩

/-- The g-power table's blocks: blocks `0` to `4`. -/
def wGh : GPowHdr := ⟨1, A (blkAddr 0), ⟨A (blkAddr 1), A (blkAddr 2)⟩, ⟨A (blkAddr 3), A (blkAddr 4)⟩⟩

/-- The `Mem`'s headers. -/
def wHm : MemHdrs := ⟨⟨0, 8⟩, fun _ ↦ 0, A emptyA, wLinks, [], ⟨0, 4⟩, wGh⟩

/-- The six live blocks. -/
def wBl : List Region :=
  [(A (blkAddr 0), 8), (A (blkAddr 1), 256), (A (blkAddr 2), 16), (A (blkAddr 3), 256),
    (A (blkAddr 4), 16), (A (blkAddr 5), 4)]

/-- The `RowSet`'s six empty `Rows<_>`. -/
def wRh : List RowsHdr := List.replicate 6 ⟨⟨0, 8⟩, []⟩

theorem wBl_eq : wBl = wHm.blocks wMem ++ VecHdr.block ⟨0, 8⟩ 40 ++ VecHdr.block ⟨1, A (blkAddr 5)⟩ 4 ++
    rowSetBlocks wRh ++ VecHdr.block ⟨0, 8⟩ lanesBytes := by
  rfl

theorem mem_wBl {b : Region} (hb : b ∈ wBl) :
    ∃ k < 6, b = (A (blkAddr k), blkSize k) := by
  simp only [wBl, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by decide, rfl⟩
  · exact ⟨1, by decide, rfl⟩
  · exact ⟨2, by decide, rfl⟩
  · exact ⟨3, by decide, rfl⟩
  · exact ⟨4, by decide, rfl⟩
  · exact ⟨5, by decide, rfl⟩

theorem blkSize_le {k : Nat} (hk : k < 6) : 0 < blkSize k ∧ blkSize k ≤ 256 := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => decide

/-- **The g-power table is sound.** -/
theorem wGPow_inv : wGPow.Inv := by
  refine ⟨by decide, by decide, fun j hj ↦ ?_, by simp [wGPow], fun i hi ↦ ?_, Index.WF.new.1,
    fun y k h ↦ absurd h (Index.WF.new.2 y k), Index.WF.new.1,
    fun y k h ↦ absurd h (Index.WF.new.2 y k)⟩
  · have : j = 0 := by simp [wGPow] at hj; omega
    subst this
    simp [wGPow, pow_zero]
  · simp [wGPow, hi]

/-! ## Bytes -/

/-- A zero word in a block past the strides'. -/
theorem heapZero {a : BitVec 64} {k r n : Nat} (ha : a.toNat = blkAddr k + r) (hk0 : k ≠ 0)
    (hk : k < 6) (hr : r + n ≤ 256) : WordAt wmem a n 0 :=
  heapWord (o := 0x20 + 0x200 * k + r) (by simp only [blkAddr] at ha; omega) (by omega)
    (Nat.pow_pos (by decide))
    fun i hi ↦ by
      unfold heapByte wb
      rw [Nat.zero_div]
      split_ifs <;> first | rfl | omega

theorem toNat_A {n : Nat} (h : n < 2 ^ 64) : (A n).toNat = n := Nat.mod_eq_of_lt h

/-- The tactic for an address's value. -/
macro "addr" : tactic => `(tactic| ((try simp only [A, blkAddr, dBase, resA, memA, runA, lanesA,
  stopA, emptyA, planA, progA, atA, opsA, roAddr, roBase, wGh, indexOff, coarseOff, firstOff,
  tableBytes, onceOff, giantOff,
  BitVec.toNat_add, BitVec.toNat_ofNat] at *) <;> omega))

/-- hashbrown's `EMPTY` is not a full control byte. -/
theorem ff_not_full : ¬ ((0xFF : UInt8).toNat < 0x80) := by decide

/-- A 64-bit value's word fits 8 bytes. -/
theorem lt256 (x : BitVec 64) : x.toNat < 256 ^ 8 := x.isLt

/-- An empty `Index` at `memA + 48 + 24 + 56 c`, its blocks `1 + 2 c` and `2 + 2 c`. -/
theorem indexAt {c : Nat} (hc : c < 2) :
    IndexAt wmem (A memA + 48#64 + BitVec.ofNat 64 (24 + 56 * c))
      ⟨A (blkAddr (1 + 2 * c)), A (blkAddr (2 + 2 * c))⟩ Index.new := by
  have hw : ∀ c < 2, ∀ i < 8, dataByte (0x148 + 0x38 * c + i) = wb 16 i ∧
      dataByte (0x148 + 0x38 * c + 8 + i) = wb (A (blkAddr (1 + 2 * c))).toNat i ∧
      dataByte (0x148 + 0x38 * c + 16 + i) = wb 16 i ∧
      dataByte (0x148 + 0x38 * c + 24 + i) = wb 16 i ∧
      dataByte (0x148 + 0x38 * c + 32 + i) = wb (A (blkAddr (2 + 2 * c))).toNat i ∧
      dataByte (0x148 + 0x38 * c + 40 + i) = wb 16 i ∧
      dataByte (0x148 + 0x38 * c + 48 + i) = wb 0 i := by decide
  refine ⟨⟨?_, ?_, ?_, Nat.le_refl _⟩, ⟨?_, ?_, ?_, Nat.le_refl _⟩, ?_, fun i hi ↦ ?_, rfl,
    fun i hi ↦ ?_⟩
  · exact dataWord (o := 0x148 + 0x38 * c) (by addr) (by omega) (lt256 _)
      fun i hi ↦ (hw c hc i hi).1
  · exact dataWord (o := 0x148 + 0x38 * c + 8) (by addr) (by omega) (lt256 _)
      fun i hi ↦ (hw c hc i hi).2.1
  · exact dataWord (o := 0x148 + 0x38 * c + 16) (by addr) (by omega) (by decide)
      fun i hi ↦ (hw c hc i hi).2.2.1
  · exact dataWord (o := 0x148 + 0x38 * c + 24) (by addr) (by omega) (lt256 _)
      fun i hi ↦ (hw c hc i hi).2.2.2.1
  · exact dataWord (o := 0x148 + 0x38 * c + 32) (by addr) (by omega) (lt256 _)
      fun i hi ↦ (hw c hc i hi).2.2.2.2.1
  · exact dataWord (o := 0x148 + 0x38 * c + 40) (by addr) (by omega) (by decide)
      fun i hi ↦ (hw c hc i hi).2.2.2.2.2.1
  · exact dataWord (o := 0x148 + 0x38 * c + 48) (by addr) (by omega) (by decide)
      fun i hi ↦ (hw c hc i hi).2.2.2.2.2.2
  · have hi' : i < 16 := hi
    have he : (Index.new.slots[i]'hi) = (0, 0) := by
      simp only [Index.new, Array.getElem_replicate]
    rw [he]
    exact ⟨heapZero (k := 1 + 2 * c) (r := 16 * i) (by addr) (by omega) (by omega) (by omega),
      heapZero (k := 1 + 2 * c) (r := 16 * i + 8) (by addr) (by omega) (by omega) (by omega)⟩
  · have hi' : i < 16 := by simpa [Index.new] using hi
    have he : Index.new.tags.toList[i]'hi = 0 := by
      simp only [Index.new, Array.toList_replicate, List.getElem_replicate]
    rw [he]
    show wmem.get? (A (blkAddr (2 + 2 * c)) + BitVec.ofNat 64 i) = some 0
    have e : (A (blkAddr (2 + 2 * c)) + BitVec.ofNat 64 i).toNat =
        0x10000000 + (0x20 + 0x200 * (2 + 2 * c) + i) := by addr
    rw [wmem_get, e, byteAt_heap (by omega)]
    congr 1
    unfold heapByte
    split_ifs <;> first | rfl | omega

/-- **The g-power table at `memA + 48`.** -/
theorem gpowAt : GPowAt wmem (A memA + 48#64) wGh wGPow := by
  refine ⟨⟨?_, ?_, ?_, Nat.le_refl _⟩, by decide, fun j hj ↦ ?_, indexAt (c := 0) (by decide),
    indexAt (c := 1) (by decide), by simp [wGPow], fun i hi ↦ ?_⟩
  · exact dataWord (o := 0x130) (by addr) (by omega) (by decide) (by decide)
  · exact dataWord (o := 0x138) (by addr) (by omega) (lt256 _) (by decide)
  · exact dataWord (o := 0x140) (by addr) (by omega) (by decide) (by decide)
  · have : j = 0 := by simp [wGPow] at hj; omega
    subst this
    rw [show (wGPow.strides[0]'hj).lane.toNat = 1 from rfl]
    exact heapWord (o := 0x20) (by addr) (by omega) (by decide) (by decide)
  · have hi' : i < 64 := by simpa [wGPow] using hi
    have he : (wGPow.first[i]'hi).lane.toNat = firstLane i := by simp [wGPow, firstLane]
    rw [he]
    refine dataWord (o := 0x1B8 + 8 * i) (by addr) (by omega) (lt256 (g ^ i).lane.toBitVec)
      fun k hk ↦ ?_
    unfold dataByte
    rw [ite_eq_left (by omega), show (0x1B8 + 8 * i + k - 0x1B8) / 8 = i by omega,
      show (0x1B8 + 8 * i + k - 0x1B8) % 8 = k by omega]

/-! ## The `Mem` -/

theorem genTable : SegWalk.GenTableAt 32 HashTable.enc32 HashTable.foldHash32 UInt32.toNat wmem
    (A memA + 696#64) (A emptyA) wLinks := by
  refine ⟨wLinksG, ⟨?_, ?_, ?_, ?_, by decide, fun j hj ↦ ?_, fun _ _ hf ↦ absurd hf ff_not_full⟩,
    rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ hf ↦ absurd hf ff_not_full, fun _ ↦ none,
    ⟨⟨0, rfl⟩, .inl rfl, fun _ ↦ ⟨rfl, rfl, fun _ _ ↦ rfl⟩, fun _ _ ↦ .inl rfl, fun j _ ↦ ?_,
      fun _ _ hf ↦ absurd hf ff_not_full, fun _ _ hf ↦ absurd hf ff_not_full,
      fun _ _ _ _ hf ↦ absurd hf ff_not_full, fun _ _ h ↦ by simp at h, by decide, by decide⟩,
    fun _ ↦ ⟨fun h ↦ by simp at h, fun ⟨_, _, hf, _⟩ ↦ absurd hf ff_not_full⟩⟩
  · exact dataWord (o := 0x3B8) (by addr) (by omega) (by decide) (by decide)
  · exact dataWord (o := 0x3C0) (by addr) (by omega) (by decide) (by decide)
  · exact dataWord (o := 0x3C8) (by addr) (by omega) (by decide) (by decide)
  · exact dataWord (o := 0x3D0) (by addr) (by omega) (by decide) (by decide)
  · have hj' : j < 16 := hj
    rw [wmem_get, toNat_add_ofNat _ _ (by addr),
      show (A emptyA).toNat + j = dBase + (0x580 + j) by addr, byteAt_data (by omega)]
    unfold dataByte
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    rfl
  · unfold HashTable.RawTable.trail
    split_ifs <;> rfl

/-- **The `Mem` at `memA`.** -/
theorem memFullAt : MemFullAt wmem (A memA) wHm wMem := by
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_, Nat.le_refl _, fun _ hi ↦ absurd hi (Nat.not_lt_zero _),
      fun _ hc ↦ absurd hc (by simp [wMem])⟩,
    ⟨⟨?_, ?_, ?_, fun j hj ↦ ?_⟩, fun _ _ hf ↦ absurd hf ff_not_full,
      ⟨fun _ ↦ none, ⟨fun _ _ hf ↦ absurd hf ff_not_full, fun _ _ h ↦ by simp at h,
        fun _ _ ↦ rfl⟩, fun _ ↦ rfl⟩⟩, ?_, Nat.le_refl _, ?_⟩,
    gpowAt, wGPow_inv, ⟨⟨?_, ?_, ?_, Nat.le_refl _⟩, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩,
    fun _ _ ↦ rfl, fun _ h ↦ by simp [wMem, Cell.unwritten] at h, genTable, by decide,
    ⟨fun _ ↦ ⟨0, 4⟩, rfl, fun _ _ hf ↦ absurd hf ff_not_full⟩⟩
  · exact dataWord (o := 0x100) (by addr) (by omega) (by decide) (by decide)
  · exact dataWord (o := 0x108) (by addr) (by omega) (by decide) (by decide)
  · exact dataWord (o := 0x110) (by addr) (by omega) (by decide) (by decide)
  · exact dataWord (o := 0x3B8) (by addr) (by omega) (by decide) (by decide)
  · exact dataWord (o := 0x3C0) (by addr) (by omega) (by decide) (by decide)
  · exact dataWord (o := 0x3D0) (by addr) (by omega) (by decide) (by decide)
  · have hj' : j < 16 := hj
    show wmem.get? (A emptyA + BitVec.ofNat 64 j) = some 0xFF
    rw [wmem_get, toNat_add_ofNat _ _ (by addr),
      show (A emptyA).toNat + j = dBase + (0x580 + j) by addr, byteAt_data (by omega)]
    unfold dataByte
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  · exact dataWord (o := 0x3E0) (by addr) (by omega) (by decide) (by decide)
  · exact dataWord (o := 0x3F8) (by addr) (by omega) (by decide) (by decide)
  · exact dataWord (o := 0x118) (by addr) (by omega) (by decide) (by decide)
  · exact dataWord (o := 0x120) (by addr) (by omega) (by decide) (by decide)
  · exact dataWord (o := 0x128) (by addr) (by omega) (by decide) (by decide)

/-! ## The `Run` and the `Vec<Lanes>` -/

/-- **The `Run` at `runA`.** -/
theorem runAt : RunAt wmem (A runA) ⟨0, 8⟩ (fun _ ↦ (0, 0)) ⟨1, A (blkAddr 5)⟩ 1 wRun := by
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, (by decide)⟩, fun _ hi ↦ absurd hi (Nat.not_lt_zero _),
    ⟨?_, ?_, ?_, (by decide)⟩, fun i hi ↦ ?_⟩
  · exact dataWord (o := 0x510) (by addr) (by omega) (by decide) (by decide)
  · exact dataWord (o := 0x514) (by addr) (by omega) (by decide) (by decide)
  · exact dataWord (o := 0x518) (by addr) (by omega) (by decide) (by decide)
  · exact dataWord (o := 0x508) (by addr) (by omega) (by decide) (by decide)
  · exact dataWord (o := 0x400) (by addr) (by omega) (by decide) (by decide)
  · exact dataWord (o := 0x408) (by addr) (by omega) (by decide) (by decide)
  · exact dataWord (o := 0x410) (by addr) (by omega) (by decide) (by decide)
  · exact dataWord (o := 0x418) (by addr) (by omega) (by decide) (by decide)
  · exact dataWord (o := 0x420) (by addr) (by omega) (lt256 _) (by decide)
  · exact dataWord (o := 0x428) (by addr) (by omega) (by decide) (by decide)
  · obtain rfl : i = 0 := by omega
    exact heapZero (k := 5) (r := 0) (by addr) (by decide) (by decide) (by decide)

/-- **The `RowSet` at `runA + 48`**: six empty `Rows<_>`. -/
theorem rowSetAt : RowSetAt wmem (A runA + 48#64) wRh := by
  have hw : ∀ j < 6, ∀ i < 8, dataByte (0x430 + 32 * j + i) = wb 0 i ∧
      dataByte (0x438 + 32 * j + i) = wb 8 i ∧ dataByte (0x440 + 32 * j + i) = wb 0 i ∧
      dataByte (0x448 + 32 * j + i) = wb 0 i := by decide
  refine ⟨rfl, fun j hj ↦ ⟨0, ?_⟩⟩
  have hj' : j < 6 := hj
  have he : wRh[j]'hj = ⟨⟨0, 8⟩, []⟩ := by simp only [wRh, List.getElem_replicate]
  rw [he]
  refine ⟨⟨?_, ?_, ?_, Nat.le_refl _⟩, ?_, by decide, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  · exact dataWord (o := 0x430 + 32 * j) (by addr) (by omega) (by decide)
      fun i hi ↦ (hw j hj' i hi).1
  · exact dataWord (o := 0x438 + 32 * j) (by addr) (by omega) (by decide)
      fun i hi ↦ (hw j hj' i hi).2.1
  · exact dataWord (o := 0x440 + 32 * j) (by addr) (by omega) (by decide)
      fun i hi ↦ (hw j hj' i hi).2.2.1
  · exact dataWord (o := 0x448 + 32 * j) (by addr) (by omega) (by decide)
      fun i hi ↦ (hw j hj' i hi).2.2.2

theorem profileNone : WordAt wmem (A runA + 240#64) 8 (2 ^ 64 - 1) :=
  dataWord (o := 0x4F0) (by addr) (by omega) (by decide) (by decide)

theorem lanesAt : VecHdrAt wmem (A lanesA) ⟨0, 8⟩ 0 :=
  ⟨dataWord (o := 0x540) (by addr) (by omega) (by decide) (by decide),
    dataWord (o := 0x548) (by addr) (by omega) (by decide) (by decide),
    dataWord (o := 0x550) (by addr) (by omega) (by decide) (by decide), Nat.le_refl _⟩

/-- **The objects**, for a kit whose `Held` holds of nothing pushed. -/
theorem objsAt (K : MemWalkKit)
    (hK : K.Held wmem (A runA + 48#64) (A lanesA) [] #[] (rowSetBlocks wRh ++ VecHdr.block ⟨0, 8⟩ lanesBytes)) :
    ObjsAt K wmem (A memA) (A runA) (A lanesA) (wMem, wRun, #[]) [] wBl :=
  ⟨⟨wHm, ⟨0, 8⟩, fun _ ↦ (0, 0), ⟨1, A (blkAddr 5)⟩, 1, wRh, ⟨0, 8⟩, memFullAt, runAt,
    fun _ hi ↦ absurd hi (Nat.not_lt_zero _), profileNone, rowSetAt, lanesAt, hK, wBl_eq⟩⟩

end ProverX64V3Clmul.Execute.WalkMem.Witness

end
