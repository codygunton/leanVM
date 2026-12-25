module

public import ProverX64V3Clmul.Execute.WalkMem.Witness.Layout

/-!
# The witness's objects

The state the witness's walk starts from, in `wmem`:

- the `Mem` at `memA` (`wMem`): one page (`pageA`), its cell `0` written (`wCell0`), cell `1`
  linked, the rest unwritten, `used` `2`, `counts` `1`; one link, cell `1` to itself, in a
  four-bucket links' table (`wLinks`, bucket `1`, control bytes at `ctrlA`); cell `1` read
  unwritten; its g-power table `wGPow` (one stride, `first[i] = g^i`, both indices `Index.new`);
  its blocks `wHm`;
- the `Run` at `runA` (`wRun`): one step, one stream (`wStream`, one entry of one value, its
  `Vec<F192>` at `entA` among the plan's bytes), one bytecode count (`0`), an empty `RowSet`, the
  profile `None`;
- the `Vec<Lanes>` at `lanesA`, empty.

`objsAt`: `ObjsAt` of these, owning the twelve heap blocks `wBl`, for any kit whose `Held` holds of
nothing pushed and whose `Entries` holds of the stream.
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

/-- The written cell: the limbs `5`, `7`, `11`, its access count `0` (no step handed yet,
`WalkMemPre.cnts`). -/
def wCell0 : Cell := ⟨.ofLimbs (K.ofBits 5) (K.ofBits 7) (K.ofBits 11), 0, .written⟩

/-- The cells: `0` written, `1` linked, the rest unwritten. -/
def wCells (c : Nat) : Cell :=
  if c = 0 then wCell0 else if c = 1 then { Cell.unwritten with state := .linked } else Cell.unwritten

/-- The links: cell `1`'s, to itself. -/
def wLinksF (k : Nat) : List Nat := if k = 1 then [1] else []

def wMem : Mem GPow := ⟨wCells, 1, 2, 1, wLinksF, #[1], wGPow⟩

/-- The stream's one entry's value. -/
def wE : E := .ofLimbs (K.ofBits 3) (K.ofBits 0) (K.ofBits 0)

/-- The one stream: one entry, of one value; nothing popped. -/
def wStream : ProverAsm.Model.Execute.Stream := ⟨some #[[wE]], 0⟩

def wRun : Run := ⟨0, 0, 0, 1, #[wStream], fun _ ↦ 0⟩

/-- The links' four-bucket table, as the segments' model has it: bucket `1` holds key `1`. -/
def wLinks : ProverAsm.Model.Segments.RawTable (List Nat) := ⟨3, 1, ctrlByte, fun _ ↦ 1, fun _ ↦ [1]⟩

/-- Bucket `1`'s 28 bytes after its key: padding, then the link's `Vec<u32>` (capacity `1`, pointer
`blkAddr 8`, length `1`). -/
def wLinkVal : Vector UInt8 28 :=
  ⟨#[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0x20, 0x10, 0, 0x10, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    rfl⟩

/-- The links' table, as the generic model has it. -/
def wLinksG : HashTable.RawTable UInt32 (Vector UInt8 28) :=
  ⟨3, 1, 2, ctrlByte, fun _ ↦ 1, fun _ ↦ wLinkVal⟩

/-- The g-power table's blocks: blocks `0` to `4`. -/
def wGh : GPowHdr := ⟨1, A (blkAddr 0), ⟨A (blkAddr 1), A (blkAddr 2)⟩, ⟨A (blkAddr 3), A (blkAddr 4)⟩⟩

/-- The page. -/
abbrev pageA : Nat := blkAddr 11

/-- The `Mem`'s headers. -/
def wHm : MemHdrs :=
  ⟨⟨1, A (blkAddr 6)⟩, fun _ ↦ A pageA, A ctrlA, wLinks, [(A (blkAddr 8), 4)], ⟨1, A (blkAddr 9)⟩,
    wGh⟩

/-- The live blocks' numbers, in the order `ObjsAt` lists them. -/
def wBlN : List Nat := [6, 11, 7, 8, 9, 0, 1, 2, 3, 4, 10, 5]

/-- The twelve live blocks. -/
def wBl : List Region := wBlN.map fun k ↦ (A (blkAddr k), blkSize k)

/-- The `RowSet`'s six empty `Rows<_>`. -/
def wRh : List RowsHdr := List.replicate 6 ⟨⟨0, 8⟩, []⟩

theorem wBl_eq : wBl = wHm.blocks wMem ++ VecHdr.block ⟨1, A (blkAddr 10)⟩ 40 ++ VecHdr.block ⟨1, A (blkAddr 5)⟩ 4 ++
    rowSetBlocks wRh ++ VecHdr.block ⟨0, 8⟩ lanesBytes := by
  decide +kernel

theorem mem_wBl {b : Region} (hb : b ∈ wBl) :
    ∃ k < 12, b = (A (blkAddr k), blkSize k) := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hb
  exact ⟨k, by simp only [wBlN, List.mem_cons, List.not_mem_nil, or_false] at hk; omega, rfl⟩

theorem blkSize_le {k : Nat} (hk : k < 12) : 0 < blkSize k ∧ blkSize k ≤ 0x200000 := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ => decide

/-- The blocks but the page are at most `256` bytes. -/
theorem blkSize_small {k : Nat} (hk : k < 11) : blkSize k ≤ 256 := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ => decide

/-- Every block ends by `heapTop`. -/
theorem blk_end {k : Nat} (hk : k < 12) : blkAddr k + blkSize k ≤ heapTop := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ => decide

/-- **The g-power table is sound.** -/
theorem wGPow_inv : wGPow.Inv := by
  refine ⟨by decide, by decide, fun j hj ↦ ?_, by simp [wGPow], fun i hi ↦ ?_, Index.WF.new.1,
    fun y k h ↦ absurd h (Index.WF.new.2 y k), Index.Tight.new, Index.WF.new.1,
    fun y k h ↦ absurd h (Index.WF.new.2 y k), Index.Tight.new⟩
  · have : j = 0 := by simp [wGPow] at hj; omega
    subst this
    simp [wGPow, pow_zero]
  · simp [wGPow, hi]

/-! ## Bytes -/

theorem wb_zero (i : Nat) : wb 0 i = 0 := by
  unfold wb; rw [Nat.zero_div]; rfl

/-- A zero word in a block past the strides'. -/
theorem heapZero {a : BitVec 64} {k r n : Nat} (ha : a.toNat = blkAddr k + r) (hk0 : k ≠ 0)
    (hk : k < 6) (hr : r + n ≤ 256) : WordAt wmem a n 0 :=
  heapWord (o := 0x20 + 0x200 * k + r) (by simp only [blkAddr] at ha; omega) (by omega)
    (Nat.pow_pos (by decide))
    fun i hi ↦ by
      rw [wb_zero]
      unfold heapByte
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem toNat_A {n : Nat} (h : n < 2 ^ 64) : (A n).toNat = n := Nat.mod_eq_of_lt h

/-- `a - n` below an address `a`, by `toNat_sub_of_le`: no `% 2^64` of `n` left for `omega`, which
the kernel's check of the proof cannot afford. -/
theorem toNat_A_sub {a n : Nat} (ha : a < 2 ^ 64) (hn : n ≤ a) :
    (A a - BitVec.ofNat 64 n).toNat = a - n := by
  have hn' : n < 2 ^ 64 := Nat.lt_of_le_of_lt hn ha
  have e : (BitVec.ofNat 64 n).toNat = n := Nat.mod_eq_of_lt hn'
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, e, toNat_A ha]; exact hn), toNat_A ha, e]

/-- The tactic for an address's value. -/
macro "addr" : tactic => `(tactic| ((try simp only [A, blkAddr, dBase, resA, memA, runA, lanesA,
  stopA, emptyA, planA, progA, atA, opsA, entA, valA, roAddr, roBase, wGh, indexOff, coarseOff, firstOff, pageA,
  tableBytes, onceOff, giantOff,
  BitVec.toNat_add, BitVec.toNat_ofNat] at *) <;> omega))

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
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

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

/-! ## The page -/

theorem heapByte_page {q : Nat} (hq : q < 0x200000) : heapByte (0x1620 + q) = pageByte q := by
  unfold heapByte
  rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
    Nat.add_sub_cancel_left]

theorem pageByte_hi {q : Nat} (hq : 64 ≤ q) : pageByte q = 0 := by
  unfold pageByte; rw [ite_eq_right (by omega)]

/-- A word of the page at offset `q`, from `pageByte`. -/
theorem pageWord {a : BitVec 64} {q n v : Nat} (ha : a.toNat = 0x10000000 + (0x1620 + q))
    (hq : q + n ≤ 0x200000) (hv : v < 256 ^ n) (h : ∀ i < n, pageByte (q + i) = wb v i) :
    WordAt wmem a n v :=
  heapWord ha (by omega) hv fun i hi ↦ by
    rw [Nat.add_assoc, heapByte_page (by omega), h i hi]

theorem stateCode_lt (s : ProverAsm.Model.Execute.CellState) : stateCode s < 256 ^ 1 := by
  cases s <;> decide

/-- A cell of the page at offset `q`, from its bytes. -/
theorem cellAt_of {a : BitVec 64} {q : Nat} (ha : a.toNat = 0x10000000 + (0x1620 + q))
    (hq : q + 32 ≤ 0x200000) {x : Cell} (hc : x.count < 256 ^ 4)
    (h0 : ∀ i < 8, pageByte (q + i) = wb x.word.c0.lane.toNat i)
    (h1 : ∀ i < 8, pageByte (q + 8 + i) = wb x.word.c1.lane.toNat i)
    (h2 : ∀ i < 8, pageByte (q + 16 + i) = wb x.word.c2.lane.toNat i)
    (h3 : ∀ i < 4, pageByte (q + 24 + i) = wb x.count i)
    (h4 : ∀ i < 1, pageByte (q + 28 + i) = wb (stateCode x.state) i) : CellAt wmem a x :=
  ⟨pageWord ha (by omega) (UInt64.toNat_lt _) h0,
    pageWord (by rw [toNat_add_ofNat _ _ (by omega), ha]; omega) (by omega) (UInt64.toNat_lt _) h1,
    pageWord (by rw [toNat_add_ofNat _ _ (by omega), ha]; omega) (by omega) (UInt64.toNat_lt _) h2,
    pageWord (by rw [toNat_add_ofNat _ _ (by omega), ha]; omega) (by omega) hc h3,
    pageWord (by rw [toNat_add_ofNat _ _ (by omega), ha]; omega) (by omega) (stateCode_lt _) h4⟩

/-- **Cell `c` of the page.** -/
theorem cellAt {c : Nat} (hc : c < pageCells) :
    CellAt wmem (cellAddr (fun _ ↦ A pageA) c) (wCells c) := by
  have hc' : c < 65536 := hc
  have ha : (cellAddr (fun _ ↦ A pageA) c).toNat = 0x10000000 + (0x1620 + 32 * c) := by
    unfold cellAddr
    rw [show c % pageCells = c from Nat.mod_eq_of_lt hc, show cellBytes = 32 from rfl,
      toNat_add_ofNat _ _ (by addr)]
    addr
  rcases Nat.lt_or_ge c 2 with h | h
  · obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
    · exact cellAt_of ha (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)
    · exact cellAt_of ha (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)
  · have e : wCells c = Cell.unwritten := by
      have h0 : c ≠ 0 := by omega
      have h1 : c ≠ 1 := by omega
      simp only [wCells, h0, h1, ↓reduceIte]
    rw [e]
    refine cellAt_of ha (by omega) (by decide) (fun i _ ↦ ?_) (fun i _ ↦ ?_) (fun i _ ↦ ?_)
      (fun i _ ↦ ?_) (fun i _ ↦ ?_) <;>
    · rw [pageByte_hi (by omega)]
      exact (wb_zero i).symm

theorem pagePtr : WordAt wmem (A (blkAddr 6)) 8 (A pageA).toNat :=
  heapWord (o := 0xC20) (by addr) (by omega) (lt256 _) (by decide)

/-- **The page table: one page.** -/
theorem pagesAt : PagesAt wmem (A memA) ⟨1, A (blkAddr 6)⟩ (fun _ ↦ A pageA) 1 wCells where
  hdr := ⟨dataWord (o := 0x100) (by addr) (by omega) (by decide) (by decide),
    dataWord (o := 0x108) (by addr) (by omega) (lt256 _) (by decide)⟩
  len := dataWord (o := 0x110) (by addr) (by omega) (by decide) (by decide)
  le := by decide
  ptr i hi := by
    obtain rfl : i = 0 := by omega
    exact pagePtr
  cell c hc := cellAt (by simpa using hc)

/-! ## The links -/

/-- Only bucket `1` is full. -/
theorem ctrl_full : ∀ i ≤ 3, (ctrlByte i).toNat < 0x80 → i = 1 := by decide

theorem ctrlA_toNat : (A ctrlA).toNat = 0x10000000 + 0xEA0 := by decide

theorem ctrlBytes : ∀ j < 19, wmem.get? (A ctrlA + BitVec.ofNat 64 j) = some (ctrlByte j) := by
  have h : ∀ j < 19, heapByte (0xEA0 + j) = ctrlByte j := by decide
  intro j hj
  rw [wmem_get, toNat_add_ofNat _ _ (by rw [ctrlA_toNat]; omega), ctrlA_toNat, Nat.add_assoc,
    byteAt_heap (by omega), h j hj]

/-- The link's `Vec<u32>`, in bucket `1`. -/
theorem linkVec : VecHdrAt wmem (linkBucket (A ctrlA) 1 + 8#64) ⟨1, A (blkAddr 8)⟩ 1 :=
  ⟨heapWord (o := 0xE68) (by decide) (by omega) (by decide) (by decide),
    heapWord (o := 0xE70) (by decide) (by omega) (lt256 _) (by decide),
    heapWord (o := 0xE78) (by decide) (by omega) (by decide) (by decide), by decide⟩

/-- The table's header, as the segments' model has it. -/
theorem tableHdr : TableHdrAt wmem (A memA + 696#64) (A ctrlA) wLinks :=
  ⟨dataWord (o := 0x3B8) (by addr) (by omega) (lt256 _) (by decide),
    dataWord (o := 0x3C0) (by addr) (by omega) (by decide) (by decide),
    dataWord (o := 0x3D0) (by addr) (by omega) (by decide) (by decide), ctrlBytes⟩

/-- **The links**: cell `1`'s, `[1]`. -/
theorem linksAt : LinksAt wmem (A memA + 696#64) (A ctrlA) wLinks wLinksF where
  hdr := tableHdr
  full i hi hf := by
    obtain rfl := ctrl_full i hi hf
    refine ⟨heapWord (o := 0xE60) (by decide) (by omega) (by decide) (by decide),
      ⟨1, A (blkAddr 8)⟩, linkVec, fun j hj ↦ ?_⟩
    obtain rfl : j = 0 := by simp [wLinks] at hj; omega
    show WordAt wmem (A (blkAddr 8) + BitVec.ofNat 64 (4 * 0)) 4 1
    exact heapWord (o := 0x1020) (by decide) (by omega) (by decide) (by decide)
  rep := by
    refine ⟨fun k ↦ if k = 1 then some [1] else none, ⟨by decide, fun k v h ↦ ?_,
      fun h ↦ absurd h (by decide)⟩, fun k ↦ by by_cases h : k = 1 <;> simp [wLinksF, h]⟩
    obtain rfl : k = 1 := by by_contra hk; simp [hk] at h
    exact ⟨0, by decide, 0, by decide, by decide, by decide,
      fun _ hn ↦ absurd hn (Nat.not_lt_zero _)⟩
  nonempty _ _ _ := List.cons_ne_nil _ _

/-- The links' map, as the generic model has it. -/
def wLinksM (k : UInt32) : Option (Vector UInt8 28) := if k = 1 then some wLinkVal else none

theorem genTable : SegWalk.GenTableAt 32 HashTable.enc32 HashTable.foldHash32 UInt32.toNat wmem
    (A memA + 696#64) (A ctrlA) wLinks := by
  refine ⟨wLinksG, ⟨tableHdr.ptr, tableHdr.mask, ?_, tableHdr.items, by decide, ctrlBytes,
      fun i hi hf ↦ ?_⟩, rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ _ ↦ trivial, wLinksM,
    ⟨⟨2, rfl⟩, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      fun k v h ↦ ?_, by decide, by decide⟩, fun k ↦ ⟨fun h ↦ ?_, ?_⟩⟩
  · exact dataWord (o := 0x3C8) (by addr) (by omega) (by decide) (by decide)
  · obtain rfl := ctrl_full i hi hf
    show BytesAt wmem (HashTable.bucketAt (A ctrlA) 32 1) (HashTable.enc32 1 wLinkVal)
    have h : ∀ j < 32, byteAt (0x10000E60 + j) = (HashTable.enc32 1 wLinkVal).getD j 0 := by
      decide
    refine bytesAt_wmem (by decide) fun j hj ↦ ?_
    rw [show (HashTable.bucketAt (A ctrlA) 32 1).toNat = 0x10000E60 by decide,
      h j (by simpa [HashTable.enc32, HashTable.u32Bytes] using hj),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  · obtain rfl : k = 1 := by by_contra hk; simp [wLinksM, hk] at h
    exact ⟨0, by decide, 0, by decide, by decide, by decide,
      fun _ hn ↦ absurd hn (Nat.not_lt_zero _)⟩
  · obtain rfl : k = 1 := by by_contra hk; simp [wLinksM, hk] at h
    exact ⟨1, by decide, by decide, rfl⟩
  · rintro ⟨i, -, -, rfl⟩
    rfl

/-! ## The `Mem` -/

theorem fresh : ∀ c, pageCells * 1 ≤ c → wCells c = Cell.unwritten := fun c hc ↦ by
  have : pageCells = 65536 := rfl
  have h0 : c ≠ 0 := by omega
  have h1 : c ≠ 1 := by omega
  simp only [wCells, h0, h1, ↓reduceIte]

theorem linksLt : ∀ c, ∀ p ∈ wLinksF c, p < 2 := fun c p hp ↦ by
  unfold wLinksF at hp
  split at hp
  · rw [List.mem_singleton] at hp; omega
  · exact absurd hp List.not_mem_nil

/-- **The `Mem` at `memA`.** -/
theorem memFullAt : MemFullAt wmem (A memA) wHm wMem where
  mem := ⟨pagesAt, linksAt, dataWord (o := 0x3E0) (by addr) (by omega) (by decide) (by decide),
    by decide, dataWord (o := 0x3F8) (by addr) (by omega) (by decide) (by decide)⟩
  gpow := gpowAt
  inv := wGPow_inv
  reads := ⟨⟨dataWord (o := 0x118) (by addr) (by omega) (by decide) (by decide),
      dataWord (o := 0x120) (by addr) (by omega) (lt256 _) (by decide),
      dataWord (o := 0x128) (by addr) (by omega) (by decide) (by decide), by decide⟩,
    fun i hi ↦ by
      obtain rfl : i = 0 := by simp [wMem] at hi; omega
      show WordAt wmem (A (blkAddr 9) + BitVec.ofNat 64 (4 * 0)) 4 1
      exact heapWord (o := 0x1220) (by addr) (by omega) (by decide) (by decide)⟩
  fresh := fresh
  linksLt := linksLt
  linksGen := genTable
  ptCap := by decide
  linkVecs := ⟨fun _ ↦ ⟨1, A (blkAddr 8)⟩, by decide, fun i hi hf ↦ by
    obtain rfl := ctrl_full i hi hf
    exact ⟨linkVec, by decide⟩⟩

/-! ## The `Run` and the `Vec<Lanes>` -/

/-- **The stream at block `10`**: its entries' slice at `entA`, one entry; its cursor `0`. -/
theorem streamAt : StreamAt wmem (A (blkAddr 10)) (A entA, 1) wStream :=
  ⟨heapWord (o := 0x1430) (by addr) (by omega) (lt256 _) (by decide),
    heapWord (o := 0x1438) (by addr) (by omega) (by decide) (by decide), rfl,
    fun es h ↦ by cases h; rfl,
    heapWord (o := 0x1440) (by addr) (by omega) (by decide) (by decide)⟩

/-- **The stream's name**, on any reads: the empty `&str` (its pointer and length `0`). -/
theorem streamNameIn (R : BitVec 64 → Prop) :
    SegWalk.StreamNameIn R wmem (A (blkAddr 10) + BitVec.ofNat 64 (40 * 0)) :=
  ⟨0, 0, heapWord (o := 0x1420) (by addr) (by omega) (by decide) (by decide),
    heapWord (o := 0x1428) (by addr) (by omega) (by decide) (by decide), by decide,
    by unfold NoWrap; decide, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩

/-- **The `Run` at `runA`.** -/
theorem runAt : RunAt wmem (A runA) ⟨1, A (blkAddr 10)⟩ (fun _ ↦ (A entA, 1)) ⟨1, A (blkAddr 5)⟩ 1
    wRun := by
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, (by decide)⟩, fun i hi ↦ ?_,
    ⟨?_, ?_, ?_, (by decide)⟩, fun i hi ↦ ?_⟩
  · exact dataWord (o := 0x510) (by addr) (by omega) (by decide) (by decide)
  · exact dataWord (o := 0x514) (by addr) (by omega) (by decide) (by decide)
  · exact dataWord (o := 0x518) (by addr) (by omega) (by decide) (by decide)
  · exact dataWord (o := 0x508) (by addr) (by omega) (by decide) (by decide)
  · exact dataWord (o := 0x400) (by addr) (by omega) (by decide) (by decide)
  · exact dataWord (o := 0x408) (by addr) (by omega) (lt256 _) (by decide)
  · exact dataWord (o := 0x410) (by addr) (by omega) (by decide) (by decide)
  · obtain rfl : i = 0 := by simp [wRun] at hi; omega
    show StreamAt wmem (A (blkAddr 10) + BitVec.ofNat 64 (40 * 0)) (A entA, 1) wStream
    exact streamAt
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

/-- **The objects**, for a kit whose `Held` holds of nothing pushed and whose `Entries` holds of
the stream. -/
theorem objsAt (K : MemWalkKit)
    (hK : K.Held wmem (A runA + 48#64) (A lanesA) [] #[] (rowSetBlocks wRh ++ VecHdr.block ⟨0, 8⟩ lanesBytes))
    (hE : K.Entries wmem (A entA, 1) wStream) :
    ObjsAt K wmem (A memA) (A runA) (A lanesA) (wMem, wRun, #[]) [] wBl :=
  ⟨⟨wHm, ⟨1, A (blkAddr 10)⟩, fun _ ↦ (A entA, 1), ⟨1, A (blkAddr 5)⟩, 1, wRh, ⟨0, 8⟩, memFullAt,
    runAt, fun i hi ↦ by
      obtain rfl : i = 0 := by simp [wRun] at hi; omega
      exact ⟨hE, streamNameIn _⟩, profileNone, rowSetAt, lanesAt, hK, wBl_eq⟩⟩

end ProverX64V3Clmul.Execute.WalkMem.Witness

end
