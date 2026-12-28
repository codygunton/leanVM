module

public import ProverX64V3Clmul.Execute.SegWalk.Kit.Heap
public import ProverX64V3Clmul.DropGlue.OutLay
public import ProverAsm.Model.Shim.Stack
import ProverAsm.Heavy

/-!
# A segment's output as its drop reads it (x86-64)

A segment worker's output, `(Run, Segment, Vec<Lanes>)`, owns the blocks `heapBlocks` (`HeapAt`, the worker's kit's `Heap`). Its drop frees them in
another order, `dropBlocks`:

- `dropBlocks_perm`: they are the same blocks;
- `drop_free`: `dropBlocks` starts at the addresses that the drop frees, `runVec2Free`;
- `drop_ok`: the drop's layout holds (`RunVec2Ok`), if each block is below `2 ^ 63` bytes;
- `drop_reads`: what the drop reads is in a block of `headBlocks`: a table's chunks' `Vec`, or the links' table. These are blocks of the output apart
  from its rows, counts and Keccak steps (`dropBlocks_split`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Model.End
open ProverX64V3Clmul.Execute.SegRun (RunAt SegAt SegTables seedBlock linkBucket)
open ProverX64V3Clmul.Execute.SegWalk (SegHdrs RowTable RowTableAt rowBlocks)
open ProverX64V3Clmul.Execute (linkBlocks)
open ProverX64V3Clmul.DropGlue.Obj (flatMap_congr)
open ProverX64V3Clmul.Execute.SegWalk.Loop (HeapParts heapBlocks)
open ProverX64V3Clmul.Execute.SegWalk.Kit (HeapAt loopKit)
open ProverX64V3Clmul.DropGlue.RunVec2 (runVec2Free runVec2Reads RunVec2Ok)
open ProverX64V3Clmul.Shim.Drop (Within)

@[expose] public section

/-- A table's chunks of rows. -/
def chunkBlocks (rs : Nat → RowTable) (t : Nat) : List Region := (rs t).chunks.flatMap (·.1.block (SegWalk.rowBytes t))

/-- A segment's blocks, in the order its drop frees them. -/
def segDrop (h : SegHdrs) : List Region :=
  seedBlock h.x ++ HashTable.block 48 h.x.overCtrl h.x.over.mask ++ (h.lv ++ HashTable.block 32 h.x.linkCtrl h.x.links.mask) ++
    h.x.events.block 32 ++ h.x.fixups.block 12 ++ h.x.pending.block 8 ++ HashTable.block 16 h.cx.ctrl h.cx.t.mask

/-- **An output's blocks, in the order its drop frees them**: the streams, the counts, each table's chunks and then their `Vec`, the segment's, the
Keccak steps. -/
def dropBlocks (hs hc : VecHdr) (h : SegHdrs) (rs : Nat → RowTable) (hl : VecHdr) : List Region :=
  hs.block 40 ++ hc.block 4 ++ ((List.range 6).flatMap fun t ↦ chunkBlocks rs t ++ (rs t).outer.block 24) ++ segDrop h ++ hl.block 200

/-- The blocks that the drop reads: the tables' chunks' `Vec`s and the links' table. -/
def headBlocks (h : SegHdrs) (rs : Nat → RowTable) : List Region :=
  ((List.range 6).flatMap fun t ↦ (rs t).outer.block 24) ++ HashTable.block 32 h.x.linkCtrl h.x.links.mask

end

public section

/-! ## The blocks -/

theorem dropBlocks_perm (hs hc : VecHdr) (h : SegHdrs) (rs : Nat → RowTable) (hl : VecHdr) :
    (dropBlocks hs hc h rs hl).Perm (heapBlocks hs hc h rs (hl.block 200)) := by
  refine List.perm_iff_count.mpr fun x ↦ ?_
  simp only [dropBlocks, heapBlocks, segDrop, SegHdrs.blocks, rowBlocks, RowTable.blocks, chunkBlocks, List.count_append, List.range_succ, List.range_zero,
    List.nil_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  omega

/-- **The kinds of an output's blocks**: the counts', the chunks of rows, the Keccak steps', those that the drop reads and the others `z`. -/
theorem dropBlocks_split (hs hc : VecHdr) (h : SegHdrs) (rs : Nat → RowTable) (hl : VecHdr) :
    ∃ z, (dropBlocks hs hc h rs hl).Perm (hc.block 4 ++ ((List.range 6).flatMap (chunkBlocks rs) ++ (hl.block 200 ++ (headBlocks h rs ++ z)))) := by
  refine ⟨hs.block 40 ++ (seedBlock h.x ++ HashTable.block 48 h.x.overCtrl h.x.over.mask ++ h.lv ++ h.x.events.block 32 ++ h.x.fixups.block 12 ++
    h.x.pending.block 8 ++ HashTable.block 16 h.cx.ctrl h.cx.t.mask), List.perm_iff_count.mpr fun x ↦ ?_⟩
  simp only [dropBlocks, headBlocks, segDrop, List.count_append, List.range_succ, List.range_zero, List.nil_append, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]
  omega

/-! ## A `Vec` and a table, as the drop reads them -/

/-- A `flatMap` over a list's indices as one over the list. -/
theorem flatMap_index {α β : Type} {f : Nat → List β} {g : α → List β} : ∀ {l : List α},
    (∀ i (hi : i < l.length), f i = g l[i]) → (List.range l.length).flatMap f = l.flatMap g := by
  intro l
  induction l generalizing f with
  | nil => exact fun _ ↦ rfl
  | cons x l ih =>
    intro h
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.flatMap_cons]
    exact congrArg₂ (· ++ ·) (h 0 (Nat.succ_pos _)) (ih (f := fun i ↦ f (i + 1)) fun i hi ↦ h (i + 1) (Nat.succ_lt_succ hi))

variable {d : DataMem}

/-- The word at a range's start. -/
theorem word_zero {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) : WordAt d (a + BitVec.ofNat 64 (8 * 0)) 8 v := by
  rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]
  exact h

/-- Word `k` of the value `b` bytes past `a`. -/
theorem field_add (a : BitVec 64) {b : Nat} (hb : b % 8 = 0) (k : Nat) : fieldOf d (a + BitVec.ofNat 64 b) k = fieldOf d a (b / 8 + k) := by
  unfold fieldOf
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show b + 8 * k = 8 * (b / 8 + k) by omega]

theorem field_word {a : BitVec 64} {k v : Nat} (h : WordAt d (a + BitVec.ofNat 64 (8 * k)) 8 v) : fieldOf d a k = v := h.2

/-- A `Vec`'s fields, as its header holds them. -/
theorem vec_fields {a : BitVec 64} {v : VecHdr} {n : Nat} (h : VecHdrAt d a v n) :
    fieldOf d a 0 = v.cap.toNat ∧ DropGlue.ptrOf d a 1 = v.ptr ∧ fieldOf d a 2 = n := by
  have h0 : fieldOf d a 0 = v.cap.toNat := field_word (k := 0) (word_zero h.1)
  have h1 : fieldOf d a 1 = v.ptr.toNat := field_word (k := 1) h.2.1
  refine ⟨h0, ?_, field_word (k := 2) h.2.2.1⟩
  unfold DropGlue.ptrOf
  rw [h1, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- What a `Vec`'s drop frees is its block's address, whatever its elements' size. -/
theorem vec_free {a : BitVec 64} {v : VecHdr} {n : Nat} (h : VecHdrAt d a v n) (size : Nat) :
    DropGlue.vecFree d a = (v.block size).map (·.1) := by
  obtain ⟨h0, h1, -⟩ := vec_fields h
  unfold DropGlue.vecFree VecHdr.block
  rw [h0, h1]
  by_cases hc : v.cap = 0
  · rw [hc]; rfl
  · have hn : v.cap.toNat ≠ 0 := fun h ↦ hc (BitVec.eq_of_toNat_eq h)
    simp only [hc, hn, ↓reduceIte, List.map_cons, List.map_nil]

/-- What one table's drop frees. -/
theorem rows_free {a : BitVec 64} {x : RowTable} (H : RowTableAt d a x) (size : Nat) :
    DropGlue.vecVecFree d a = (x.chunks.flatMap (·.1.block size) ++ x.outer.block 24).map (·.1) := by
  obtain ⟨-, h1, h2⟩ := vec_fields H.outer
  unfold DropGlue.vecVecFree DropGlue.arrayFree
  rw [h1, h2, List.map_append, List.map_flatMap, vec_free H.outer 24,
    flatMap_index (l := x.chunks) (f := fun j ↦ DropGlue.vecFree d (x.outer.ptr + BitVec.ofNat 64 (24 * j)))
      (g := fun v ↦ (v.1.block size).map (·.1)) fun i hi ↦ vec_free (H.chunks i hi) size]

/-- What a table's drop frees is its block's address. -/
theorem table_free (size : Nat) (ctrl : BitVec 64) (mask : Nat) :
    DropGlue.tableFree size ctrl mask = (HashTable.block size ctrl mask).map (·.1) := by
  unfold DropGlue.tableFree HashTable.block HashTable.ctrlOff
  by_cases h : mask = 0
  · simp [h]
  · simp only [h, ↓reduceIte, List.map_cons, List.map_nil]

/-- A table's fields, as its representation holds them. -/
theorem table_fields {K V W : Type} [DecidableEq K] {size : Nat} {enc : K → V → List UInt8} {hash : K → Nat} {key : K → Nat} {a ctrl : BitVec 64}
    {t : ProverAsm.Model.Segments.RawTable W} {val : V → W → Prop} (h : SegWalk.GenTableAt size enc hash key d a ctrl t val) :
    DropGlue.ptrOf d a 0 = ctrl ∧ fieldOf d a 1 = t.mask ∧ fieldOf d a 3 = t.items ∧ ctrl.toNat % 16 = 0 ∧ (∃ n, t.mask + 1 = 2 ^ n) ∧
      (∀ j < t.mask + 16, d.get? (ctrl + BitVec.ofNat 64 j) = some (t.ctrl j)) ∧
      t.items = ((List.range (t.mask + 1)).filter fun i ↦ decide ((t.ctrl i).toNat < 0x80)).length := by
  obtain ⟨g, hR, hm, hi, hcj, -, -, mp, hrep, -⟩ := h
  have h0 : fieldOf d a 0 = ctrl.toNat := field_word (k := 0) (word_zero hR.ptr)
  refine ⟨?_, hm ▸ field_word (k := 1) hR.mask, hi ▸ field_word (k := 3) hR.items, hR.align, hm ▸ hrep.pow2, fun j hj ↦ ?_, ?_⟩
  · unfold DropGlue.ptrOf
    rw [h0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [hR.ctrlBytes j (by unfold HashTable.ctrlLen; omega), hcj]
  · rw [← hi, hrep.items]
    simp only [HashTable.RawTable.count, HashTable.RawTable.Full, hm, hcj]

/-- A full bucket, as the drop's scan finds it. -/
theorem full_iff {ctrl : BitVec 64} {W : Type} {t : ProverAsm.Model.Segments.RawTable W}
    (h : ∀ j < t.mask + 16, d.get? (ctrl + BitVec.ofNat 64 j) = some (t.ctrl j)) {i : Nat} (hi : i < t.mask + 1) :
    DropGlue.full d ctrl i = decide ((t.ctrl i).toNat < 0x80) := by
  unfold DropGlue.full bucketFull
  rw [h i (by omega)]
  rfl

/-! ## The output -/

section
variable {o : BitVec 64} {g : ProverAsm.Model.Segments.Segment} {ks : Array LeanVM.Semantics.KeccakState} {x : SegTables} {h : SegHdrs}
  {rs : Nat → RowTable} {lb : List Region}

/-- What the links' drop frees: each full bucket's `Vec`, then the table. -/
theorem links_free {ra sa la : BitVec 64} (hP : HeapParts loopKit d ra sa la g ks x h rs lb) :
    DropGlue.linksFree d (sa + 152#64) = (h.lv ++ HashTable.block 32 h.x.linkCtrl h.x.links.mask).map (·.1) := by
  have hx := hP.hx
  subst hx
  obtain ⟨h0, h1, -, -, -, hc, -⟩ := table_fields hP.linksGen
  obtain ⟨lvh, hlv, hv⟩ := hP.linkVecs
  unfold DropGlue.linksFree
  dsimp only
  rw [h0, h1, List.map_append, ← table_free, hlv]
  have hf : (List.range (h.x.links.mask + 1)).filter (DropGlue.full d h.x.linkCtrl) =
      (List.range (h.x.links.mask + 1)).filter fun i ↦ decide ((h.x.links.ctrl i).toNat < 0x80) :=
    List.filter_congr fun i hi ↦ full_iff hc (List.mem_range.1 hi)
  have hb : ((List.range (h.x.links.mask + 1)).filter fun i ↦ decide ((h.x.links.ctrl i).toNat < 0x80)).flatMap
        (fun i ↦ DropGlue.vecFree d (h.x.linkCtrl - BitVec.ofNat 64 (32 * (i + 1)) + 8#64)) =
      (linkBlocks h.x.links lvh).map (·.1) := by
    unfold Execute.linkBlocks
    rw [List.map_flatMap]
    refine flatMap_congr fun i hi ↦ ?_
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hi
    exact vec_free (hv i (Nat.lt_succ_iff.1 (List.mem_range.1 h1)) (by simpa using h2)) 4
  by_cases hm : h.x.links.mask = 0
  · obtain ⟨g', -, hgm, -, hgc, -, -, mp, hrep, -⟩ := hP.linksGen
    have he := (hrep.empty (hgm.trans hm)).2.2 0 (by decide)
    rw [hgc] at he
    have hn : linkBlocks h.x.links lvh = [] := by
      unfold Execute.linkBlocks
      rw [hm]
      simp [he, HashTable.ctrlEmpty]
    simp [hm, hn, DropGlue.tableFree]
  · simp only [hm, ↓reduceIte, hf, hb]

variable {hs hc hl : VecHdr} {es : Nat → BitVec 64 × Nat} {pcs : Nat} {r : ProverAsm.Model.Execute.Run}

/-- **The drop frees `dropBlocks`, in order.** -/
theorem drop_free (hrun : RunAt d o hs es hc pcs r) (hseg : SegAt d (o + 288#64) x g)
    (hP : HeapParts loopKit d o (o + 288#64) (o + 560#64) g ks x h rs lb) (hL : VecHdrAt d (o + 560#64) hl ks.size) :
    (dropBlocks hs hc h rs hl).map (·.1) = runVec2Free d o := by
  have hlinks := links_free hP
  have hx := hP.hx
  subst hx
  obtain ⟨s0, s1, -, -, ⟨ns, hns⟩, -, -⟩ := table_fields hP.seedsGen
  obtain ⟨v0, v1, -⟩ := table_fields hP.overGen
  obtain ⟨hcT, -⟩ := hP.cache
  have mv : ∀ {b k v : Nat}, b % 8 = 0 → fieldOf d (o + 288#64 + BitVec.ofNat 64 b) k = v → fieldOf d (o + 288#64) (b / 8 + k) = v :=
    fun hb hw ↦ (field_add _ hb _).symm.trans hw
  have pv : ∀ {b k : Nat} {v : BitVec 64}, b % 8 = 0 → DropGlue.ptrOf d (o + 288#64 + BitVec.ofNat 64 b) k = v →
      DropGlue.ptrOf d (o + 288#64) (b / 8 + k) = v := fun hb hw ↦ by
    rw [← hw]
    unfold DropGlue.ptrOf
    rw [mv hb rfl]
  have c0 : DropGlue.ptrOf d (o + 288#64 + BitVec.ofNat 64 192) 0 = h.cx.ctrl := by
    have h0 : fieldOf d (o + 288#64 + BitVec.ofNat 64 192) 0 = h.cx.ctrl.toNat :=
      field_word (k := 0) (word_zero hcT.ptr)
    unfold DropGlue.ptrOf
    rw [h0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have c1 : fieldOf d (o + 288#64 + BitVec.ofNat 64 192) 1 = h.cx.t.mask := field_word (k := 1) hcT.mask
  have seeds : DropGlue.tableFree 40 h.x.seedCtrl h.x.seeds.mask = (seedBlock h.x).map (·.1) := by
    unfold DropGlue.tableFree seedBlock Args.cellTableBlock
    by_cases hm : h.x.seeds.mask = 0
    · simp [hm]
    · obtain ⟨m, hm2⟩ : ∃ m, h.x.seeds.mask + 1 = 2 * m := by
        rcases ns with _ | n
        · omega
        · exact ⟨2 ^ n, by rw [hns, Nat.pow_succ, Nat.mul_comm]⟩
      simp only [hm, ↓reduceIte, List.map_cons, List.map_nil]
      rw [show (40 * (h.x.seeds.mask + 1) + 15) / 16 * 16 = 40 * (h.x.seeds.mask + 1) by omega]
  have hsegF : DropGlue.segFree d (o + BitVec.ofNat 64 288) = (segDrop h).map (·.1) := by
    unfold DropGlue.segFree segDrop
    show DropGlue.tableFree 40 (DropGlue.ptrOf d (o + 288#64) 11) (fieldOf d (o + 288#64) 12) ++ _ ++ _ ++ _ ++ _ ++ _ ++ _ = _
    simp only [List.map_append]
    rw [pv (b := 88) (k := 0) (by decide) s0, mv (b := 88) (k := 1) (by decide) s1, pv (b := 120) (k := 0) (by decide) v0,
      mv (b := 120) (k := 1) (by decide) v1, pv (b := 192) (k := 0) (by decide) c0, mv (b := 192) (k := 1) (by decide) c1, seeds, table_free, table_free,
      vec_free hseg.events 32, vec_free hseg.fixups 12, vec_free hseg.pending 8]
    rw [show DropGlue.linksFree d (o + BitVec.ofNat 64 288 + 152#64) = _ from hlinks, List.map_append]
  have hrows : DropGlue.rowSetFree d (o + BitVec.ofNat 64 48) =
      ((List.range 6).flatMap fun t ↦ chunkBlocks rs t ++ (rs t).outer.block 24).map (·.1) := by
    unfold DropGlue.rowSetFree DropGlue.fieldsFree DropGlue.arrayFree
    rw [List.map_flatMap]
    refine flatMap_congr fun t ht ↦ ?_
    show DropGlue.vecVecFree d _ = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact rows_free (hP.rows t (List.mem_range.1 ht)) _
  have hprof : DropGlue.optVecFree d (o + BitVec.ofNat 64 240) = [] := by
    have e : fieldOf d (o + BitVec.ofNat 64 240) 0 = 2 ^ 64 - 1 :=
      field_word (k := 0) (word_zero hP.prof)
    unfold DropGlue.optVecFree
    rw [e]
    simp
  unfold dropBlocks DropGlue.RunVec2.runVec2Free
  rw [hsegF, hrows, hprof, List.append_nil, show o + BitVec.ofNat 64 0 = o from BitVec.add_zero _, vec_free hrun.streams 40, vec_free hrun.counts 4,
    vec_free hL 200]
  simp only [List.map_append]

/-- **What the drop needs of the output's layout holds**, if each block has fewer than `2 ^ 63` bytes. -/
theorem drop_ok (hP : HeapParts loopKit d o (o + 288#64) (o + 560#64) g ks x h rs lb) (h63 : ∀ b ∈ segDrop h, b.2 < 2 ^ 63) : RunVec2Ok d o := by
  have hx := hP.hx
  subst hx
  obtain ⟨-, s1, -, -, ⟨ns, hns⟩, -, -⟩ := table_fields hP.seedsGen
  obtain ⟨-, v1, -⟩ := table_fields hP.overGen
  obtain ⟨l0, l1, l3, lal, ⟨nl, hnl⟩, lc, li⟩ := table_fields hP.linksGen
  obtain ⟨hcT, -⟩ := hP.cache
  have mv : ∀ {b k v : Nat}, b % 8 = 0 → fieldOf d (o + 288#64 + BitVec.ofNat 64 b) k = v → fieldOf d (o + 288#64) (b / 8 + k) = v :=
    fun hb hw ↦ (field_add _ hb _).symm.trans hw
  have fits : ∀ {size mask : Nat} {ctrl : BitVec 64}, size ≤ 48 → (∀ b ∈ HashTable.block size ctrl mask, b ∈ segDrop h) →
      DropGlue.TableFits size mask := fun {size mask ctrl} hs hb ↦ by
    unfold DropGlue.TableFits
    by_cases hm : mask = 0
    · subst hm
      omega
    · have := h63 _ (hb (ctrl - BitVec.ofNat 64 (HashTable.ctrlOff size (mask + 1)), HashTable.ctrlOff size (mask + 1) + mask + 1 + 16)
        (by simp [HashTable.block, hm]))
      exact this
  refine ⟨fun t ht ↦ ?_, ?_, ?_, fun hne ↦ ?_, ?_⟩
  · have hT := (hP.rows t ht).outer
    rw [show o + BitVec.ofNat 64 (48 + 32 * t) = o + BitVec.ofNat 64 48 + BitVec.ofNat 64 (32 * t) by rw [BitVec.add_assoc, ← BitVec.ofNat_add]] at hT
    obtain ⟨h0, -, h2⟩ := vec_fields hT
    unfold DropGlue.VecOk
    rw [h0, h2]
    exact hT.2.2.2
  · show DropGlue.TableFits 40 (fieldOf d (o + 288#64) 12)
    rw [mv (b := 88) (k := 1) (by decide) s1]
    unfold DropGlue.TableFits
    by_cases hm : h.x.seeds.mask = 0
    · rw [hm]; decide
    · have := h63 (Args.cellTableBlock h.x.seedCtrl h.x.seeds.mask) (by
        simp only [segDrop, seedBlock, hm, ↓reduceIte, List.mem_append, List.mem_singleton, true_or])
      unfold Args.cellTableBlock at this
      dsimp only at this
      obtain ⟨m, hm2⟩ : ∃ m, h.x.seeds.mask + 1 = 2 * m := by
        rcases ns with _ | n
        · omega
        · exact ⟨2 ^ n, by rw [hns, Nat.pow_succ, Nat.mul_comm]⟩
      omega
  · show DropGlue.TableFits 48 (fieldOf d (o + 288#64) 16)
    rw [mv (b := 120) (k := 1) (by decide) v1]
    exact fits (ctrl := h.x.overCtrl) (by decide) fun b hb ↦ by simp only [segDrop, List.mem_append, hb, true_or, or_true]
  · replace hne : fieldOf d (o + 288#64 + 152#64) 1 ≠ 0 := hne
    show (fieldOf d (o + 288#64 + 152#64) 1 + 1).isPowerOfTwo ∧ fieldOf d (o + 288#64 + 152#64) 0 % 16 = 0 ∧
      ((List.range (fieldOf d (o + 288#64 + 152#64) 1 + 1)).filter (DropGlue.full d (DropGlue.ptrOf d (o + 288#64 + 152#64) 0))).length =
        fieldOf d (o + 288#64 + 152#64) 3 ∧ DropGlue.TableFits 32 (fieldOf d (o + 288#64 + 152#64) 1)
    have e0 : fieldOf d (o + 288#64 + 152#64) 0 = h.x.linkCtrl.toNat := by
      obtain ⟨g', hR, -⟩ := hP.linksGen
      exact field_word (k := 0) (word_zero hR.ptr)
    rw [l1, l3, l0, e0, li]
    refine ⟨hnl ▸ ProverAsm.Model.Shim.isPowerOfTwo_two_pow _, lal, congrArg List.length (List.filter_congr fun i hi ↦ full_iff lc (List.mem_range.1 hi)), ?_⟩
    exact fits (ctrl := h.x.linkCtrl) (by decide) fun b hb ↦ by simp only [segDrop, List.mem_append, hb, true_or, or_true]
  · show DropGlue.TableFits 16 (fieldOf d (o + 288#64) 25)
    rw [mv (b := 192) (k := 1) (by decide) (field_word (k := 1) hcT.mask)]
    exact fits (ctrl := h.cx.ctrl) (by decide) fun b hb ↦ by simp only [segDrop, List.mem_append, hb, or_true]

/-- **What the drop reads is in the blocks `headBlocks`.** -/
theorem drop_reads (hP : HeapParts loopKit d o (o + 288#64) (o + 560#64) g ks x h rs lb) :
    ∀ r ∈ runVec2Reads d o, ∃ b ∈ headBlocks h rs, Within r.1 r.2 b.1 b.2 := by
  have hx := hP.hx
  subst hx
  obtain ⟨l0, l1, -⟩ := table_fields hP.linksGen
  intro r hr
  rcases List.mem_append.1 hr with hr | hr
  · obtain ⟨t, ht, hr⟩ := List.mem_flatMap.1 hr
    have ht6 := List.mem_range.1 ht
    have hT := hP.rows t ht6
    rw [show o + BitVec.ofNat 64 (48 + 32 * t) = o + BitVec.ofNat 64 48 + BitVec.ofNat 64 (32 * t) by rw [BitVec.add_assoc, ← BitVec.ofNat_add]] at hT
    obtain ⟨-, h1, h2⟩ := vec_fields hT.outer
    unfold DropGlue.vecVecReads at hr
    rw [h1, h2] at hr
    by_cases hz : (rs t).chunks.length = 0
    · simp only [hz, ↓reduceIte, List.not_mem_nil] at hr
    · simp only [hz, ↓reduceIte, List.mem_singleton] at hr
      subst hr
      have hle := hT.outer.2.2.2
      have hc0 : (rs t).outer.cap ≠ 0 := fun h0 ↦ by
        rw [h0] at hle
        exact hz (Nat.le_zero.1 hle)
      refine ⟨((rs t).outer.ptr, 24 * (rs t).outer.cap.toNat), List.mem_append_left _ (List.mem_flatMap.2 ⟨t, ht, ?_⟩), Nat.le_refl _, ?_⟩
      · simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton]
      · dsimp only
        omega
  · replace hr : r ∈ DropGlue.linksReads d (o + 288#64 + 152#64) := hr
    unfold DropGlue.linksReads at hr
    dsimp only at hr
    rw [l0, l1] at hr
    by_cases hm : h.x.links.mask = 0
    · simp only [hm, ↓reduceIte, List.not_mem_nil] at hr
    · simp only [hm, ↓reduceIte, List.mem_singleton] at hr
      subst hr
      have e : HashTable.ctrlOff 32 (h.x.links.mask + 1) = 32 * (h.x.links.mask + 1) := by
        unfold HashTable.ctrlOff
        omega
      refine ⟨(h.x.linkCtrl - BitVec.ofNat 64 (32 * (h.x.links.mask + 1)), 32 * (h.x.links.mask + 1) + h.x.links.mask + 1 + 16),
        List.mem_append_right _ ?_, Nat.le_refl _, ?_⟩
      · simp only [HashTable.block, hm, ↓reduceIte, e, List.mem_singleton]
      · dsimp only
        omega

end

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.drop_free
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.drop_ok
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.drop_reads
