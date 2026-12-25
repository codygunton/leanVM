module

public import ProverX64V3Clmul.Execute.ExecOnce.MemDrop.Env
public import ProverX64V3Clmul.Execute.SegRun.Worker.RetainBits
public import ProverX64V3Clmul.Execute.SegRun.Worker.RetainIter

/-!
# `drop_glue::<Mem>` (x86-64): the links' table

The links' table (`HashMap<u32, Vec<u32>>` at the `Mem`'s byte `696`) as the drop reads it
(`LF`): its header's words, its control bytes, its shape, its full buckets' `Vec<u32>`s (`lvh`).
The full-bucket iterator's bit lemmas (`SegRun.Worker.RetainBits`) are stated for a
`HashTable.RawTable Nat Cell`: `lview` is the links' table in that form, its keys and values
dropped (the iterator reads only the mask and the control bytes).

- `lvDone v`: the `Vec`s' blocks of the first `v` full buckets, the drop's order;
- `tblk`: the table's block, the buckets then the control bytes;
- `Cx.lf`: the facts, from `MemFullAt`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.MemDrop

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib ProverX64V3Clmul.KeccakGkr
open ProverX64V3Clmul.Shim.Drop (Fr Pre Post Tail Pushed Blk frm Loc within_add Within wf_of_list)
open ProverX64V3Clmul.Execute.WalkMem (MemHdrs MemFullAt memBytes pageRegs)
open ProverX64V3Clmul.Execute.SegRun (linkBucket)
open ProverAsm.Model.Execute (Mem Cell)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Runtime.HashTable (RawTable)

@[expose] public section

/-- **The links' table as the iterator's lemmas take it**: its mask, items and control bytes; no
values. -/
def lview (t : ProverAsm.Model.Segments.RawTable (List Nat)) : RawTable Nat Cell :=
  ⟨t.mask, t.items, 0, t.ctrl, t.key, fun _ ↦ Cell.unwritten⟩

/-- A full bucket's `Vec<u32>`'s block. -/
abbrev lb (lvh : Nat → VecHdr) (i : Nat) : List Region := (lvh i).block 4

/-- The links' `Vec`s' blocks of the first `v` full buckets. -/
def lvDone (hm : MemHdrs) (lvh : Nat → VecHdr) (v : Nat) : List Region :=
  ((lview hm.t).fullList.take v).flatMap (lb lvh)

/-- **The table's block** (a table of `mask + 1` buckets): the buckets, 32 bytes each, then the
control bytes. -/
def tblk (ctrl : BitVec 64) (mask : Nat) : Region :=
  (ctrl - BitVec.ofNat 64 (32 * (mask + 1)), 33 * (mask + 1) + 16)

/-- The blocks given back before the links': the pages, the page table's buffer. -/
abbrev preL (hm : MemHdrs) (y : Mem GPow) : List Region := pageRegs hm.pg y.pages ++ hm.pt.block 8

/-- **The links' table as the drop reads it**, its `Vec`s' headers `lvh`: the control bytes'
pointer, the mask and the items at `696`, `704`, `720`; the control bytes, 16-aligned; its shape
and items; the empty table's bytes; the `Vec`s' blocks, one per full bucket, and their headers. -/
structure LF (hm : MemHdrs) (a : BitVec 64) (d : DataMem) (lvh : Nat → VecHdr) : Prop where
  ctrlW : WordAt d (a + BitVec.ofNat 64 696) 8 hm.ctrl.toNat
  maskW : WordAt d (a + BitVec.ofNat 64 704) 8 hm.t.mask
  itemsW : WordAt d (a + BitVec.ofNat 64 720) 8 hm.t.items
  align : hm.ctrl.toNat % 16 = 0
  bytes : ∀ j < hm.t.mask + 16, d.get? (hm.ctrl + BitVec.ofNat 64 j) = some (hm.t.ctrl j)
  shape : (lview hm.t).Shape
  items : hm.t.items = (lview hm.t).fullList.length
  empty : hm.t.mask = 0 → ∀ j < 17, hm.t.ctrl j = HashTable.ctrlEmpty
  lv : hm.lv = (lview hm.t).fullList.flatMap (lb lvh)
  vec : ∀ i ≤ hm.t.mask, (hm.t.ctrl i).toNat < 0x80 →
    VecHdrAt d (linkBucket hm.ctrl i + 8#64) (lvh i) (hm.t.val i).length

end

public section

/-! ## Tables -/

/-- A table's shape depends only on its mask and control bytes. -/
theorem shape_of {K V K' V' : Type} {t : RawTable K V} {t' : RawTable K' V'} (hm : t'.mask = t.mask)
    (hc : ∀ j, t'.ctrl j = t.ctrl j) (h : t.Shape) : t'.Shape := by
  obtain ⟨p, c, mi⟩ := h
  refine ⟨by rw [hm]; exact p, fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · have := c i (by rw [← hm]; exact hi)
    simp only [RawTable.Full] at this ⊢
    rw [hc]
    exact this
  · have := mi j hj
    simp only [RawTable.trail] at this ⊢
    simp only [hm, hc]
    exact this

theorem ctrlOff32 (n : Nat) : HashTable.ctrlOff 32 n = 32 * n := by
  unfold HashTable.ctrlOff
  omega

/-- **The table's block**, the table not the empty one. -/
theorem block_eq {ctrl : BitVec 64} {mask : Nat} (h0 : mask ≠ 0) :
    HashTable.block 32 ctrl mask = [tblk ctrl mask] := by
  simp only [HashTable.block, h0, ↓reduceIte, ctrlOff32, tblk]
  rw [show 32 * (mask + 1) + mask + 1 + 16 = 33 * (mask + 1) + 16 by omega]

/-- The empty table has no block. -/
theorem block_zero {ctrl : BitVec 64} : HashTable.block 32 ctrl 0 = [] := by
  simp [HashTable.block]

/-! ## Lists -/

theorem take_flatMap_prefix {α β : Type} (f : α → List β) (L : List α) (n : Nat) :
    (L.take n).flatMap f <+: L.flatMap f := by
  conv_rhs => rw [← List.take_append_drop n L]
  rw [List.flatMap_append]
  exact List.prefix_append _ _

theorem take_succ_flatMap {α β : Type} (f : α → List β) {L : List α} {n : Nat} (h : n < L.length) :
    (L.take (n + 1)).flatMap f = (L.take n).flatMap f ++ f L[n] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some, List.flatMap_append,
    List.flatMap_singleton]


/-! ## The full-bucket iterator, on numbers -/

/-- A group below the last of a power-of-two table is whole. -/
theorem pow2_group {m a n : Nat} (hm : m + 1 = 2 ^ n) (ha1 : 0 < a) (ha : 16 * a ≤ m) :
    16 * a + 16 ≤ m + 1 := by
  have hn : 4 ≤ n := by
    by_contra h
    have : 2 ^ n ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have e : 2 ^ n = 16 * 2 ^ (n - 4) := by
    rw [show 16 = 2 ^ 4 from rfl, ← Nat.pow_add, Nat.add_sub_cancel' hn]
  omega

open ProverX64V3Clmul.Execute.SegRun.Worker (fullBits fullBits_testBit fullBits_lt testBit_shr_shl
  fullList_sorted fullList_nodup fullList_get filter_lt_eq filter_lt_succ take_filter_lt
  not_mem_take_get of_mem_fullList mem_fullList)

/-- **The iterator in group `G`, below bit `j0` done, after `v` full buckets**, a full bucket left. -/
structure It (t : RawTable Nat Cell) (G j0 v : Nat) : Prop where
  j0le : j0 ≤ 16
  grp : 16 * G ≤ t.mask
  more : v < t.fullList.length
  vis : v = (t.fullList.filter (· < 16 * G + j0)).length

section
variable {t : RawTable Nat Cell} {G j0 v : Nat}

theorem It.start (h : 0 < t.fullList.length) : It t 0 0 0 :=
  ⟨by omega, by omega, h, by simp⟩

/-- The `v`-th full bucket is at `16 G + j0` or after. -/
theorem It.next_ge (I : It t G j0 v) {i : Nat} (hi : t.fullList[v]? = some i) : 16 * G + j0 ≤ i := by
  by_contra hlt
  have hm : i ∈ t.fullList.take v := by
    rw [I.vis, take_filter_lt fullList_sorted, List.mem_filter]
    exact ⟨List.mem_of_getElem? hi, by simpa using (by omega : i < 16 * G + j0)⟩
  exact not_mem_take_get fullList_nodup hi hm

/-- **A group with no full bucket from `j0`**: the next group is whole and has the iterator. -/
theorem It.next (I : It t G j0 v) (hs : t.Shape) (hz : fullBits t G >>> j0 <<< j0 = 0) :
    16 * (G + 1) + 16 ≤ t.mask + 1 ∧ It t (G + 1) 0 v := by
  have nofull : ∀ x ∈ t.fullList, ¬ (16 * G + j0 ≤ x ∧ x < 16 * (G + 1) + 0) := by
    intro x hx ⟨hxa, hxb⟩
    obtain ⟨hxl, hxf⟩ := of_mem_fullList hx
    have hb := fullBits_testBit t G (x - 16 * G)
    rw [show 16 * G + (x - 16 * G) = x by omega] at hb
    have h1 : (fullBits t G >>> j0 <<< j0).testBit (x - 16 * G) = true := by
      rw [testBit_shr_shl, hb]
      simp [show j0 ≤ x - 16 * G by omega, show x - 16 * G < 16 by omega, hxl, hxf]
    rw [hz] at h1
    simp at h1
  obtain ⟨i, hi⟩ : ∃ i, t.fullList[v]? = some i := ⟨_, List.getElem?_eq_getElem I.more⟩
  have hge := I.next_ge hi
  have hgr : 16 * (G + 1) ≤ i := by
    by_contra hlt
    exact nofull i (List.mem_of_getElem? hi) ⟨hge, by omega⟩
  have hil := (of_mem_fullList (List.mem_of_getElem? hi)).1
  obtain ⟨n, hn⟩ := hs.pow2
  have hw := pow2_group hn (by omega) (show 16 * (G + 1) ≤ t.mask by omega)
  refine ⟨hw, ⟨by omega, by omega, I.more, ?_⟩⟩
  rw [I.vis]
  exact (congrArg List.length (filter_lt_eq (by have := I.j0le; omega) nofull)).symm

/-- **The bucket the iterator stops at**: the first full one of `G` from `j0`, the `v`-th. -/
theorem It.cur (I : It t G j0 v) {j : Nat} (hj0 : j0 ≤ j) (hj : j < 16)
    (hbit : (fullBits t G).testBit j = true)
    (hfirst : ∀ j', j0 ≤ j' → j' < j → (fullBits t G).testBit j' = false) :
    t.fullList[v]? = some (16 * G + j) ∧ 16 * G + j ≤ t.mask ∧ t.Full (16 * G + j) := by
  have hb := fullBits_testBit t G j
  rw [hbit] at hb
  simp only [Bool.true_eq, Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨-, hil, hif⟩ := hb
  refine ⟨fullList_get ?_ hil hif, hil, hif⟩
  rw [I.vis]
  refine (congrArg List.length (filter_lt_eq (a := 16 * G + j0) (b := 16 * G + j) (by omega)
    fun x hx ⟨hxa, hxb⟩ ↦ ?_)).symm
  obtain ⟨hxl, hxf⟩ := of_mem_fullList hx
  have := hfirst (x - 16 * G) (by omega) (by omega)
  rw [fullBits_testBit, show 16 * G + (x - 16 * G) = x by omega] at this
  simp [show x - 16 * G < 16 by omega, hxl, hxf] at this

/-- **Past the bucket**: the iterator from `j + 1`, one more full bucket visited. -/
theorem It.after (I : It t G j0 v) {j : Nat} (hj0 : j0 ≤ j) (hj : j < 16)
    (hfirst : ∀ j', j0 ≤ j' → j' < j → (fullBits t G).testBit j' = false)
    (hnth : t.fullList[v]? = some (16 * G + j)) (hmore : v + 1 < t.fullList.length) :
    It t G (j + 1) (v + 1) where
  j0le := hj
  grp := I.grp
  more := hmore
  vis := by
    have hm : 16 * G + j ∈ t.fullList := List.mem_of_getElem? hnth
    rw [show 16 * G + (j + 1) = 16 * G + j + 1 by omega, filter_lt_succ hm fullList_nodup]
    congr 1
    rw [I.vis]
    refine (congrArg List.length (filter_lt_eq (a := 16 * G + j0) (b := 16 * G + j)
      (by omega) fun x hx ⟨hxa, hxb⟩ ↦ ?_)).symm
    obtain ⟨hxl, hxf⟩ := of_mem_fullList hx
    have := hfirst (x - 16 * G) (by omega) (by omega)
    rw [fullBits_testBit, show 16 * G + (x - 16 * G) = x by omega] at this
    simp [show x - 16 * G < 16 by omega, hxl, hxf] at this

end


/-- One more full bucket's `Vec` given back. -/
theorem lvDone_succ {hm : MemHdrs} {lvh : Nat → VecHdr} {v i : Nat}
    (h : (lview hm.t).fullList[v]? = some i) : lvDone hm lvh (v + 1) = lvDone hm lvh v ++ lb lvh i := by
  obtain ⟨hv, he⟩ := List.getElem?_eq_some_iff.mp h
  unfold lvDone
  rw [take_succ_flatMap _ hv, he]

/-- All the full buckets' `Vec`s. -/
theorem lvDone_all {hm : MemHdrs} {lvh : Nat → VecHdr} {a : BitVec 64} {d : DataMem}
    (L : LF hm a d lvh) {v : Nat} (h : (lview hm.t).fullList.length ≤ v) : lvDone hm lvh v = hm.lv := by
  unfold lvDone
  rw [List.take_of_length_le h, L.lv]

variable [Host] {k : Nat} {rt : Runtime} {S Sf : Nat} {σ : RtState} {hm : MemHdrs} {y : Mem GPow}
  {m0 mp : MachineData} {d : List Blk} {st : MachineState}

/-- **The links' facts**, from `MemFullAt`. -/
theorem Cx.lf (C : Cx k rt S Sf σ hm y m0 mp) : ∃ lvh, LF hm C.a m0.dmem lvh := by
  have F := C.full
  obtain ⟨g, hRT, hgm, hgi, hgc, -, -, mp, hrep, -⟩ := F.linksGen
  obtain ⟨lvh, hlv, hvec⟩ := F.linkVecs
  have hs : (lview hm.t).Shape := shape_of (t := g) hgm.symm (fun j ↦ (hgc j).symm) hrep.shape
  have hcnt : g.count none = (lview hm.t).fullList.length := by
    simp only [RawTable.count, RawTable.fullList, RawTable.Full, lview, hgm, hgc]
    congr 1
  refine ⟨lvh, ⟨hRT.ptr, ?_, ?_, hRT.align, fun j hj ↦ ?_, hs, ?_, fun h0 j hj ↦ ?_, hlv,
    fun i hi hf ↦ (hvec i hi hf).1⟩⟩
  · have := hRT.mask
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hgm] at this
    exact this
  · have := hRT.items
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hgi] at this
    exact this
  · rw [hRT.ctrlBytes j (by simp only [HashTable.ctrlLen, hgm]; exact hj), hgc]
  · rw [← hgi, hrep.items, hcnt]
  · rw [← hgc]
    exact (hrep.empty (by rw [hgm]; exact h0)).2.2 j hj

end

end ProverX64V3Clmul.Execute.ExecOnce.MemDrop
