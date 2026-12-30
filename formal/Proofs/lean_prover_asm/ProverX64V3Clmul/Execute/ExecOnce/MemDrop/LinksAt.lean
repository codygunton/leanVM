module

public import ProverX64V3Clmul.Execute.ExecOnce.MemDrop.At
public import ProverX64V3Clmul.Execute.ExecOnce.MemDrop.Links

/-!
# `drop_glue::<Mem>` (x86-64): the links' table

The links' table (`HashMap<u32, Vec<u32>>` at the `Mem`'s byte `696`) as the drop reads it
(`LF`): its header's words, its control bytes, its shape, its full buckets' `Vec<u32>`s (`lvh`).
The full-bucket iterator's bit lemmas (`SegRun.Worker.RetainBits`) are stated for a
`HashTable.RawTable Nat Cell`: `lview` is the links' table in that form, its keys and values
dropped (the iterator reads only the mask and the control bytes).

- `lvDone v`: the `Vec`s' blocks of the first `v` full buckets, the drop's order;
- `tblk`: the table's block, the buckets then the control bytes;
- `Cx.lf`: the facts, from `MemDropAt`.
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

/-- The links' `Vec`s' blocks of the first `v` full buckets. -/
def lvDone (hm : MemHdrs) (lvh : Nat → VecHdr) (v : Nat) : List Region :=
  ((lview hm.t).fullList.take v).flatMap (lb lvh)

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
  bytes : hm.t.mask ≠ 0 → ∀ j < hm.t.mask + 16, d.get? (hm.ctrl + BitVec.ofNat 64 j) = some (hm.t.ctrl j)
  shape : (lview hm.t).Shape
  items : hm.t.items = (lview hm.t).fullList.length
  empty : hm.t.mask = 0 → ∀ j < 17, hm.t.ctrl j = HashTable.ctrlEmpty
  lv : hm.lv = (lview hm.t).fullList.flatMap (lb lvh)
  vec : ∀ i ≤ hm.t.mask, (hm.t.ctrl i).toNat < 0x80 →
    VecHdrAt d (linkBucket hm.ctrl i + 8#64) (lvh i) (hm.t.val i).length

end

public section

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

/-- Bytes in the table's block, by their offset. -/
theorem tblk_off {ctrl : BitVec 64} {mask o n : Nat} (h : o + n ≤ 33 * (mask + 1) + 16) {b : BitVec 64}
    (hb : b = (tblk ctrl mask).1 + BitVec.ofNat 64 o) {p : BitVec 64} (hp : InRange b n p) :
    InRange (tblk ctrl mask).1 (tblk ctrl mask).2 p :=
  Hints.inRange_sub (o := o) h (hb ▸ hp)

/-- **The links' facts**, from `MemDropAt`. -/
theorem Cx.lf (C : Cx k rt S Sf σ hm y m0 mp) : ∃ lvh, LF hm C.a m0.dmem lvh := by
  obtain ⟨d1, F, hag⟩ := C.full
  obtain ⟨g, hRT, hgm, hgi, hgc, -, -, mp, hrep, -⟩ := F.linksGen
  obtain ⟨lvh, hlv, hvec⟩ := F.linkVecs
  have hA : ∀ p, InRange C.a memBytes p → m0.dmem.get? p = d1.get? p := fun p hp ↦ hag p (.inl hp)
  have hT : hm.t.mask ≠ 0 → ∀ p, InRange (tblk hm.ctrl hm.t.mask).1 (tblk hm.ctrl hm.t.mask).2 p → m0.dmem.get? p = d1.get? p :=
    fun h0 p hp ↦ hag p (.inr ⟨_, by simp [MemHdrs.blocks, block_eq h0], hp⟩)
  have hs : (lview hm.t).Shape := shape_of (t := g) hgm.symm (fun j ↦ (hgc j).symm) hrep.shape
  have hcnt : g.count none = (lview hm.t).fullList.length := by
    simp only [RawTable.count, RawTable.fullList, RawTable.Full, lview, hgm, hgc]
    congr 1
  have he : hm.t.mask = 0 → ∀ j < 17, hm.t.ctrl j = HashTable.ctrlEmpty := fun h0 j hj ↦ by
    rw [← hgc]
    exact (hrep.empty (by rw [hgm]; exact h0)).2.2 j hj
  refine ⟨lvh, ⟨Hints.WordAt.of_agreeIn (o := 696) hRT.ptr (by decide) hA, ?_, ?_, hRT.align, fun h0 j hj ↦ ?_, hs, ?_, he, hlv,
    fun i hi hf ↦ ?_⟩⟩
  · have := hRT.mask
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hgm] at this
    exact Hints.WordAt.of_agreeIn (o := 704) this (by decide) hA
  · have := hRT.items
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hgi] at this
    exact Hints.WordAt.of_agreeIn (o := 720) this (by decide) hA
  · have e : hm.ctrl + BitVec.ofNat 64 j = (tblk hm.ctrl hm.t.mask).1 + BitVec.ofNat 64 (32 * (hm.t.mask + 1) + j) := by
      simp only [tblk]
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
    rw [hT h0 _ (by rw [e]; exact Hints.inRange_off0 (by simp only [tblk]; omega)),
      hRT.ctrlBytes j (by simp only [HashTable.ctrlLen, hgm]; exact hj), hgc]
  · rw [← hgi, hrep.items, hcnt]
  · have h0 : hm.t.mask ≠ 0 := fun h0 ↦ by
      obtain rfl : i = 0 := by omega
      rw [he h0 0 (by decide)] at hf
      exact absurd hf (by decide)
    refine Hints.VecHdrAt.of_agree (hvec i hi hf).1 fun p hp ↦ hT h0 p (tblk_off (o := 32 * (hm.t.mask - i) + 8) (n := 24) (by omega) ?_ hp)
    have e : 32 * (hm.t.mask + 1) = 32 * (hm.t.mask - i) + 32 * (i + 1) := by omega
    simp only [tblk, linkBucket]
    rw [e, BitVec.ofNat_add (32 * (hm.t.mask - i)) (32 * (i + 1)), BitVec.ofNat_add]
    bv_omega

end

end ProverX64V3Clmul.Execute.ExecOnce.MemDrop
