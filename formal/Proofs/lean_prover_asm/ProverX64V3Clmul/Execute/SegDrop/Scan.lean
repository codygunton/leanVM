module

public import ProverX64V3Clmul.Execute.SegDrop.Kit

/-!
# `drop_glue::<Segment>` (x86-64): the links' scan's states

As `drop_glue::<Mem>`'s (`ExecOnce.MemDrop.Scan`), whose code for the links' table this drop repeats:
`Sc`, the full-bucket iterator with its registers, and `Dn`, the links' `Vec`s given back; the links'
table's block (`Cx.tb`), its groups and buckets in it.
-/

namespace ProverX64V3Clmul.Execute.SegDrop

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib ProverX64V3Clmul.KeccakGkr
open ProverX64V3Clmul.Shim.Drop (Fr Pre Post Tail Pushed Blk frm Loc within_add Within wf_of_list Cover
  Done)
open ProverX64V3Clmul.Execute.SegmentsSegmentSegment
open ProverX64V3Clmul.Execute.SegWalk (SegHdrs)
open ProverX64V3Clmul.Execute.SegRun (linkBucket seedBlock)
open ProverX64V3Clmul.Execute.SegRun.Worker (fullBits fullBits_lt CtrlAt notGrpS mergeGrpS notGrp_low16
  mergeGrp_low16 iter_ctz ctz32_apply)
open ProverX64V3Clmul.Execute.ExecOnce.MemDrop (mF mF_ok mF_cover savedAt ME eval_ptr8 got nS NE nS_reg
  gS bucketKey bucketKey_eq bkS bcS
  init_reg' kept_of xor_cond and16_cond ctzShl shl5 sub_sub_ofNat align16 cmp_eq_nat eq_ofNat add_ofNat0
  sub6 cs6 within_self eq0 and_self_eq0 sub1_toNat sub1_eq0 toNat_ofNat_of_wordAt lit_add loc_word lview lb
  tblk shape_of ctrlOff32 block_eq block_zero take_flatMap_prefix take_succ_flatMap It vblock_ne vblock_zero
  addr_add)
open ProverAsm.Model.Execute (Cell)
open ProverAsm.Runtime.HashTable (RawTable)

public section

variable [Host] {k : Nat} {rt : Runtime} {S Sf : Nat} {σ : RtState} {sg : SegHdrs}
  {m0 mp : MachineData} {d : List Blk} {st : MachineState} {lvh : Nat → VecHdr}

section
variable (C : Cx k rt S Sf σ sg m0 mp) (L : LF sg C.a m0.dmem lvh)
include C L

/-- **The links' table's block**, the table not the empty one: one of the drop's, positive, its
control bytes `32 (mask + 1)` in. -/
theorem Cx.tb (h0 : sg.x.links.mask ≠ 0) :
    tblk sg.x.linkCtrl sg.x.links.mask ∈ segD sg ∧
      (tblk sg.x.linkCtrl sg.x.links.mask).1.toNat + 32 * (sg.x.links.mask + 1) = sg.x.linkCtrl.toNat ∧
      NoWrap (tblk sg.x.linkCtrl sg.x.links.mask).1 (tblk sg.x.linkCtrl sg.x.links.mask).2 := by
  have hmem : tblk sg.x.linkCtrl sg.x.links.mask ∈ segD sg := by
    rw [segD_links, block_eq h0]; simp
  have hb := C.blk hmem
  have hnw := hb.2.2.1
  refine ⟨hmem, ?_, hnw⟩
  unfold NoWrap at hnw
  simp only [tblk] at hnw ⊢
  have hc := sg.x.linkCtrl.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat] at hnw ⊢
  omega

/-- The links' table's block is none of the blocks given back before the links' table. -/
theorem Cx.tb_notin (h0 : sg.x.links.mask ≠ 0) (v : Nat) :
    tblk sg.x.linkCtrl sg.x.links.mask ∉ preL sg ++ lvDone sg lvh v := by
  intro hin
  have hnd := C.V.nodup
  rw [segD_links, block_eq h0] at hnd
  have hpre : preL sg ++ lvDone sg lvh v <+: preL sg ++ sg.lv := by
    rw [L.lv]
    exact List.prefix_append_right_inj _ |>.mpr (take_flatMap_prefix _ _ _)
  rw [List.nodup_append] at hnd
  exact hnd.2.2 _ (hpre.subset hin) _ (by simp) rfl

/-- An area of the links' table's block. -/
theorem Cx.tb_within (h0 : sg.x.links.mask ≠ 0) {a : BitVec 64} {o n : Nat}
    (ha : a.toNat = sg.x.linkCtrl.toNat - 32 * (sg.x.links.mask + 1) + o) (hon : o + n ≤ 33 * (sg.x.links.mask + 1) + 16) :
    Within a n (tblk sg.x.linkCtrl sg.x.links.mask).1 (tblk sg.x.linkCtrl sg.x.links.mask).2 := by
  obtain ⟨-, he, -⟩ := C.tb L h0
  unfold Within
  simp only [tblk] at he ⊢
  omega

/-- The bytes of the links' table's block keep their entry values until it is given back. -/
theorem Cx.tb_get (h0 : sg.x.links.mask ≠ 0) {v : Nat}
    (T : Tail mF rt S σ (segD sg) m0 mp (preL sg ++ lvDone sg lvh v) st) {a : BitVec 64}
    (ha : InRange (tblk sg.x.linkCtrl sg.x.links.mask).1 (tblk sg.x.linkCtrl sg.x.links.mask).2 a) :
    st.data.dmem.get? a = m0.dmem.get? a :=
  T.get_blk C.V C.P (C.tb L h0).1 (C.tb_notin L h0 v) ha

/-- Group `G'`'s control bytes: 16 bytes, `16 G'` from the control bytes, in the table's block. -/
theorem Cx.grp_within (h0 : sg.x.links.mask ≠ 0) {G' : Nat} (hG : 16 * G' ≤ sg.x.links.mask + 1) :
    (sg.x.linkCtrl + BitVec.ofNat 64 (16 * G')).toNat = sg.x.linkCtrl.toNat + 16 * G' ∧
      Within (sg.x.linkCtrl + BitVec.ofNat 64 (16 * G')) 16 (tblk sg.x.linkCtrl sg.x.links.mask).1
        (tblk sg.x.linkCtrl sg.x.links.mask).2 := by
  obtain ⟨-, he, hnw⟩ := C.tb L h0
  unfold NoWrap at hnw
  simp only [tblk] at he hnw
  have ht : (sg.x.linkCtrl + BitVec.ofNat 64 (16 * G')).toNat = sg.x.linkCtrl.toNat + 16 * G' :=
    toNat_add_of_lt (by omega)
  exact ⟨ht, C.tb_within L h0 (o := 32 * (sg.x.links.mask + 1) + 16 * G') (by rw [ht]; omega) (by omega)⟩

/-- **Group `G'`'s control bytes in memory**, at a state of the scan. -/
theorem Cx.grp_bytes (h0 : sg.x.links.mask ≠ 0) {G' v : Nat} (hG : 16 * G' ≤ sg.x.links.mask)
    (T : Tail mF rt S σ (segD sg) m0 mp (preL sg ++ lvDone sg lvh v) st) {j : Nat} (hj : j < 16) :
    st.data.dmem.get? (sg.x.linkCtrl + BitVec.ofNat 64 (16 * G') + BitVec.ofNat 64 j) =
      some ((lview sg.x.links).ctrl (16 * G' + j)) := by
  obtain ⟨ht, hw⟩ := C.grp_within L h0 (G' := G') (by omega)
  have hnw := (C.tb L h0).2.2
  rw [C.tb_get L h0 T (hw.inRange hnw hj), Shim.Drop.add_add_ofNat]
  exact L.bytes h0 _ (by omega)

/-- Bucket `i`'s `Vec`'s capacity and buffer: 16 bytes at `linkBucket ctrl i + 8`, in the table's
block. -/
theorem Cx.bkt_within (h0 : sg.x.links.mask ≠ 0) {i : Nat} (hi : i ≤ sg.x.links.mask) :
    (linkBucket sg.x.linkCtrl i + 8#64).toNat = sg.x.linkCtrl.toNat - 32 * (i + 1) + 8 ∧
      Within (linkBucket sg.x.linkCtrl i + 8#64) 16 (tblk sg.x.linkCtrl sg.x.links.mask).1 (tblk sg.x.linkCtrl sg.x.links.mask).2 := by
  obtain ⟨-, he, hnw⟩ := C.tb L h0
  unfold NoWrap at hnw
  simp only [tblk] at he hnw
  have h1 : (linkBucket sg.x.linkCtrl i).toNat = sg.x.linkCtrl.toNat - 32 * (i + 1) := by
    unfold linkBucket
    exact toNat_sub_of_le (by omega)
  have ht : (linkBucket sg.x.linkCtrl i + 8#64).toNat = sg.x.linkCtrl.toNat - 32 * (i + 1) + 8 := by
    rw [toNat_add_of_lt (i := 8) (by omega), h1]
  exact ⟨ht, C.tb_within L h0 (o := 32 * (sg.x.links.mask + 1) - 32 * (i + 1) + 8) (by rw [ht]; omega)
    (by omega)⟩

end


/-! ## The scan's states -/

/-- **The scan at the head (`b11`), a bucket (`b13`) or a group (`b12`)**, at code offset `o`: the
iterator in group `G` from bit `j0` after `v` full buckets, their `Vec`s given back; R12 the group's
buckets' end (`ctrl - 512 G`), R13 the next group's control bytes, R14's low 16 bits the group's
full buckets from `j0`, R15 the full buckets left, RBP `free`, RBX the segment, the frame's local the
mask. -/
structure Sc [Host] {k : Nat} {rt : Runtime} {S Sf : Nat} {σ : RtState} {sg : SegHdrs}
    {m0 mp : MachineData} (C : Cx k rt S Sf σ sg m0 mp) (lvh : Nat → VecHdr) (G j0 v o : Nat)
    (st : MachineState) : Prop where
  T : Tail mF rt S σ (segD sg) m0 mp (preL sg ++ lvDone sg lvh v) st
  it : It (lview sg.x.links) G j0 v
  r12 : st.data.regs.get64 .r12 = sg.x.linkCtrl - BitVec.ofNat 64 (512 * G)
  r13 : st.data.regs.get64 .r13 = sg.x.linkCtrl + BitVec.ofNat 64 (16 * (G + 1))
  r14 : (st.data.regs.get64 .r14).toNat % 2 ^ 16 = fullBits (lview sg.x.links) G >>> j0 <<< j0
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 ((lview sg.x.links).fullList.length - v)
  rbp : st.data.regs.get64 .rbp = (Kraken.label! "free").toBitVec
  rbx : st.data.regs.get64 .rbx = C.a
  loc : wordOf st.data.dmem (stackBelow m0 (mF.P + 8) + BitVec.ofNat 64 8) 8 = sg.x.links.mask
  pc : st.pc = Host.addrOf (k + o)

/-- **The links' `Vec`s given back** (`b16`), the table not the empty one. -/
structure Dn [Host] {k : Nat} {rt : Runtime} {S Sf : Nat} {σ : RtState} {sg : SegHdrs}
    {m0 mp : MachineData} (C : Cx k rt S Sf σ sg m0 mp) (st : MachineState) : Prop where
  T : Tail mF rt S σ (segD sg) m0 mp (preL sg ++ sg.lv) st
  rbx : st.data.regs.get64 .rbx = C.a
  loc : wordOf st.data.dmem (stackBelow m0 (mF.P + 8) + BitVec.ofNat 64 8) 8 = sg.x.links.mask
  pc : st.pc = Host.addrOf (k + b16Offset)

section
variable (C : Cx k rt S Sf σ sg m0 mp) (L : LF sg C.a m0.dmem lvh)
include C L

/-- The full buckets' count is below `2 ^ 64`. -/
theorem Cx.len_lt : (lview sg.x.links).fullList.length < 2 ^ 64 := by
  rw [← L.items, ← L.itemsW.2]
  exact ProverAsm.Runtime.LibcWitness.wordOf_lt _ _

/-- The mask is below `2 ^ 64`. -/
theorem Cx.mask_lt : sg.x.links.mask < 2 ^ 64 := by
  rw [← L.maskW.2]
  exact ProverAsm.Runtime.LibcWitness.wordOf_lt _ _

/-- **The bucket's address**: `R12 - 32 tzcnt(R14)` is `ctrl - 32 i`, bucket `i = 16 G + b`, the
`Vec`'s header 24 below it. -/
theorem Cx.bucketKey_eval (h0 : sg.x.links.mask ≠ 0) {env : Env} {G b : Nat} (hb : b < 16)
    (hi : 16 * G + b ≤ sg.x.links.mask)
    (h12 : env.regs .r12 = sg.x.linkCtrl - BitVec.ofNat 64 (512 * G))
    (h14 : ((env.regs .r14).setWidth 32).ctz.toNat = b) :
    bucketKey.eval env = linkBucket sg.x.linkCtrl (16 * G + b) + 8#64 + BitVec.ofInt 64 24 := by
  rw [bucketKey_eq]
  show BinOp.apply .sub .W64 (env.regs .r12)
    (BinOp.apply .shl .W32 (UnOp.apply .ctz .W32 (env.regs .r14)) (BitVec.ofNat 64 5)) = _
  rw [ctz32_apply, h14, ctzShl b hb, h12]
  simp only [BinOp.apply, low_W64, ext_W64]
  obtain ⟨-, he, -⟩ := C.tb L h0
  simp only [tblk] at he
  obtain ⟨ht, -⟩ := C.bkt_within L h0 hi
  have hc := sg.x.linkCtrl.isLt
  apply BitVec.eq_of_toNat_eq
  rw [show BitVec.ofInt 64 24 = BitVec.ofNat 64 24 from rfl, sub_sub_ofNat,
    toNat_add_of_lt (by rw [ht]; omega), ht, KeccakGkr.toNat_sub_of_le (by omega)]
  omega

/-- The bucket's `Vec`'s header in memory, at a state of the scan. -/
theorem Cx.vec_words (h0 : sg.x.links.mask ≠ 0) {v i : Nat} (hi : i ≤ sg.x.links.mask)
    (hf : (sg.x.links.ctrl i).toNat < 0x80)
    (T : Tail mF rt S σ (segD sg) m0 mp (preL sg ++ lvDone sg lvh v) st) :
    wordOf st.data.dmem (linkBucket sg.x.linkCtrl i + 8#64) 8 = (lvh i).cap.toNat ∧
      wordOf st.data.dmem (linkBucket sg.x.linkCtrl i + 8#64 + 8#64) 8 = (lvh i).ptr.toNat := by
  obtain ⟨ht, hw⟩ := C.bkt_within L h0 hi
  obtain ⟨hcap, hptr, -⟩ := L.vec i hi hf
  have hmem := (C.tb L h0).1
  have hn := C.tb_notin L h0 (lvh := lvh) v
  refine ⟨(T.wordOf_blk C.V C.P hmem hn (Within.shrink hw 8 (by omega))).trans hcap.2,
    (T.wordOf_blk C.V C.P hmem hn (Within.trans' hw (C.tb L h0).2.2 8 8 (by omega) (by omega))).trans hptr.2⟩
where
  Within.shrink {a b : BitVec 64} {n m : Nat} (h : Within a n b m) (l : Nat) (hl : l ≤ n) :
      Within a l b m := by
    unfold Within at h ⊢
    omega
  Within.trans' {a b : BitVec 64} {n m : Nat} (h : Within a n b m) (hnw : NoWrap b m) (o l : Nat)
      (hol : o + l ≤ n) (hl : 0 < l) : Within (a + BitVec.ofNat 64 o) l b m := by
    unfold Within at h ⊢
    unfold NoWrap at hnw
    rw [toNat_add_of_lt (by omega)]
    omega

end

end

end ProverX64V3Clmul.Execute.SegDrop
