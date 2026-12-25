module

public import ProverX64V3Clmul.Execute.ExecOnce.MemDrop.Spec
public import ProverX64V3Clmul.Execute.SegDrop.Blocks
public import ProverX64V3Clmul.Execute.SegWalk.HeldAgree

/-!
# `drop_glue::<Segment>` (x86-64): its blocks, a call's facts and environments

The drop runs in `Shim.Drop.Run`'s form with `drop_glue::<Mem>`'s frame `mF` (seven pushes, the last,
RAX's, the local where it keeps the links' `bucket_mask`). It gives back `segD sg`, in this order: the
seeds' and the overlay's tables, the links' `Vec<u32>`s in bucket order, the links' table, the events',
fixups' and pending counts' `Vec`s, the cache's table.

- `SF`: the header words the drop reads, and the links' table (`LF`);
- `Cx`: a call of the drop after its prologue; `Cx.wfT`, `Cx.mT`: its blocks' environment `TE`.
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

@[expose] public section

/-- The bytes of a `Segment` its drop reads. -/
abbrev segSz : Nat := 208

/-- The blocks given back before the links'. -/
abbrev preL (sg : SegHdrs) : List Region :=
  seedBlock sg.x ++ HashTable.block 48 sg.x.overCtrl sg.x.over.mask

/-- The `Vec`s' blocks given back after the links' table. -/
abbrev vecsL (sg : SegHdrs) : List Region :=
  sg.x.events.block 32 ++ sg.x.fixups.block 12 ++ sg.x.pending.block 8

/-- The blocks given back after the links' table. -/
abbrev postL (sg : SegHdrs) : List Region := vecsL sg ++ HashTable.block 16 sg.cx.ctrl sg.cx.t.mask

/-- **The blocks `drop_glue::<Segment>` gives back, in the order it frees them.** -/
def segD (sg : SegHdrs) : List Region :=
  preL sg ++ sg.lv ++ (HashTable.block 32 sg.x.linkCtrl sg.x.links.mask ++ postL sg)

/-- The links' `Vec`s' blocks of the first `v` full buckets. -/
def lvDone (sg : SegHdrs) (lvh : Nat → VecHdr) (v : Nat) : List Region :=
  ((lview sg.x.links).fullList.take v).flatMap (lb lvh)

/-- **The links' table as the drop reads it**, its `Vec`s' headers `lvh`: the control bytes'
pointer, the mask and the items at `152`, `160`, `176`; the control bytes, 16-aligned; its shape
and items; the empty table's bytes; the `Vec`s' blocks, one per full bucket, and their headers. -/
structure LF (sg : SegHdrs) (a : BitVec 64) (d : DataMem) (lvh : Nat → VecHdr) : Prop where
  ctrlW : WordAt d (a + BitVec.ofNat 64 152) 8 sg.x.linkCtrl.toNat
  maskW : WordAt d (a + BitVec.ofNat 64 160) 8 sg.x.links.mask
  itemsW : WordAt d (a + BitVec.ofNat 64 176) 8 sg.x.links.items
  align : sg.x.linkCtrl.toNat % 16 = 0
  bytes : sg.x.links.mask ≠ 0 → ∀ j < sg.x.links.mask + 16, d.get? (sg.x.linkCtrl + BitVec.ofNat 64 j) = some (sg.x.links.ctrl j)
  shape : (lview sg.x.links).Shape
  items : sg.x.links.items = (lview sg.x.links).fullList.length
  empty : sg.x.links.mask = 0 → ∀ j < 17, sg.x.links.ctrl j = HashTable.ctrlEmpty
  lv : sg.lv = (lview sg.x.links).fullList.flatMap (lb lvh)
  vec : ∀ i ≤ sg.x.links.mask, (sg.x.links.ctrl i).toNat < 0x80 →
    VecHdrAt d (linkBucket sg.x.linkCtrl i + 8#64) (lvh i) (sg.x.links.val i).length

/-- **The segment at `a` as its drop reads it**: the seeds', the overlay's and the cache's tables' control
bytes and masks, the three `Vec`s, the links' table. -/
structure SF (sg : SegHdrs) (a : BitVec 64) (d : DataMem) : Prop where
  seedC : WordAt d (a + BitVec.ofNat 64 88) 8 sg.x.seedCtrl.toNat
  seedM : WordAt d (a + BitVec.ofNat 64 96) 8 sg.x.seeds.mask
  /-- An allocated table's bucket count is even (a power of two). -/
  seedOdd : sg.x.seeds.mask ≠ 0 → sg.x.seeds.mask % 2 = 1
  overC : WordAt d (a + BitVec.ofNat 64 120) 8 sg.x.overCtrl.toNat
  overM : WordAt d (a + BitVec.ofNat 64 128) 8 sg.x.over.mask
  links : ∃ lvh, LF sg a d lvh
  events : ∃ n, VecHdrAt d (a + BitVec.ofNat 64 0) sg.x.events n
  fixups : ∃ n, VecHdrAt d (a + BitVec.ofNat 64 24) sg.x.fixups n
  pending : ∃ n, VecHdrAt d (a + BitVec.ofNat 64 48) sg.x.pending n
  cacheC : WordAt d (a + BitVec.ofNat 64 192) 8 sg.cx.ctrl.toNat
  cacheM : WordAt d (a + BitVec.ofNat 64 200) 8 sg.cx.t.mask

/-- The environment of `tS`'s blocks: the frame, the segment, `free`'s GOT slot. -/
abbrev TE [Kraken.Labels] (m0 m : MachineData) (a : BitVec 64) (ret : BitVec 64 := 0) : Env :=
  ME m0 m [(a, segSz), got] ret

/-- **A call of the drop**, after its prologue (at `mp`): `Run`'s precondition, the prologue, every
block given back of positive size, the code placed, `free`'s contract with `Sf ≤ S` bytes of stack,
the segment at RDI (`SF`). -/
structure Cx [Host] (k : Nat) (rt : Runtime) (S Sf : Nat) (σ : RtState) (sg : SegHdrs)
    (m0 mp : MachineData) : Prop where
  V : Pre mF rt S σ [(reg m0 .rdi, segSz)] (segD sg) m0
  P : Pushed mF rt S σ m0 mp
  pos : ∀ b ∈ segD sg, 0 < b.2
  hp : Placed code k
  hdk : DfKept
  hfree : FreeSpec rt Sf
  hSf : Sf ≤ S
  full : SF sg (reg m0 .rdi) m0.dmem

end

public section

/-- The drop's blocks, the links' in the middle. -/
theorem segD_links (sg : SegHdrs) :
    segD sg = preL sg ++ sg.lv ++ (HashTable.block 32 sg.x.linkCtrl sg.x.links.mask ++ postL sg) := rfl

/-- One more full bucket's `Vec` given back. -/
theorem lvDone_succ {sg : SegHdrs} {lvh : Nat → VecHdr} {v i : Nat}
    (h : (lview sg.x.links).fullList[v]? = some i) : lvDone sg lvh (v + 1) = lvDone sg lvh v ++ lb lvh i := by
  obtain ⟨hv, he⟩ := List.getElem?_eq_some_iff.mp h
  unfold lvDone
  rw [take_succ_flatMap _ hv, he]

/-- All the full buckets' `Vec`s. -/
theorem lvDone_all {sg : SegHdrs} {lvh : Nat → VecHdr} {a : BitVec 64} {d : DataMem}
    (L : LF sg a d lvh) {v : Nat} (h : (lview sg.x.links).fullList.length ≤ v) : lvDone sg lvh v = sg.lv := by
  unfold lvDone
  rw [List.take_of_length_le h, L.lv]

/-- **The links' table where memory agrees** on the segment's bytes and on the drop's blocks. -/
theorem LF.agree {sg : SegHdrs} {a : BitVec 64} {d d' : DataMem} {lvh : Nat → VecHdr} (h : LF sg a d lvh)
    (ha : SegWalk.AgreeAt d d' a segSz)
    (hb : ∀ b ∈ segD sg, SegWalk.AgreeAt d d' b.1 b.2) : LF sg a d' lvh := by
  have ht := fun h0 : sg.x.links.mask ≠ 0 ↦ SegWalk.table_agree (size := 32) (ctrl := sg.x.linkCtrl)
    (mask := sg.x.links.mask) (ctrlB := sg.x.links.ctrl) (d := d) (d' := d')
    (fun _ ↦ by
      have := hb (tblk sg.x.linkCtrl sg.x.links.mask) (by rw [segD, block_eq h0]; simp)
      rw [show 32 * (sg.x.links.mask + 1) + sg.x.links.mask + 1 + 16 =
        33 * (sg.x.links.mask + 1) + 16 by omega]
      exact this) (fun h ↦ absurd h h0)
  refine ⟨SegWalk.wAgreeOff h.ctrlW ha (by decide), SegWalk.wAgreeOff h.maskW ha (by decide),
    SegWalk.wAgreeOff h.itemsW ha (by decide), h.align, fun h0 j hj ↦ ?_, h.shape, h.items, h.empty, h.lv,
    fun i hi hf ↦ ?_⟩
  · rw [(ht h0).1 j hj]
    exact h.bytes h0 j hj
  · have h0 : sg.x.links.mask ≠ 0 := fun h0 ↦ by
      have hi0 : i = 0 := by omega
      rw [hi0, h.empty h0 0 (by decide)] at hf
      exact absurd hf (by decide)
    exact SegWalk.VecHdrAt.agree (h.vec i hi hf) (((ht h0).2 i hi hf).sub (o := 8) (by decide))

/-- **The segment as its drop reads it, where memory agrees** on its bytes and on the drop's blocks. -/
theorem SF.agree {sg : SegHdrs} {a : BitVec 64} {d d' : DataMem} (h : SF sg a d)
    (ha : SegWalk.AgreeAt d d' a segSz) (hb : ∀ b ∈ segD sg, SegWalk.AgreeAt d d' b.1 b.2) :
    SF sg a d' where
  seedC := SegWalk.wAgreeOff h.seedC ha (by decide)
  seedM := SegWalk.wAgreeOff h.seedM ha (by decide)
  seedOdd := h.seedOdd
  overC := SegWalk.wAgreeOff h.overC ha (by decide)
  overM := SegWalk.wAgreeOff h.overM ha (by decide)
  links := let ⟨lvh, hl⟩ := h.links; ⟨lvh, hl.agree ha hb⟩
  events := let ⟨n, hv⟩ := h.events; ⟨n, SegWalk.VecHdrAt.agree hv (ha.sub (by decide))⟩
  fixups := let ⟨n, hv⟩ := h.fixups; ⟨n, SegWalk.VecHdrAt.agree hv (ha.sub (by decide))⟩
  pending := let ⟨n, hv⟩ := h.pending; ⟨n, SegWalk.VecHdrAt.agree hv (ha.sub (by decide))⟩
  cacheC := SegWalk.wAgreeOff h.cacheC ha (by decide)
  cacheM := SegWalk.wAgreeOff h.cacheM ha (by decide)

variable [Host] {k : Nat} {rt : Runtime} {S Sf : Nat} {σ : RtState} {sg : SegHdrs}
  {m0 mp : MachineData} {d : List Blk} {st : MachineState}

section
variable (C : Cx k rt S Sf σ sg m0 mp)
include C

/-- The segment's address. -/
abbrev Cx.a (_ : Cx k rt S Sf σ sg m0 mp) : BitVec 64 := reg m0 .rdi

theorem Cx.mem_obj : (C.a, segSz) ∈ [(reg m0 .rdi, segSz)] := List.mem_singleton_self _

theorem Cx.mnw : NoWrap C.a segSz := (C.V.obj _ C.mem_obj).2.1

/-- **A word of the segment** keeps its entry value along the run. -/
theorem Cx.mword {d : List Blk} {st : MachineState}
    (B : Tail mF rt S σ (segD sg) m0 mp d st) {off n : Nat} (h : off + n ≤ segSz)
    (hn : 0 < n) :
    wordOf st.data.dmem (C.a + BitVec.ofNat 64 off) n = wordOf m0.dmem (C.a + BitVec.ofNat 64 off) n :=
  B.wordOf_obj C.V C.P C.mem_obj (within_add C.mnw h hn)

/-- A load of the segment's word, in an environment whose region 1 is the segment. -/
theorem Cx.mload {d : List Blk} {st : MachineState}
    (B : Tail mF rt S σ (segD sg) m0 mp d st) {env : Env} (henv : env.mem0 = st.data.dmem)
    (hb : env.base 1 = C.a) {off : Nat} (h : off + 8 ≤ segSz) {v : Nat}
    (hw : WordAt m0.dmem (C.a + BitVec.ofNat 64 off) 8 v) : env.load 1 off 8 = BitVec.ofNat 64 v := by
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf, henv, hb, C.mword B h (by decide), hw.2]

/-- A block of the drop's, at the entry: live, mapped, not wrapping, positive. -/
theorem Cx.blk {b : Blk} (hb : b ∈ segD sg) :
    b ∈ σ.live ∧ Mapped m0.dmem b.1 b.2 ∧ NoWrap b.1 b.2 ∧ 0 < b.2 :=
  let h := C.V.blk hb; ⟨h.1, h.2.1, h.2.2, C.pos b hb⟩

/-- `free`'s GOT slot holds `free`'s address, at any state of the run. -/
theorem Cx.got_byte (T : Tail mF rt S σ (segD sg) m0 mp d st) {j : Nat} (hj : j < 8) :
    st.data.dmem.get? (gotAddr "free" + BitVec.ofNat 64 j) =
      some (Sym.byteOf (Kraken.label! "free").toBitVec j) := by
  rw [T.get_got C.V C.P hj]
  exact bytes_of_wordAt (C.V.pre.2.2.2.2.1.1 "free" (by decide)).1 j hj

theorem Cx.frmOk (T : Tail mF rt S σ (segD sg) m0 mp d st) :
    Mapped st.data.dmem (frm mF m0).1 (frm mF m0).2 ∧ NoWrap (frm mF m0).1 (frm mF m0).2 :=
  ⟨C.V.frm_mapped (T.kept C.P), C.V.frm_noWrap⟩

theorem Cx.memArea (T : Tail mF rt S σ (segD sg) m0 mp d st) :
    (Mapped st.data.dmem C.a segSz ∧ NoWrap C.a segSz) ∧
      Apart (frm mF m0).1 (frm mF m0).2 C.a segSz :=
  C.V.area_obj (T.kept C.P) C.mem_obj within_self (by decide)

theorem Cx.gotArea (T : Tail mF rt S σ (segD sg) m0 mp d st) :
    (Mapped st.data.dmem got.1 got.2 ∧ NoWrap got.1 got.2) ∧
      Apart (frm mF m0).1 (frm mF m0).2 got.1 got.2 :=
  C.V.area_got (T.kept C.P)

theorem Cx.mem_got : Apart C.a segSz got.1 got.2 := C.V.apart_og C.mem_obj within_self (by decide)

/-- **`tS`'s environment** (the frame, the segment, `free`'s GOT slot) is well formed. -/
theorem Cx.wfT (T : Tail mF rt S σ (segD sg) m0 mp d st) (ret : BitVec 64) :
    (TE m0 st.data C.a ret).WF := by
  have hf := C.frmOk T
  have ha := C.memArea T
  have hg := C.gotArea T
  refine wf_of_list (fun x hx ↦ ?_) ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [hf, ha.1, hg.1]
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
    exact ⟨⟨ha.2, hg.2⟩, C.mem_got⟩

/-- **`tS` matches** a state of the run whose RBX holds the segment. -/
theorem Cx.mT (T : Tail mF rt S σ (segD sg) m0 mp d st) (hb : st.data.regs.get64 .rbx = C.a)
    (ret : BitVec 64) : Match (TE m0 st.data C.a ret) tS st.data := by
  have h0 : Match (TE m0 st.data C.a ret) (init [72, 208, 8] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)] [] []
      [(.label "free@GOTPCREL", 2, 0)]) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
      ⟨T.rsp.trans (eval_ptr8 _ _ _ _).symm, hb.trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial
      ⟨(BitVec.add_zero _).symm, trivial⟩
  exact h0.withKnownBytes fun j hj ↦ by
      simp only [Env.ofMachine_mem0, Env.base_ofMachine_eq, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.map_some, Option.getD_some, Nat.zero_add, Sym.eval]
      exact C.got_byte T hj

/-- A word of the segment loaded in `tS`'s environment. -/
theorem Cx.tload (T : Tail mF rt S σ (segD sg) m0 mp d st) (ret : BitVec 64) {off : Nat}
    (h : off + 8 ≤ segSz) {v : Nat} (hw : WordAt m0.dmem (C.a + BitVec.ofNat 64 off) 8 v) :
    (TE m0 st.data C.a ret).load 1 off 8 = BitVec.ofNat 64 v :=
  C.mload T rfl rfl h hw

end

end

end ProverX64V3Clmul.Execute.SegDrop
