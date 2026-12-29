module

public import ProverX64V3Clmul.Execute.ExecOnce.MemDrop.LinksAt
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.FrameDef
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Start

/-!
# `segments::run`'s part a2 (x86-64): the objects where the steps start

From the precondition at the start (`PCore`), for `unseen_is_empty` and the arguments' scan:

- `linkView`: the links' table in the headers `hm` as the scan reads it (`lview`), a full bucket's key with a link;
- `memL_of`, `linkL_of`: the pages (`MemL`) and the links' table (`LinkL`), its block or its static empty group;
- `noOwn_of`, `bdDone_of`: `unseen_is_empty` holds, so no key is an own cell and the middle frames are untouched.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Mem Cell WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg low bounds unseenIsEmpty touched cellRange firstIter)
open ProverAsm.Runtime.HashTable (RawTable ctrlEmpty)
open ProverX64V3Clmul.Hints (inRange_off0)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Execute.ExecOnce.MemDrop (lview shape_of block_eq tblk)
open ProverX64V3Clmul.Execute.WalkMem (MemFullAt MemHdrs)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred (PCore)

public section

variable [Host] {X : Px a2Fx} {u : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit} {hm : MemHdrs}
  {p : Prediction Arg} {n s : Nat} {q : BitVec 64}

omit [Host] in
/-- **The links' table as the scan reads it**: its shape, its items, the empty table's bytes, a full bucket's links. -/
theorem linkView {d : DataMem} {a : BitVec 64} {y : Mem GPow} (F : MemFullAt d a hm y) :
    hm.ctrl.toNat % 16 = 0 ∧ (lview hm.t).Shape ∧ hm.t.items = (lview hm.t).fullList.length ∧
      (hm.t.mask = 0 → ∀ j < 17, hm.t.ctrl j = ctrlEmpty) ∧
      ∀ i ≤ hm.t.mask, (hm.t.ctrl i).toNat < 0x80 → y.links (hm.t.key i) ≠ [] := by
  obtain ⟨g, hRT, hgm, hgi, hgc, -, -, mp, hrep, -⟩ := F.linksGen
  have hcnt : g.count none = (lview hm.t).fullList.length := by
    simp only [RawTable.count, RawTable.fullList, RawTable.Full, lview, hgm, hgc]
    congr 1
  refine ⟨hRT.align, shape_of (t := g) hgm.symm (fun j ↦ (hgc j).symm) hrep.shape, by rw [← hgi, hrep.items, hcnt],
    fun h0 j hj ↦ ?_, fun i hi hf ↦ ?_⟩
  · rw [← hgc]
    exact (hrep.empty (by rw [hgm]; exact h0)).2.2 j hj
  · obtain ⟨lp, hr, hl⟩ := F.mem.links.rep
    have hand : i &&& hm.t.mask = i := by
      obtain ⟨e, he⟩ := hrep.pow2
      rw [hgm] at he
      rw [show hm.t.mask = 2 ^ e - 1 by omega, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
    have h := hr.full i (by omega) hf
    rw [hand] at h
    rw [← hl, h]
    exact F.mem.links.nonempty i hi hf

omit [Host] in
/-- **A cell with links is a key of the table.** -/
theorem links_key {d : DataMem} {a : BitVec 64} {y : Mem GPow} (F : MemFullAt d a hm y) {k : Nat} (h : y.links k ≠ []) :
    ∃ i ≤ (lview hm.t).mask, (lview hm.t).Full i ∧ (lview hm.t).key i = k := by
  obtain ⟨lp, hr, hl⟩ := F.mem.links.rep
  cases hk : lp k with
  | none => exact absurd (by rw [← hl, hk]; rfl) h
  | some v =>
    obtain ⟨n, -, j, hj, hc, hkey, -⟩ := hr.reach k v hk
    have h1 : (hm.t.ctrl (hm.t.probeAt (ProverAsm.Model.Segments.foldHash k) n + j)).toNat < 0x80 := by
      rw [hc]
      exact ProverAsm.Model.Segments.RawTable.h2_lt k
    have h2 := (linkView F).2.1.ctrl_full (ProverAsm.Model.Segments.RawTable.probeAt_le hm.t (ProverAsm.Model.Segments.foldHash k) n) hj h1
    exact ⟨_, Nat.and_le_right, (congrArg UInt8.toNat h2).symm.trans_lt h1, hkey⟩

/-- **The objects' headers** where the steps start. -/
theorem memFull_of (hC : PCore X.c u es X.bl X.own X.tb X.σ0 X.d0) :
    ∃ hm : WalkMem.MemHdrs, (∀ b ∈ hm.blocks u.1, b ∈ X.bl) ∧ WalkMem.MemFullAt X.d0 X.c.ma hm u.1 := by
  obtain ⟨hm, hs1, ent, hc1, pcs, rh, hk, hM, -, -, -, -, -, -, hbl, -⟩ := hC.going.objs.objs
  exact ⟨hm, fun b hb ↦ hbl ▸ List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ hb))), hM⟩

/-- **The pages where the steps start.** -/
theorem memL_of (F : MemFullAt X.d0 X.c.ma hm u.1) (hB : ∀ b ∈ hm.blocks u.1, b ∈ X.bl) : MemL X u.1 hm where
  pages := F.mem.pages
  used := F.mem.used
  usedLe := F.mem.usedLe
  ptIn := fun b hb ↦ hB b (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ hb)))))
  pgIn := fun i hi ↦ hB _ (by
    simp only [MemHdrs.blocks, List.mem_append]
    exact .inl (.inl (.inl (.inl (.inr (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))))))

/-- A static byte is outside the regions that the call writes. -/
theorem St.out {c : Ctx} {σ : RtState} {bl own : List Region} {tb : Option ProverX64V3Clmul.Hints.GPowHdr} {d : DataMem}
    (hso : Sofar c σ (bl ++ own) tb d) (h : St c σ bl tb d q) : Out c q := by
  rintro ⟨w, hw, hin⟩
  rcases (List.mem_cons.mp hw : w = (c.R - 8#64, 2456) ∨ w ∈ objRegions c) with rfl | hw
  · exact h.2.1 (hso.frame_stack hin)
  · exact h.2.2.1 ⟨w, List.mem_append_left _ hw, hin⟩

/-- **The links' table where the steps start.** -/
theorem linkL_of (hC : PCore X.c u es X.bl X.own X.tb X.σ0 X.d0) (hpre : Leave.EntryPre X.c) (hL : Layout X.c)
    (F : MemFullAt X.d0 X.c.ma hm u.1) (hB : ∀ b ∈ hm.blocks u.1, b ∈ X.bl) : LinkL X hm.ctrl (lview hm.t) := by
  have hl := F.mem.links
  obtain ⟨al, sh, it, em, -⟩ := linkView F
  have hadd : ∀ a b : Nat, X.c.ma + BitVec.ofNat 64 a + BitVec.ofNat 64 b = X.c.ma + BitVec.ofNat 64 (a + b) := fun a b ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨hl.hdr.ptr, ?_, al, sh, hl.hdr.ctrlBytes, fun i hi hf ↦ (hl.full i hi hf).1, fun h0 ↦ hB _ ?_, fun h0 ↦ ?_⟩
  · rw [← it]
    exact hadd 696 24 ▸ hl.hdr.items
  · have h0 : hm.t.mask ≠ 0 := h0
    have e : tabBlk 32 hm.ctrl hm.t.mask = tblk hm.ctrl hm.t.mask := by
      simp only [tabBlk, tblk]
      rw [show 32 * (hm.t.mask + 1) + hm.t.mask + 1 + 16 = 33 * (hm.t.mask + 1) + 16 by omega]
    show tabBlk 32 hm.ctrl hm.t.mask ∈ _
    rw [e]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (block_eq h0 ▸ List.mem_singleton_self _))))
  · have h0 : hm.t.mask = 0 := h0
    have hw : WordAt X.d0 (X.c.ma + 704#64) 8 0 := by
      have := hl.hdr.mask
      rw [h0] at this
      exact hadd 696 8 ▸ this
    have hP := hC.pre hpre hL
    refine ⟨?_, (hP.empty.1 _ hl.hdr.ptr hw).1, fun i hi ↦ ?_⟩
    · refine List.filter_eq_nil_iff.mpr fun j hj ↦ ?_
      have hj : j < hm.t.mask + 1 := List.mem_range.mp hj
      obtain rfl : j = 0 := by omega
      show ¬ decide ((hm.t.ctrl 0).toNat < 0x80) = true
      rw [em h0 0 (by decide)]
      decide
    · have hs := group_static hC.sofar hP hl.hdr.ptr hw (inRange_off0 hi)
      exact ⟨⟨hs.1, hs.2.1⟩, St.out hC.sofar hs⟩

omit [Host] in
/-- The last bound. -/
theorem bounds_last (hs : 0 < s) (hn : 6 ≤ n) : (bounds n s).getLastD 0 = n - 1 := by
  unfold bounds
  rw [List.range_succ, List.map_append, List.map_singleton, List.getLastD_concat]
  show 5 + s * (n - 1 - 5) / s = n - 1
  rw [Nat.mul_div_cancel_left _ hs]
  omega

omit [Host] in
/-- The first bound. -/
theorem bounds_head : (bounds n s).headD 0 = 5 := by
  unfold bounds
  rw [List.range_succ_eq_map, List.map_cons]
  show 5 + 0 * (n - 1 - 5) / s = 5
  rw [Nat.zero_mul, Nat.zero_div]

omit [Host] in
/-- **No key is an own cell**, when the model's `unseen_is_empty` holds. -/
theorem noOwn_of {d : DataMem} {a : BitVec 64} (F : MemFullAt d a hm u.1) (hs : 0 < s) (hn : 6 ≤ n)
    (h : unseenIsEmpty u p (bounds n s) = true) : NoOwn p n (lview hm.t) := fun i hi hf hO ↦ by
  unfold unseenIsEmpty at h
  rw [bounds_last hs hn, bounds_head] at h
  have h1 := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1 (hm.t.key i) (by
    have hO : OwnC p n (hm.t.key i) := hO
    unfold OwnC inR at hO
    unfold cellRange
    rw [List.mem_append, List.mem_range'_1, List.mem_range'_1]
    omega)
  exact (linkView F).2.2.2.2 i hi hf (List.isEmpty_iff.mp h1)

omit [Host] in
/-- **The model's `unseen_is_empty`**, when no key is an own cell and the middle frames are untouched. -/
theorem unseen_of {d : DataMem} {a : BitVec 64} (F : MemFullAt d a hm u.1) (hs : 0 < s) (hn : 6 ≤ n)
    (hno : NoOwn p n (lview hm.t)) (hbd : BdDone p u.1 n s s) : unseenIsEmpty u p (bounds n s) = true := by
  unfold unseenIsEmpty
  rw [bounds_last hs hn, bounds_head]
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr fun k hk ↦ ?_, List.all_eq_true.mpr fun k hk ↦
    List.all_eq_true.mpr fun c hc ↦ ?_⟩
  · refine List.isEmpty_iff.mpr (by_contra fun hl ↦ ?_)
    obtain ⟨i, hi, hf, rfl⟩ := links_key F hl
    refine hno i hi hf ?_
    unfold cellRange at hk
    rw [List.mem_append, List.mem_range'_1, List.mem_range'_1] at hk
    unfold OwnC inR
    omega
  · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hk
    have hlen : (bounds n s).length = s + 1 := by simp [bounds]
    have hjs : j + 1 < s := by
      have := (List.getElem?_eq_some_iff.mp hj).1
      rw [List.length_dropLast, List.length_drop, hlen] at this
      omega
    rw [List.dropLast_eq_take, List.getElem?_take_of_lt (by rw [List.length_drop, hlen]; omega), List.getElem?_drop] at hj
    unfold bounds at hj
    rw [List.getElem?_map, List.getElem?_range (by omega)] at hj
    have hk' : bd n s (1 + j) = k := Option.some.inj hj
    subst hk'
    have hc' := List.mem_range'_1.mp hc
    have := hbd (1 + j) (by omega) (by omega) c hc'.1 (by omega)
    simpa using this

omit [Host] in
/-- **The middle frames are untouched**, when the model's `unseen_is_empty` holds. -/
theorem bdDone_of (h : unseenIsEmpty u p (bounds n s) = true) : BdDone p u.1 n s s := fun j h1 h2 c hc hc' ↦ by
  unfold unseenIsEmpty at h
  have hm : bd n s j ∈ ((bounds n s).drop 1).dropLast := by
    refine List.mem_iff_getElem?.mpr ⟨j - 1, ?_⟩
    have hlen : (bounds n s).length = s + 1 := by simp [bounds]
    rw [List.dropLast_eq_take, List.getElem?_take_of_lt (by rw [List.length_drop, hlen]; omega), List.getElem?_drop,
      show 1 + (j - 1) = j by omega]
    unfold bounds
    rw [List.getElem?_map, List.getElem?_range (by omega)]
    rfl
  have h3 := List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 _ hm) c
    (List.mem_range'_1.mpr ⟨hc, by omega⟩)
  simpa using h3

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2
