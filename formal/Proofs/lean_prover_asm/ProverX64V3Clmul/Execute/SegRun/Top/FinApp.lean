module

public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Write
public import ProverX64V3Clmul.Execute.SegRun.Top.LinesOff
public import ProverX64V3Clmul.Pool.FinishCall.AppParts

/-!
# `RowSet::append`'s `RowSet` at `finish`'s call site (x86-64)

`AtFin.appRowSet`: at `AtFin`, the `RowSet` at `ra + 48` has the shape `AppRowSet` asks, for any
caller's values `A` whose words are the `RowSet`'s (`RsWords`). The `RowSet` is `ObjsHeld`'s
(`RowSetAt`: table `tb`'s `Rows` at `32 tb.idx`, `Tbl.H`), its blocks `rowSetBlocks` among the call's
blocks `bl`, so live (`Sofar`) and pairwise apart (`AtFin.objs`):

- `A`'s values are the `RowSet`'s by their words: the chunks' `Vec` the `Rows`' outer header, its
  length the chunks', the table's length the `Rows`' count, chunk `c`'s pointer its header's;
- `c0cap`, `c0le`: `RowsAt`; `cap63`: the chunks' buffer a live block (`LiveMapped`);
- `chunkNe`, `chunkInj`, `sfApart`: two blocks of `rowSetBlocks` at two places are apart, so do not
  start at one address (both of a byte or more, live).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg)
open ProverX64V3Clmul.Execute.WalkMem (RowsHdr RowsAt RowSetAt rowSetBlocks rowBytes)
open ProverX64V3Clmul.Pool.FinishCall (ASrc RsWords AppRowSet AppSfBlks)
open ProverX64V3Clmul.Trace.Append (Tbl centry chunksOf)
open ProverX64V3Clmul.Hints (GPowHdr)

@[expose] public section

/-- A table's `Rows` in the `RowSet`: at `32` times its index. -/
theorem tbl_H (tb : Tbl) : tb.H = 32 * tb.idx := by
  cases tb <;> rfl

theorem tbl_idx_lt (tb : Tbl) : tb.idx < 6 := by
  cases tb <;> decide

theorem tbl_idx_inj {tb t : Tbl} (h : tb ≠ t) : tb.idx ≠ t.idx := by
  cases tb <;> cases t <;> first | exact absurd rfl h | decide

/-- Two `Vec` headers with one capacity word and one pointer word are one. -/
private theorem hdr_eq {d : DataMem} {a : BitVec 64} {h h' : VecHdr}
    (c1 : WordAt d a 8 h.cap.toNat) (p1 : WordAt d (a + 8#64) 8 h.ptr.toNat)
    (c2 : WordAt d a 8 h'.cap.toNat) (p2 : WordAt d (a + 8#64) 8 h'.ptr.toNat) : h = h' := by
  obtain ⟨cc, pp⟩ := h
  obtain ⟨cc', pp'⟩ := h'
  have e1 : cc = cc' := BitVec.eq_of_toNat_eq (c1.2.symm.trans c2.2)
  have e2 : pp = pp' := BitVec.eq_of_toNat_eq (p1.2.symm.trans p2.2)
  rw [e1, e2]

/-- Two blocks of a byte or more apart do not start at one address. -/
theorem start_ne_of_apart {a b : BitVec 64} {n k : Nat} (h : Apart a n b k) (hn : 0 < n)
    (hk : 0 < k) : a ≠ b := by
  intro e
  subst e
  rcases h with h | h
  · exact Nat.not_le.2 (Nat.lt_add_of_pos_right hn) h
  · exact Nat.not_le.2 (Nat.lt_add_of_pos_right hk) h

section
variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState} {tb : Option GPowHdr}
  {st : MachineState}

/-- **The `RowSet`'s shape at `AtFin`** (`AppRowSet`) for caller's values whose words are the
`RowSet`'s (`RsWords`). -/
theorem AtFin.appRowSet (h : AtFin c s t yp p n es' bl own σ tb st) {A : ASrc}
    (hw : RsWords A st.data.dmem (c.ra + 48#64)) : AppRowSet A := by
  obtain ⟨_, _, _, _, _, -, -, -, -, hobj, -⟩ := h.model
  obtain ⟨_, _, _, _, _, rh, _, -, -, -, -, hrs, -, -, hbl, -⟩ := hobj
  have so := h.base.sofar
  -- the `RowSet`'s blocks: among `bl`, live, of a byte or more, pairwise apart
  have hRSbl : ∀ b ∈ rowSetBlocks rh, b ∈ bl := fun b hb ↦ by
    rw [hbl]
    exact List.mem_append_left _ (List.mem_append_right _ hb)
  have hlive : ∀ b ∈ rowSetBlocks rh, b ∈ σ.live := fun b hb ↦
    so.live_of_lv (List.mem_append_left _ (hRSbl b hb))
  have hpos : ∀ b ∈ rowSetBlocks rh, 0 < b.2 := fun b hb ↦
    (so.apart.2.2 b (hlive b hb)).2.2.2.2.1
  have hpRS : (rowSetBlocks rh).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 := by
    obtain ⟨-, hpw⟩ := h.objs.1
    obtain ⟨hp1, -, -⟩ := List.pairwise_append.1 hpw
    obtain ⟨-, hpbl, -⟩ := List.pairwise_append.1 hp1
    rw [hbl] at hpbl
    obtain ⟨hpx, -, -⟩ := List.pairwise_append.1 hpbl
    exact (List.pairwise_append.1 hpx).2.1
  obtain ⟨hpIn, hpX⟩ := List.pairwise_flatMap.1 hpRS
  -- table `tb`'s `Rows` and its rows' size: the `idx`th of `rh.zip rowBytes`
  have hlen : rh.length = 6 := hrs.1
  have hl : ∀ tb : Tbl, tb.idx < (rh.zip rowBytes).length := fun tb ↦ by
    rw [List.length_zip, hlen]
    cases tb <;> decide
  obtain ⟨Z, hZ⟩ : ∃ Z : Tbl → RowsHdr × Nat, ∀ tb, Z tb = (rh.zip rowBytes)[tb.idx]'(hl tb) :=
    ⟨fun tb ↦ (rh.zip rowBytes)[tb.idx]'(hl tb), fun _ ↦ rfl⟩
  have hZmem : ∀ tb, Z tb ∈ rh.zip rowBytes := fun tb ↦ by
    rw [hZ]
    exact List.getElem_mem _
  have hZrs : ∀ tb, ∀ b ∈ (Z tb).1.blocks (Z tb).2, b ∈ rowSetBlocks rh := fun tb b hb ↦
    List.mem_flatMap.2 ⟨Z tb, hZmem tb, hb⟩
  have hR : ∀ tb : Tbl, ∃ N, RowsAt st.data.dmem (c.ra + 48#64 + BitVec.ofNat 64 tb.H) (Z tb).1 N :=
    fun tb ↦ by
      rw [hZ, List.getElem_zip, tbl_H]
      exact hrs.2 tb.idx (by rw [hlen]; exact tbl_idx_lt tb)
  choose N hN using hR
  -- `A`'s values are the `RowSet`'s
  have eH : ∀ tb, A.hc0 tb = (Z tb).1.outer := fun tb ↦
    hdr_eq (hw.vec tb).1 (hw.vec tb).2 (hN tb).1.1 (hN tb).1.2.1
  have eC : ∀ tb, A.c0 tb = (Z tb).1.chunks.length := fun tb ↦
    (hw.clen tb).2.symm.trans (hN tb).1.2.2.1.2
  have eS : ∀ tb, A.start tb = N tb := fun tb ↦ by
    have ea : c.ra + 48#64 + BitVec.ofNat 64 (tb.H + 24) =
        c.ra + 48#64 + BitVec.ofNat 64 tb.H + 24#64 := by
      rw [BitVec.add_assoc (c.ra + 48#64) (BitVec.ofNat 64 tb.H) 24#64, ← BitVec.ofNat_add]
    have hl' := hw.len tb
    rw [ea] at hl'
    exact hl'.2.symm.trans (hN tb).2.1.2
  have eP : ∀ tb, ∀ i (hi : i < (Z tb).1.chunks.length), A.cp0 tb i = ((Z tb).1.chunks[i]).ptr :=
    fun tb i hi ↦ by
      have h1 := hw.ptrs tb i (by rw [eC]; exact hi)
      rw [eH] at h1
      exact BitVec.eq_of_toNat_eq (h1.2.symm.trans ((hN tb).2.2.2 i hi).2.2.1.2)
  -- the chunks' buffer and the chunks: blocks of `rowSetBlocks`
  have hOut0 : ∀ tb, (Z tb).1.outer.cap ≠ 0 →
      ((Z tb).1.outer.ptr, 24 * (Z tb).1.outer.cap.toNat) ∈ (Z tb).1.outer.block 24 := fun tb hc ↦ by
    simp [VecHdr.block, hc]
  have hOut : ∀ tb, (Z tb).1.outer.cap ≠ 0 →
      ((Z tb).1.outer.ptr, 24 * (Z tb).1.outer.cap.toNat) ∈ (Z tb).1.blocks (Z tb).2 := fun tb hc ↦
    List.mem_append_left _ (hOut0 tb hc)
  have hcap0 : ∀ tb, ∀ i (hi : i < (Z tb).1.chunks.length), (Z tb).1.chunks[i].cap ≠ 0 :=
    fun tb i hi h0 ↦ by
      have := ((hN tb).2.2.2 i hi).1
      rw [h0] at this
      simp at this
  have hBlk : ∀ tb, ∀ i (hi : i < (Z tb).1.chunks.length),
      ((Z tb).1.chunks[i].ptr, (Z tb).2 * (Z tb).1.chunks[i].cap.toNat) ∈
        (Z tb).1.chunks[i].block (Z tb).2 := fun tb i hi ↦ by
    simp [VecHdr.block, hcap0 tb i hi]
  have hChunk : ∀ tb, ∀ i (hi : i < (Z tb).1.chunks.length),
      ((Z tb).1.chunks[i].ptr, (Z tb).2 * (Z tb).1.chunks[i].cap.toNat) ∈
        (Z tb).1.chunks.flatMap (·.block (Z tb).2) := fun tb i hi ↦
    List.mem_flatMap.2 ⟨_, List.getElem_mem hi, hBlk tb i hi⟩
  have hChunkRS : ∀ tb, ∀ i (hi : i < (Z tb).1.chunks.length),
      ((Z tb).1.chunks[i].ptr, (Z tb).2 * (Z tb).1.chunks[i].cap.toNat) ∈ rowSetBlocks rh :=
    fun tb i hi ↦ hZrs tb _ (List.mem_append_right _ (hChunk tb i hi))
  -- `A.sfBlk tb`'s blocks start where a block of table `tb`'s does
  have hsf : ∀ tb, ∀ b ∈ A.sfBlk tb, ∃ y ∈ (Z tb).1.blocks (Z tb).2, y.1 = b.1 := fun tb b hb ↦ by
    rcases List.mem_append.1 hb with hb | hb
    · rw [eH] at hb
      exact ⟨b, List.mem_append_left _ hb, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb
      have hi' : i < (Z tb).1.chunks.length := by rw [← eC]; exact List.mem_range.1 hi
      exact ⟨_, List.mem_append_right _ (hChunk tb i hi'), (eP tb i hi').symm⟩
  refine ⟨fun tb ↦ ?_, fun tb ↦ ?_, fun tb ↦ ?_, fun tb i hi ↦ ?_, fun tb i i' hi hi' hne ↦ ?_,
    fun tb t hne b hb hb' ↦ ?_⟩
  · -- c0cap
    rw [eC, eH]
    exact (hN tb).1.2.2.2
  · -- cap63
    rw [eH]
    by_cases hc : (Z tb).1.outer.cap = 0
    · simp [hc]
    · exact (so.apart.2.2 _ (hlive _ (hZrs tb _ (hOut tb hc)))).2.2.2.1
  · -- c0le
    rw [eC, eS, (hN tb).2.2.1]
    show (N tb + 16384 - 1) / 16384 ≤ (N tb + 16383) / 16384
    exact Nat.le_of_eq (congrArg (· / 16384) (by omega : N tb + 16384 - 1 = N tb + 16383))
  · -- chunkNe
    have hi' : i < (Z tb).1.chunks.length := by rw [← eC]; exact hi
    intro he
    have hp : A.cp0 tb i = (A.hc0 tb).ptr := congrArg Prod.fst he
    rw [eP tb i hi', eH] at hp
    have hc : (Z tb).1.outer.cap ≠ 0 := fun h0 ↦ by
      have h2 : (Z tb).1.chunks.length ≤ 0 := by
        have := (hN tb).1.2.2.2
        rwa [h0] at this
      omega
    have hap := (List.pairwise_append.1 (hpIn _ (hZmem tb))).2.2 _ (hOut0 tb hc) _ (hChunk tb i hi')
    exact start_ne_of_apart hap (hpos _ (hZrs tb _ (hOut tb hc))) (hpos _ (hChunkRS tb i hi')) hp.symm
  · -- chunkInj
    have hj : i < (Z tb).1.chunks.length := by rw [← eC]; exact hi
    have hj' : i' < (Z tb).1.chunks.length := by rw [← eC]; exact hi'
    rw [eP tb i hj, eP tb i' hj']
    have hpC := (List.pairwise_flatMap.1 (List.pairwise_append.1 (hpIn _ (hZmem tb))).2.1).2
    have key : ∀ a b (ha : a < (Z tb).1.chunks.length) (hb : b < (Z tb).1.chunks.length), a < b →
        ((Z tb).1.chunks[a]).ptr ≠ ((Z tb).1.chunks[b]).ptr := fun a b ha hb hab ↦ by
      have hap := List.pairwise_iff_getElem.1 hpC a b ha hb hab _ (hBlk tb a ha) _ (hBlk tb b hb)
      exact start_ne_of_apart hap (hpos _ (hChunkRS tb a ha)) (hpos _ (hChunkRS tb b hb))
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact key i i' hj hj' hlt
    · exact fun e ↦ key i' i hj' hj hlt e.symm
  · -- sfApart
    obtain ⟨y, hy, ey⟩ := hsf tb b hb
    obtain ⟨z, hz, ez⟩ := hsf t b hb'
    have hne' := tbl_idx_inj hne
    have hcross : ∀ u v : Tbl, u.idx < v.idx → ∀ x ∈ (Z u).1.blocks (Z u).2,
        ∀ w ∈ (Z v).1.blocks (Z v).2, Apart x.1 x.2 w.1 w.2 := fun u v huv x hx w hw ↦ by
      rw [hZ] at hx hw
      exact List.pairwise_iff_getElem.1 hpX _ _ (hl u) (hl v) huv x hx w hw
    have hap : y.1 ≠ z.1 := by
      rcases Nat.lt_or_gt_of_ne hne' with hlt | hlt
      · exact start_ne_of_apart (hcross tb t hlt y hy z hz) (hpos _ (hZrs tb _ hy)) (hpos _ (hZrs t _ hz))
      · exact fun e ↦ start_ne_of_apart (hcross t tb hlt z hz y hy) (hpos _ (hZrs t _ hz))
          (hpos _ (hZrs tb _ hy)) e.symm
    exact hap (ey.trans ez.symm)


/-- **The `RowSet`'s blocks at `AtFin`**: for caller's values whose words are the `RowSet`'s, a
block of `A.sfBlk tb` is one of `rowSetBlocks` (its chunks' buffer the `Rows`' outer block, chunk
`c` its `c`th chunk's block, `tb.tab.cb` its rows' bytes times `2 ^ 14`), so one of `bl`, apart
from `steps`' block (`AtFin.objs`: `rowSetBlocks` and `steps`' block are two parts of `bl`). -/
theorem AtFin.sfBlk_sep (h : AtFin c s t yp p n es' bl own σ tb st) {A : ASrc}
    (hw : RsWords A st.data.dmem (c.ra + 48#64)) {h0 : VecHdr} {len0 : Nat}
    (hhdr : VecHdrAt st.data.dmem c.la h0 len0) :
    ∀ tb' : Tbl, ∀ b ∈ A.sfBlk tb', b ∈ bl ∧ ∀ x ∈ h0.block 200, Apart b.1 b.2 x.1 x.2 := by
  obtain ⟨_, _, _, _, _, -, -, -, -, hobj, -⟩ := h.model
  obtain ⟨_, _, _, _, _, rh, hk, -, -, -, -, hrs, hv, -, hbl, -⟩ := hobj
  have e0 : h0 = hk := hdr_eq hhdr.1 hhdr.2.1 hv.1 hv.2.1
  obtain ⟨-, hpw⟩ := h.objs.1
  obtain ⟨hp1, -, -⟩ := List.pairwise_append.1 hpw
  obtain ⟨-, hpbl, -⟩ := List.pairwise_append.1 hp1
  rw [hbl] at hpbl
  obtain ⟨-, -, hxK⟩ := List.pairwise_append.1 hpbl
  have hRS : ∀ b ∈ rowSetBlocks rh, b ∈ bl ∧ ∀ x ∈ h0.block 200, Apart b.1 b.2 x.1 x.2 :=
    fun b hb ↦ ⟨by rw [hbl]; exact List.mem_append_left _ (List.mem_append_right _ hb),
      fun x hx ↦ hxK b (List.mem_append_right _ hb) x (by rw [e0] at hx; exact hx)⟩
  have hlen : rh.length = 6 := hrs.1
  have hl : ∀ tb : Tbl, tb.idx < (rh.zip rowBytes).length := fun tb ↦ by
    rw [List.length_zip, hlen]
    cases tb <;> decide
  obtain ⟨Z, hZ⟩ : ∃ Z : Tbl → RowsHdr × Nat, ∀ tb, Z tb = (rh.zip rowBytes)[tb.idx]'(hl tb) :=
    ⟨fun tb ↦ (rh.zip rowBytes)[tb.idx]'(hl tb), fun _ ↦ rfl⟩
  have hZmem : ∀ tb, Z tb ∈ rh.zip rowBytes := fun tb ↦ by
    rw [hZ]
    exact List.getElem_mem _
  have hZrs : ∀ tb, ∀ b ∈ (Z tb).1.blocks (Z tb).2, b ∈ rowSetBlocks rh := fun tb b hb ↦
    List.mem_flatMap.2 ⟨Z tb, hZmem tb, hb⟩
  have hR : ∀ tb : Tbl, ∃ N, RowsAt st.data.dmem (c.ra + 48#64 + BitVec.ofNat 64 tb.H) (Z tb).1 N :=
    fun tb ↦ by
      rw [hZ, List.getElem_zip, tbl_H]
      exact hrs.2 tb.idx (by rw [hlen]; exact tbl_idx_lt tb)
  choose N hN using hR
  have eH : ∀ tb, A.hc0 tb = (Z tb).1.outer := fun tb ↦
    hdr_eq (hw.vec tb).1 (hw.vec tb).2 (hN tb).1.1 (hN tb).1.2.1
  have eC : ∀ tb, A.c0 tb = (Z tb).1.chunks.length := fun tb ↦
    (hw.clen tb).2.symm.trans (hN tb).1.2.2.1.2
  have eP : ∀ tb, ∀ i (hi : i < (Z tb).1.chunks.length), A.cp0 tb i = ((Z tb).1.chunks[i]).ptr :=
    fun tb i hi ↦ by
      have h1 := hw.ptrs tb i (by rw [eC]; exact hi)
      rw [eH] at h1
      exact BitVec.eq_of_toNat_eq (h1.2.symm.trans ((hN tb).2.2.2 i hi).2.2.1.2)
  have hcap0 : ∀ tb, ∀ i (hi : i < (Z tb).1.chunks.length), (Z tb).1.chunks[i].cap ≠ 0 :=
    fun tb i hi h0 ↦ by
      have := ((hN tb).2.2.2 i hi).1
      rw [h0] at this
      simp at this
  have hChunk : ∀ tb, ∀ i (hi : i < (Z tb).1.chunks.length),
      ((Z tb).1.chunks[i].ptr, (Z tb).2 * (Z tb).1.chunks[i].cap.toNat) ∈
        (Z tb).1.chunks.flatMap (·.block (Z tb).2) := fun tb i hi ↦
    List.mem_flatMap.2 ⟨_, List.getElem_mem hi, by simp [VecHdr.block, hcap0 tb i hi]⟩
  have hcb : ∀ tb, tb.tab.cb = (Z tb).2 * 16384 := fun tb ↦ by
    rw [hZ, List.getElem_zip]
    cases tb <;> rfl
  intro tb' b hb
  apply hRS
  rcases List.mem_append.1 hb with hb | hb
  · rw [eH] at hb
    exact hZrs tb' _ (List.mem_append_left _ hb)
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb
    have hi' : i < (Z tb').1.chunks.length := by rw [← eC]; exact List.mem_range.1 hi
    have e : (A.cp0 tb' i, tb'.tab.cb) =
        ((Z tb').1.chunks[i].ptr, (Z tb').2 * (Z tb').1.chunks[i].cap.toNat) := by
      rw [eP tb' i hi', hcb, ((hN tb').2.2.2 i hi').1]
    rw [e]
    exact hZrs tb' _ (List.mem_append_right _ (hChunk tb' i hi'))

/-- **The `RowSet`'s blocks at `AtFin`** (`AppSfBlks`): each of `bl` (`AtFin.sfBlk_sep`), so live
and of a byte or more (`Sofar`), none of `steps`' block (apart from it), in no line
(`LinesOffLv.not_inRange`). -/
theorem AtFin.appSfBlks (h : AtFin c s t yp p n es' bl own σ tb st) {A : ASrc}
    (hw : RsWords A st.data.dmem (c.ra + 48#64)) {h0 : VecHdr} {len0 : Nat}
    (hhdr : VecHdrAt st.data.dmem c.la h0 len0) {lines : Nat → BitVec 64 × Nat}
    (hlive : ∀ i < c.threads, 0 < (lines i).2 → lineBlock (lines i) ∈ σ.live)
    (hlo : LinesOffLv c.threads lines (bl ++ own)) : AppSfBlks A σ h0 c.threads lines := by
  have so := h.base.sofar
  have key : ∀ b ∈ A.sfBlks, b ∈ bl ∧ ∀ x ∈ h0.block 200, Apart b.1 b.2 x.1 x.2 := fun b hb ↦ by
    obtain ⟨tb', -, hb⟩ := List.mem_flatMap.1 hb
    exact h.sfBlk_sep hw hhdr tb' b hb
  have hlv : ∀ b ∈ A.sfBlks, b ∈ bl ++ own := fun b hb ↦ List.mem_append_left _ (key b hb).1
  have hL : ∀ b ∈ A.sfBlks, b ∈ σ.live := fun b hb ↦ so.live_of_lv (hlv b hb)
  have hP : ∀ b ∈ A.sfBlks, 0 < b.2 := fun b hb ↦ (so.apart.2.2 b (hL b hb)).2.2.2.2.1
  refine ⟨fun b hb ↦ ⟨hL b hb, hP b hb⟩, fun b hb hs ↦ ?_, fun b hb i hi q hq ↦
    hlo.not_inRange so.apart (fun x hx ↦ so.live_of_lv hx) hlive (hlv b hb) hi hq⟩
  exact start_ne_of_apart ((key b hb).2 b hs) (hP b hb) (hP b hb) rfl

/-- **The `RowSet`'s 192 bytes at `ra + 48` do not wrap**: inside the run's 288 at `ra`
(`AtFin.objs`). -/
theorem AtFin.rowsNw (h : AtFin c s t yp p n es' bl own σ tb st) : NoWrap (c.ra + 48#64) 192 := by
  have hra : NoWrap c.ra runBytes := h.objs.1.1 _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  have h288 : c.ra.toNat + 288 ≤ 2 ^ 64 := hra
  have h48 : c.ra.toNat + 48 < 2 ^ 64 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) h288
  show (c.ra + 48#64).toNat + 192 ≤ 2 ^ 64
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left 48 _) h48), Nat.mod_eq_of_lt h48]
  refine Nat.le_trans ?_ h288
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left (by decide) _

end

end

end ProverX64V3Clmul.Execute.SegRun.Top
