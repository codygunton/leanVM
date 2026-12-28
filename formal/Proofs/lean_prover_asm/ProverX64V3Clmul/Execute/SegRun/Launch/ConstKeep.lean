module

public import ProverX64V3Clmul.Execute.SegRun.Launch.Keep

/-!
# `segments::run`'s segments' dispatch (x86-64): the constant data and the pages at `Launch`

- `constRead_ro`: the constant data that the environment reads (`ConstRead`) is read-only, so in no block of the call (`Sofar.lv_not_constRead`), safe
  (`ConstRead.safe`) and none of `TABLE`'s memory (`ConstRead.notTable`);
- `ObjsHeld.pages_in`, `worker_in`: the pages are blocks of the objects', and the segments write the outputs' block and the pages.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState Mem Cell)
open ProverAsm.Model.Hints (GPow babyTable)
open ProverAsm.Model.Segments (Prediction Arg segmentCount)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (AgreeAt AgreeAt.of_inRange)
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Execute.SegRun.Args (argsConsts emptyTableLabel)
open ProverX64V3Clmul.Execute.SegRun (WorkerW Slots OwnCells slot outBytes cellAddr cellBytes
  pageCells CellAt PredAt ArgsAt SegRan SegRanFix cellsApart_of_pages)
open ProverAsm.Commit.X64 (InRange.exists)

public section

/-! ## The constant data -/

section
variable [Host] {c : Ctx} {σ σ' : RtState} {lv : List Region} {tb tb' : Option GPowHdr}
  {d d' : DataMem}

/-- **The constant data is read-only** (`RoByte`): the plan's shared reads and the image's regions. -/
theorem constRead_ro {p : BitVec 64} (hp : ConstRead c p) : RoByte c p := by
  rcases hp with hp | ⟨r, hr, hin⟩ | (⟨l, hl, hin⟩ | hin | hin) | hin | ⟨r, hr, hin⟩ | ⟨q, hq, hin⟩ | hp
  · exact .inr (.inl hp)
  · exact .inl ⟨r, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ hr))), hin⟩
  · exact .inl ⟨(addrOf l, 16), List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem hl))))), hin⟩
  · exact .inl ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)))), hin⟩
  · exact .inl ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))))), hin⟩
  · exact .inl ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _
        List.mem_cons_self))))), hin⟩
  · exact .inl ⟨r, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr)), hin⟩
  · exact .inl ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨q, hq, rfl⟩)), hin⟩
  · rcases hp with hin | ⟨q, hq, hin⟩
    · exact .inl ⟨(addrOf emptyTableLabel, 32), List.mem_append_right _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))), hin⟩
    · rw [argsConsts_len q hq] at hin
      exact .inl ⟨(addrOf q.1, 16), List.mem_append_right _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨q, hq, rfl⟩)))), hin⟩

/-- **A block of the call holds no byte of the constant data.** -/
theorem Sofar.lv_not_constRead (h : Sofar c σ lv tb d) {b : Region} (hb : b ∈ lv) {p : BitVec 64}
    (hp : ConstRead c p) : ¬ InRange b.1 b.2 p := fun hin ↦
  (h.ro_quiet (constRead_ro hp)).2.2.2 (.inr ⟨b, List.mem_append_right _ hb, hin⟩)

end

section
variable [Kraken.Labels] {σ : RtState} {d : DataMem} {tb : Option GPowHdr}

/-- **A byte of a region off `TABLE`** is none of `TABLE`'s memory. -/
theorem OffTable.notMem {rs : List Region} (h : OffTable tb rs) (ht : DlogTableAt σ d tb)
    {r : Region} (hr : r ∈ rs) (hn : NoWrap r.1 r.2) {q : BitVec 64} (hq : InRange r.1 r.2 q) :
    ¬ TableMem tb q := by
  rintro (h1 | ⟨g, rfl, b, hb, h1⟩)
  · exact not_inRange_both (h r hr).1 hn ht.2.1 hq h1
  · exact not_inRange_both ((h r hr).2 g rfl b hb) hn ((tableBlocks_live ht) b hb).2.2 hq h1

end

/-! ## The pages -/

section
variable [Host] {c : Ctx} {yp : WalkState GPow} {p : Prediction Arg} {n : Nat} {ob : BitVec 64}
  {pg : Nat → BitVec 64} {es : List ProverAsm.Model.Trace.Emit} {bl : List Region} {σ : RtState} {tb : Option GPowHdr} {d : DataMem}

/-- **The constant data is safe.** -/
theorem ConstRead.safe {lv : List Region} (hL : Layout c) (hso : Sofar c σ lv tb d)
    (henv : RunEnv c σ tb d) (hargs : ArgsEnv c σ d) {q : BitVec 64} (hq : ConstRead c q) :
    Safe c σ d q := by
  rcases hq with hq | hq | hq | hq | hq | hq | hq
  · exact RunFoot.safe hL hso henv (.inl hq)
  · exact RunFoot.safe hL hso henv (.inr (.inr (.inr (.inl hq))))
  · exact RunFoot.safe hL hso henv (.inr (.inr (.inr (.inr (.inl hq)))))
  · exact RunFoot.safe hL hso henv (.inr (.inr (.inr (.inr (.inr (.inl hq))))))
  · exact RunFoot.safe hL hso henv (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq)))))))
  · exact RunFoot.safe hL hso henv (.inr (.inr (.inr (.inr (.inr (.inr (.inr hq)))))))
  · exact ArgsFoot.safe hargs hq

/-- **The constant data is none of `TABLE`'s memory** (`hro`: the constant pools and
`Prediction::args`' data, `MergeKeep.roTable`). -/
theorem ConstRead.notTable (henv : RunEnv c σ tb d)
    (hro : ∀ q, (∃ r ∈ runRoData, InRange (addrOf r.1) r.2.length q) ∨ ArgsFoot q →
      ¬ TableMem tb q) {q : BitVec 64} (hq : ConstRead c q) : ¬ TableMem tb q := by
  have ht := henv.table.1
  have mem : ∀ l ∈ lookupLabels, (addrOf l, 16) ∈ constRegs := fun l hl ↦
    List.mem_append_left _ (List.mem_map_of_mem hl)
  rcases hq with hq | ⟨r, hr, hq⟩ | (⟨l, hl, hq⟩ | hq | hq) | hq | ⟨r, hr, hq⟩ | hq | hq
  · exact (henv.readsOk q hq).2.2.2
  · exact OffTable.notMem henv.roTable ht hr (henv.ro r hr).2.1 hq
  · exact OffTable.notMem henv.constsTable ht (mem l hl) (henv.consts.1.1 l hl).2.2.1 hq
  · exact OffTable.notMem henv.constsTable (r := (addrOf Field.Inv.frobLabel, 6144)) ht
      (List.mem_append_right _ List.mem_cons_self) henv.consts.1.2.2.1 hq
  · exact OffTable.notMem henv.constsTable (r := (errnoSlot, 8)) ht
      (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) henv.consts.1.2.1.2.1.2.1 hq
  · exact OffTable.notMem henv.constsTable (r := (addrOf vtableLabel + 32#64, 8)) ht
      (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)) henv.consts.2.2.1.1 hq
  · exact OffTable.notMem henv.errConsts.2 ht hr (henv.errConsts.1.2 r hr).1 hq
  · exact hro q (.inl hq)
  · exact hro q (.inr hq)

/-- **The pages are the ones `pg` names.** -/
theorem pg_eq {hm : MemHdrs} {x : Mem GPow} (hM : MemFullAt d c.ma hm x)
    (hpg : PgIs c d x.pages pg) : ∀ i < x.pages, pg i = hm.pg i := fun i hi ↦
  BitVec.eq_of_toNat_eq ((hpg hm.pt.ptr hM.mem.pages.hdr.2 i hi).2.symm.trans
    (hM.mem.pages.ptr i hi).2)

omit [Host] in
theorem pageRegs_congr {pg pg' : Nat → BitVec 64} {m : Nat} (h : ∀ i < m, pg i = pg' i) :
    pageRegs pg m = pageRegs pg' m := by
  unfold pageRegs
  exact List.map_congr_left fun i hi ↦ by rw [h i (List.mem_range.mp hi)]

omit [Host] in
/-- A cell's address in pages that agree. -/
theorem cellAddr_congr {pg pg' : Nat → BitVec 64} {m k : Nat} (h : ∀ i < m, pg i = pg' i)
    (hk : k < pageCells * m) : cellAddr pg k = cellAddr pg' k := by
  unfold SegRun.cellAddr
  rw [h _ (by rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact hk)]

/-- **The streams' names** (`WorkerPre.names`) in the objects held, for the streams' `Vec` at the `Run`. -/
theorem ObjsHeld.names (h : ObjsHeld c σ tb d yp es bl) : ∀ (hs : VecHdr) (len : Nat), VecHdrAt d c.ra hs len → ∀ i < yp.2.1.streams.size,
    SegWalk.StreamNameIn c.K.reads d (hs.ptr + BitVec.ofNat 64 (40 * i)) := by
  obtain ⟨_, hs', _, _, _, _, _, -, hR, hE, -⟩ := h
  intro hs len hv i hi
  obtain rfl := SegWalk.vecHdr_unique hv hR.streams
  exact (hE i hi).2

/-- **The pages are blocks of the objects'.** -/
theorem ObjsHeld.pages_in (h : ObjsHeld c σ tb d yp es bl) (hpg : PgIs c d yp.1.pages pg) :
    ∀ q ∈ pageRegs pg yp.1.pages, q ∈ bl := by
  obtain ⟨hm, hs, ent, hc, pcs, rh, hk, hM, -, -, -, -, -, -, hbl, -⟩ := h
  intro q hq
  rw [pageRegs_congr (m := yp.1.pages) (pg' := hm.pg) (pg_eq (x := gless yp.1) hM.full hpg)] at hq
  have : q ∈ hm.blocks (gless yp.1) :=
    (hm.blocks_perm (gless yp.1)).mem_iff.mpr (List.mem_append_left _ hq)
  rw [hbl]
  simp [this]

/-- **What the segments write** is the outputs' block or a page's, `pg`'s pages not wrapping. -/
theorem worker_in {m : Nat} (hnw : ∀ i < m, NoWrap (pg i) pageBytes) {q : BitVec 64}
    (h : WorkerW yp p (Pass.bs n c.threads) ob 0 (segmentCount n c.threads) pg m q) :
    InRange (outBlock c n ob).1 (outBlock c n ob).2 q ∨ InRegions (pageRegs pg m) q := by
  rcases h with ⟨j, -, hj, hin⟩ | ⟨j, -, -, k, hk, -, hin⟩
  · left
    obtain ⟨i, hi, rfl⟩ := InRange.exists hin
    have hle : outBytes * (j + 1) ≤ outBytes * segmentCount n c.threads :=
      Nat.mul_le_mul_left _ hj
    rw [Nat.mul_add, Nat.mul_one] at hle
    unfold SegRun.slot
    exact inRange_off (show outBytes * j + i < outBytes * segmentCount n c.threads by omega)
  · refine .inr ⟨_, page_mem hk, cell_in_page (hnw _ ?_) hin⟩
    rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]
    exact hk

omit [Host] in
/-- Segment `j` owns the cells the model says (`Prediction.Owns`). -/
theorem segOwn_iff {s : WalkState GPow} {bs : List Nat} {j k : Nat} :
    SegRun.segOwn (SegRun.seg0 s p bs j) k = true ↔
      p.Owns (bs.getD j 0) (bs.getD (j + 1) 0) k := by
  simp only [SegRun.segOwn, SegRun.seg0, ProverAsm.Model.Segments.segInit,
    ProverAsm.Model.Segments.inRange, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq,
    Prediction.Owns]

variable {own : List Region}

/-- **A cell of the pages** holds `yp`'s. -/
theorem LaunchKeep.cellAt (hK : LaunchKeep c yp p n ob pg es bl own σ tb d) {k : Nat} (hk : k < pageCells * yp.1.pages) : CellAt d (cellAddr pg k) (yp.1.cells k) := by
  obtain ⟨hm, -, -, -, -, -, -, hM, -, -, -, -, -, -, -, -⟩ := hK.objs
  rw [cellAddr_congr (pg_eq (x := gless yp.1) hM.full hK.pages) hk]
  exact hM.full.mem.pages.cell k hk

/-- A cell of the pages lies in a block of the objects'. -/
theorem LaunchKeep.cell_in (hK : LaunchKeep c yp p n ob pg es bl own σ tb d) {k : Nat}
    (hk : k < pageCells * yp.1.pages) {q : BitVec 64} (hq : InRange (cellAddr pg k) 32 q) :
    InRegions (bl ++ own) q := by
  have hy := hK.objs.pages_in hK.pages _ (page_mem (pg := pg) hk)
  exact ⟨_, List.mem_append_left _ hy, cell_in_page
    (hK.keep.disj.1 _ (List.mem_append_left _ hy)) hq⟩

end

/-! ## The read-only bytes of the entry -/

section
variable [Host] {c : Ctx} {σ : RtState} {lv : List Region} {tb : Option GPowHdr} {d d' : DataMem} {q : BitVec 64}

omit [Host] in
/-- **A read-only byte of the entry at a cut** (`Sofar`): data memory at the entry, off the call's stack, none of the runtime's, of what the run or a dispatch
writes or of a live block, and off `TABLE`'s memory at the cut: it holds what it held, the runtime has not taken it and no live block holds it. -/
theorem ro_of_sofar [Kraken.Labels] {c : Ctx} (so : Sofar c σ lv tb d)
    (key : (c.m0.dmem.get? q).isSome ∧ ¬ scratchRet c.m0 (c.S + segRunFrame) q ∧ ¬ c.σ0.own q ∧ ¬ WalkMem.WalkW c.m0 c.bl0 q ∧ ¬ c.E.writes c.m0 q ∧
      ∀ b ∈ c.σ0.live, ¬ InRange b.1 b.2 q) (htm : ¬ TableMem tb q) :
    d.get? q = c.m0.dmem.get? q ∧ ¬ σ.own q ∧ ¬ InRegions σ.live q := by
  obtain ⟨hm, hs, ho, hw, he, hlv0⟩ := key
  have src : ¬ (c.σ0.own q ∨ (c.m0.dmem.get? q).isNone ∨ InRegions c.bl0 q) := by
    rintro (h | h | ⟨b, hb, hin⟩)
    · exact ho h
    · exact isSome_isNone hm h
    · exact hw ⟨b, List.mem_append_right _ hb, hin⟩
  refine ⟨so.same q ?_, fun h ↦ src (so.own q h), ?_⟩
  · rintro (h1 | h1 | (h1 | h1) | h1 | h1)
    · exact ho h1
    · exact hs (scratchRet_of_scratch h1)
    · exact hw h1
    · exact he h1
    · exact htm h1
    · exact isSome_isNone hm h1
  · rintro ⟨b, hb, hin⟩
    rcases so.swap.live b hb with h | h
    · exact hlv0 b h hin
    · obtain ⟨hi, e⟩ := eq_add_of_inRange hin
      exact src (e ▸ h _ hi)

omit [Host] in
/-- **The segment workers' jump tables stay** where memory agrees on their bytes. -/
theorem segJtAt_agree [Kraken.Labels] (h : SegRun.SegJtAt d) (hag : ∀ r ∈ SegRun.segJtRegions, ∀ p, InRange r.1 r.2 p → d'.get? p = d.get? p) :
    SegRun.SegJtAt d' := by
  intro t ht j hj
  obtain ⟨v, hw, hv⟩ := h t ht j hj
  have hr : (addrOf (SegRun.segJtLabel t), 4 * (SegRun.segJtTargets t).length) ∈ SegRun.segJtRegions := by
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;> simp [SegRun.segJtRegions]
  refine ⟨v, hw.of_agree fun i hi ↦ ?_, hv⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hag _ hr _ (inRange_off0 (by show 4 * j + i < 4 * _; omega))

end

end

end ProverX64V3Clmul.Execute.SegRun.Top
