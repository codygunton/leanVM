module

public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.WorkerStay

/-!
# `segments::run`'s dispatch (x86-64): `WorkerPre`'s read-only data and shared reads

From the launch's facts (`LIn`), the bytes left unchanged (`ChOff`) and the worker's entry
(`AtWorker`), the parts of `WorkerPre` about read-only data (`AtWorker.hints` to
`AtWorker.jt`), about the plan and the g-power table (`AtWorker.shared`, `AtWorker.sites`), about
`TABLE` (`AtWorker.tableOk`), and about what the segments' walks touch (`LIn.touch_lv`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Prep

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr VecHdrAt BlocksLive)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg segmentCount)
open ProverX64V3Clmul.Hints (GPowHdr TableMem DlogTableAt OffTable ConstArea HintsConsts VtableAt
  VtableOffStack ConstsOffTable TableOffStack TableBlocksOffStack lookupLabels vtableLabel errnoSlot
  ConstByte dlog_unique inRange_off0)
open ProverX64V3Clmul.Execute.ExecOnce (SegRunPre segRunRoRegions segRunImageRegions
  segRunRoRegions_of_segJt)
open ProverX64V3Clmul.Execute.SegRun (workerFrame walkConsts keccakRoRegions segJtRegions SegJtAt
  cellBytes pageCells WorkerT)
open ProverX64V3Clmul.Execute.SegRun.Args (argsConsts emptyGroupLabel)
open ProverX64V3Clmul.Execute.SegWalk (segPoolRegions segConsts walkRo)
open ProverX64V3Clmul.Execute.SegWalk.Kit (Agree workerKit SharedAt gBlocksOf)
open ProverX64V3Clmul.Execute.WalkMem (pageBytes KeccakConsts)
open ProverX64V3Clmul.Execute.WalkMem.E2.Callee (apart_of_bytes)

public section

/-! ## The parts of `walkConsts` -/

section Mem
variable [Kraken.Labels]

theorem lookup_mem {l : Label} (hl : l ∈ lookupLabels) : (addrOf l, 16) ∈ walkConsts :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_map_of_mem hl))))

theorem frob_mem : (addrOf Field.Inv.frobLabel, 6144) ∈ walkConsts :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ List.mem_cons_self)))

theorem errno_mem : (errnoSlot, 8) ∈ walkConsts :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))

theorem vtable_mem : (addrOf vtableLabel + 32#64, 8) ∈ walkConsts :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))))

theorem pool_mem {r : Region} (hr : r ∈ segPoolRegions) : r ∈ walkConsts :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr))

theorem keccak_mem {r : Region} (hr : r ∈ keccakRoRegions) : r ∈ walkConsts :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ hr))

theorem errConst_mem {r : Region} (hr : r ∈ errConstRegions) : r ∈ walkConsts :=
  List.mem_append_right _ hr

end Mem

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ σ1 : RtState}
  {tb : Option GPowHdr} {ob : BitVec 64} {pg : Nat → BitVec 64} {r : Fx} {st : MachineState}
  {Ch : BitVec 64 → Prop} {segs S lo hi : Nat} {m : MachineData} {q : BitVec 64}
  {hc hd ha hpv hs hcv : VecHdr} {ent : Nat → BitVec 64 × Nat} {pcs : Nat}
  {rt : Runtime} {P : BitVec 64 → Prop} {Lv : List Region}

/-- **The walks' constant data is read-only** (`RoByte`). -/
theorem walk_ro (c : Ctx) {q : BitVec 64} (h : InRegions (walkConsts ++ HashTable.poolRegions segConsts) q) : Top.RoByte c q := by
  have pool : ∀ {x : Region}, x ∈ segPoolRegions → InRange x.1 x.2 q → Top.RoByte c q := fun hx h ↦
    .inl ⟨_, List.mem_append_right _ (List.mem_append_right _ hx), h⟩
  obtain ⟨x, hx, h⟩ := h
  rcases List.mem_append.mp hx with hx | hx
  swap
  · exact pool (List.mem_append_right _ hx) h
  unfold walkConsts at hx
  rcases List.mem_append.mp hx with hx | hx
  swap
  · exact .inl ⟨x, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx)), h⟩
  rcases List.mem_append.mp hx with hx | hx
  swap
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact .inl ⟨_, mem_image_args List.mem_cons_self, h⟩
    · exact .inl ⟨x, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx)))), h⟩
  rcases List.mem_append.mp hx with hx | hx
  swap
  · exact pool hx h
  exact .inl ⟨x, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))), h⟩

/-! ## What the walks touch -/

/-- **What the segments write, the page pointers and the pages** are in the call's blocks. -/
theorem LIn.touch_lv (L : LIn c s t yp p n es' bl own σ tb ob pg r st)
    (hH : LHdrs c yp p n ob pg bl own st.data.dmem hc hd ha hpv hs hcv ent pcs)
    (hhi : hi ≤ segmentCount n c.threads)
    (h : WorkerT yp p (Pass.bs n c.threads) ob lo hi pg yp.1.pages hpv.ptr q) :
    InRegions (bl ++ own) q := by
  rcases h with h | h | ⟨i, hi, h⟩
  · exact L.write_lv hhi h
  · exact ⟨_, List.mem_append_right _ hH.pvBlk.1, hH.pvIn h⟩
  · exact ⟨_, List.mem_append_left _ (L.page_bl hi), h⟩

/-- **A byte off `TABLE` at the launch is off it at the worker's entry.** -/
theorem AtWorker.notTable (H : AtWorker c rt P Lv σ tb st.data.dmem Ch segs S σ1 m)
    (h1 : AtLaunch c σ st.data.dmem q) (h0 : ¬ Ch q ∨ P q) (h2 : ¬ TableMem tb q) {tb' : Option GPowHdr}
    (ht : DlogTableAt σ1 m.dmem tb') : ¬ TableMem tb' q := by
  obtain ⟨tb1, h, -, hT⟩ := H.table
  obtain rfl : tb1 = tb' := dlog_unique h ht fun _ _ ↦ rfl
  exact fun h3 ↦ h2 ((hT q h3).2 h1 h0)

/-! ## The read-only regions -/

/-- **The workers' constant data at the launch** (`RoAt`). -/
theorem LIn.roWalk (L : LIn c s t yp p n es' bl own σ tb ob pg r st)
    (hC : ChOff c yp p n ob pg (bl ++ own) Ch lo hi) :
    ∀ x ∈ walkConsts ++ HashTable.poolRegions segConsts,
      RoAt c σ tb st.data.dmem (bl ++ own) Ch x :=
  roAt_walk L.layout L.orig L.sofar L.launch.env.1 L.launch.env.2 L.keep.keep.roTable
    (L.poolsRo hC.pools) hC.const

/-- **The jump tables at the launch** (`RoAt`). -/
theorem LIn.roJt (L : LIn c s t yp p n es' bl own σ tb ob pg r st)
    (hC : ChOff c yp p n ob pg (bl ++ own) Ch lo hi) :
    ∀ x ∈ segJtRegions, RoAt c σ tb st.data.dmem (bl ++ own) Ch x := fun x hx ↦ by
  have hx' := segRunRoRegions_of_segJt hx
  refine ⟨?_, (L.orig.segRo.2 x hx').2.1, fun q hq ↦ ?_⟩
  · simp only [segJtRegions, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · show 0 < 4 * (SegRun.segJtTargets 0).length; decide
    · show 0 < 4 * (SegRun.segJtTargets 1).length; decide
  · obtain ⟨h1, h2, -⟩ := L.segRo ⟨x, hx', hq⟩
    refine ⟨h1, L.segRo_notTable ⟨x, hx', hq⟩, fun ⟨b, hb, hin⟩ ↦
      h2 ⟨b, L.sofar.live_of_lv hb, hin⟩, L.orig.roReads q ⟨x, ?_, hq⟩, hC.jt q ⟨x, hx, hq⟩⟩
    unfold segRunImageRegions
    exact List.mem_append_right _ (List.mem_append_left _ hx')

/-- **A read-only region is off what the walks touch and the shared reads** (`roApart`, `jt`). -/
theorem LIn.ro_apart (L : LIn c s t yp p n es' bl own σ tb ob pg r st)
    (hH : LHdrs c yp p n ob pg bl own st.data.dmem hc hd ha hpv hs hcv ent pcs)
    (hhi : hi ≤ segmentCount n c.threads) {x : Region}
    (h : RoAt c σ tb st.data.dmem (bl ++ own) Ch x) (hq : InRange x.1 x.2 q) :
    ¬ WorkerT yp p (Pass.bs n c.threads) ob lo hi pg yp.1.pages hpv.ptr q ∧ ¬ launchReads c r q := by
  obtain ⟨h1, -, h3, h4, -⟩ := h.2.2 q hq
  refine ⟨fun hw ↦ h3 (L.touch_lv hH hhi hw), ?_⟩
  rintro (hr | ⟨y, hy, hr⟩)
  · exact h4 hr
  · rcases List.mem_cons.mp hy with rfl | hy
    · exact h1.2 (win_stack L.sofar (a := 1744) (n := 648) (by decide) hr)
    · exact h3 ⟨y, List.mem_append_right _ (L.now.tableOwn y hy), hr⟩

/-- **`WorkerPre.hints`.** -/
theorem AtWorker.hints (H : AtWorker c rt P Lv σ tb st.data.dmem Ch segs S σ1 m)
    (L : LIn c s t yp p n es' bl own σ tb ob pg r st)
    (hC : ChOff c yp p n ob pg (bl ++ own) Ch lo hi) :
    HintsConsts σ1 m (S + workerFrame) ∧ VtableAt m.dmem ∧
      VtableOffStack σ1 m (S + workerFrame) := by
  obtain ⟨⟨hl, ⟨hf, hem, he⟩, -⟩, hv, -, -⟩ := L.launch.env.1.consts
  have ro := fun x (hx : x ∈ walkConsts) ↦ H.ro (L.roWalk hC x (List.mem_append_left _ hx))
  refine ⟨⟨fun l hlm ↦ ?_, ⟨fun j hj ↦ ?_, ⟨fun i hi ↦ by rw [(ro _ errno_mem).2.2 _ (inRange_off0 hi)]; exact hem.1 i hi, (ro _ errno_mem).1⟩, he⟩, (ro _ frob_mem).1⟩, ⟨?_, hv.2⟩, (ro _ vtable_mem).1⟩
  · refine ⟨ProverX64V3Clmul.Hints.BytesAt.of_agree (hl l hlm).1 fun i hi ↦
      (ro _ (lookup_mem hlm)).2.2 _ (inRange_off0 ?_), (hl l hlm).2.1, (ro _ (lookup_mem hlm)).1⟩
    simpa [Field.Inv.spillBytes] using hi
  · exact Field.Inv.tableAt_of_same hf hj fun i hi ↦ (ro _ frob_mem).2.2 _ (inRange_off0 hi)
  · exact hv.1.of_agree fun i hi ↦ (ro _ vtable_mem).2.2 _ (inRange_off0 hi)

/-- **The static empty group is no GOT slot's.** -/
theorem LIn.group_got (L : LIn c s t yp p n es' bl own σ tb ob pg r st) :
    GotApart (addrOf emptyGroupLabel) 16 :=
  (L.orig.segRo.2 (addrOf emptyGroupLabel, 16) (List.mem_append_right _
    (List.mem_append_right _ (List.mem_map.mpr
      ⟨(emptyGroupLabel, List.replicate 16 HashTable.ctrlEmpty), List.mem_cons_self, rfl⟩)))).2.2.1

/-- **The pools at the worker's entry**: their bytes. -/
theorem AtWorker.poolBytes (H : AtWorker c rt P Lv σ tb st.data.dmem Ch segs S σ1 m)
    (L : LIn c s t yp p n es' bl own σ tb ob pg r st)
    (hC : ChOff c yp p n ob pg (bl ++ own) Ch lo hi) : SegWalk.SegPoolsAt m.dmem :=
  (L.poolsRo hC.pools).bytes.of_agree fun q ⟨x, hx, hq⟩ ↦
    (H.ro (L.roWalk hC x (List.mem_append_left _ (pool_mem hx)))).2.2 q hq

/-- **`WorkerPre.pools`.** -/
theorem AtWorker.pools (H : AtWorker c rt P Lv σ tb st.data.dmem Ch segs S σ1 m)
    (L : LIn c s t yp p n es' bl own σ tb ob pg r st)
    (hC : ChOff c yp p n ob pg (bl ++ own) Ch lo hi) :
    (∀ l ∈ [SegWalk.overPoolLabel, SegWalk.linkPoolLabel],
      BytesAt m.dmem (addrOf l) SegWalk.poolBytes ∧ (addrOf l).toNat % 16 = 0) ∧
    BytesAt m.dmem (addrOf SegWalk.unwrittenLabel) (List.replicate 32 0) ∧
    HashTable.PoolsAt m.dmem SegWalk.cachePools ∧
    ProverAsm.Statement.TranscriptTier.Disjoint (HashTable.poolRegions SegWalk.cachePools) ∧
    (∀ x ∈ SegWalk.poolRegions ++ HashTable.poolRegions SegWalk.cachePools,
      ConstArea σ1 m (S + workerFrame) x.1 x.2) ∧
    ConstArea σ1 m (S + workerFrame) (addrOf emptyGroupLabel) 16 ∧
    GotApart (addrOf emptyGroupLabel) 16 := by
  have P := H.poolBytes L hC
  exact ⟨P.lookups, P.unwritten, P.cache, P.cacheDisj, fun x hx ↦
    (H.ro (L.roWalk hC x (List.mem_append_left _ (pool_mem (List.mem_append_left _ hx))))).1,
    (H.ro (L.roWalk hC _ (List.mem_append_left _ SegWalk.Kit.group_mem_walkConsts))).1, L.group_got⟩

/-- **`WorkerPre.segConsts`.** -/
theorem AtWorker.segConsts (H : AtWorker c rt P Lv σ tb st.data.dmem Ch segs S σ1 m)
    (L : LIn c s t yp p n es' bl own σ tb ob pg r st)
    (hC : ChOff c yp p n ob pg (bl ++ own) Ch lo hi) :
    HashTable.PoolsAt m.dmem SegWalk.segConsts ∧
      ∀ x ∈ HashTable.poolRegions SegWalk.segConsts, ConstArea σ1 m (S + workerFrame) x.1 x.2 :=
  ⟨(H.poolBytes L hC).seg, fun x hx ↦ (H.ro (L.roWalk hC x (List.mem_append_right _ hx))).1⟩

/-- **`WorkerPre.roOff`.** -/
theorem AtWorker.roOff (H : AtWorker c rt P Lv σ tb st.data.dmem Ch segs S σ1 m)
    (L : LIn c s t yp p n es' bl own σ tb ob pg r st)
    (hC : ChOff c yp p n ob pg (bl ++ own) Ch lo hi) :
    ConstsOffTable ∧ ∀ tb', DlogTableAt σ1 m.dmem tb' → OffTable tb' walkRo := by
  refine ⟨L.launch.env.1.consts.2.2.2, fun tb' ht x hx ↦ ?_⟩
  have hx' : x ∈ walkConsts := by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact vtable_mem
    · exact pool_mem hx
  exact (H.ro (L.roWalk hC x (List.mem_append_left _ hx'))).2.1 tb' ht x (List.mem_singleton_self _)

/-- **`WorkerPre.errConsts`.** -/
theorem AtWorker.errConsts (H : AtWorker c rt P Lv σ tb st.data.dmem Ch segs S σ1 m)
    (L : LIn c s t yp p n es' bl own σ tb ob pg r st)
    (hC : ChOff c yp p n ob pg (bl ++ own) Ch lo hi) :
    ErrConstsAt σ1 m (S + workerFrame) ∧
      ∀ tb', DlogTableAt σ1 m.dmem tb' → OffTable tb' errConstRegions := by
  have ro := fun x (hx : x ∈ errConstRegions) ↦
    H.ro (L.roWalk hC x (List.mem_append_left _ (errConst_mem hx)))
  exact ⟨⟨WalkMem.errBytesAt_of_agree L.launch.env.1.errConsts.1.1 fun q ⟨x, hx, hq⟩ ↦
    (ro x hx).2.2 q hq, fun x hx ↦ (ro x hx).1⟩, fun tb' ht x hx ↦
      (ro x hx).2.1 tb' ht x (List.mem_singleton_self _)⟩

/-- **`WorkerPre.keccakConsts`.** -/
theorem AtWorker.keccakConsts (H : AtWorker c rt P Lv σ tb st.data.dmem Ch segs S σ1 m)
    (L : LIn c s t yp p n es' bl own σ tb ob pg r st)
    (hC : ChOff c yp p n ob pg (bl ++ own) Ch lo hi) :
    KeccakConsts m.dmem ∧ (∀ x ∈ keccakRoRegions, ConstArea σ1 m (S + workerFrame) x.1 x.2) ∧
      ∀ tb', DlogTableAt σ1 m.dmem tb' → OffTable tb' keccakRoRegions := by
  have ro := fun x (hx : x ∈ keccakRoRegions) ↦
    H.ro (L.roWalk hC x (List.mem_append_left _ (keccak_mem hx)))
  exact ⟨WalkMem.keccakConsts_of_agree L.launch.env.1.wconsts.2.2.2.2.1 fun o ho i hi ↦
    (ro (addrOf o.1, o.2) (List.mem_map.mpr ⟨o, ho, rfl⟩)).2.2 _ (inRange_off0 hi),
    fun x hx ↦ (ro x hx).1, fun tb' ht x hx ↦
      (ro x hx).2.1 tb' ht x (List.mem_singleton_self _)⟩

/-- **The jump tables at the worker's entry.** -/
theorem AtWorker.segJt (H : AtWorker c rt P Lv σ tb st.data.dmem Ch segs S σ1 m)
    (L : LIn c s t yp p n es' bl own σ tb ob pg r st)
    (hC : ChOff c yp p n ob pg (bl ++ own) Ch lo hi) : SegJtAt m.dmem :=
  segJtAt_agree L.orig.segRo.1.2.2.2.2.2.2 fun x hx q hq ↦
    ((H.ro (L.roJt hC x hx)).2.2 q hq).trans (L.segRo ⟨x, segRunRoRegions_of_segJt hx, hq⟩).2.2

/-! ## The shared data -/

/-- **The shared reads are the launch's.** -/
theorem AtWorker.agree (H : AtWorker c rt P Lv σ tb st.data.dmem Ch segs S σ1 m)
    (L : LIn c s t yp p n es' bl own σ tb ob pg r st)
    (hC : ChOff c yp p n ob pg (bl ++ own) Ch lo hi) :
    Agree (launchReads c r) m.dmem st.data.dmem := fun _ hq ↦ H.lread_same L hC (L.lread_shared hq)

/-- **`WorkerPre.shared`.** -/
theorem AtWorker.shared (H : AtWorker c rt P Lv σ tb st.data.dmem Ch segs S σ1 m)
    (L : LIn c s t yp p n es' bl own σ tb ob pg r st)
    (hC : ChOff c yp p n ob pg (bl ++ own) Ch lo hi) :
    SharedAt (launchReads c r) m.dmem c.pl (c.R + 1744#64) c.plan yp.1.g := by
  have hag := H.agree L hC
  obtain ⟨ph, hK, -⟩ := L.launch.env.1.shared
  have hg := launch_gOk L.layout L.sofar L.now m.dmem hag
  rw [L.table] at hg
  -- The program's words are shared reads, so off the frame, which holds the table.
  obtain ⟨hnw, hrd⟩ := c.K.shared_prog _ _ _ _ _ hK
  have e : ph.program + 16#64 = ph.program + 8#64 + 8#64 := by rw [BitVec.add_assoc]; rfl
  have hnw' : NoWrap (ph.program + 16#64) 8 := by
    unfold NoWrap at hnw ⊢
    rw [e, KeccakGkr.toNat_add_of_lt (by omega)]
    omega
  have hap : Apart (ph.program + 16#64) 8 (c.R + 1744#64) 648 :=
    LoopEnv.apart_of_forall hnw' (win_noWrap L.layout (a := 1744) (by decide) (by decide)) (by decide)
      (by decide) fun j hj hin ↦ by
        have h := hrd (8 + j) (by omega)
        rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← e] at h
        exact (L.launch.env.1.readsOk _ h).2.2.1 (win_stack L.sofar (a := 1744) (by decide) hin)
  exact SegWalk.Kit.sharedAt_of_mem c.K (fun _ h ↦ .inl h)
    (c.K.shared_frame _ _ _ _ _ _ hK fun q hq ↦ hag q (.inl hq)) hg hap

/-- The table's blocks as the worker's kit names them. -/
theorem AtWorker.gBlocks (H : AtWorker c rt P Lv σ tb st.data.dmem Ch segs S σ1 m)
    (L : LIn c s t yp p n es' bl own σ tb ob pg r st)
    (hC : ChOff c yp p n ob pg (bl ++ own) Ch lo hi) :
    gBlocksOf (launchReads c r) m.dmem (c.R + 1744#64) yp.1.g = r.gh.blocks r.t := by
  rw [← L.table]
  exact launch_gBlocks L.layout L.sofar L.now (H.agree L hC)

/-- **`WorkerPre.gLive`.** -/
theorem AtWorker.gLive (H : AtWorker c rt P Lv σ tb st.data.dmem Ch segs S σ1 m)
    (L : LIn c s t yp p n es' bl own σ tb ob pg r st)
    (hC : ChOff c yp p n ob pg (bl ++ own) Ch lo hi) (hLv : ∀ b ∈ r.gh.blocks r.t, b ∈ Lv) :
    BlocksLive σ1 m.dmem (gBlocksOf (launchReads c r) m.dmem (c.R + 1744#64) yp.1.g) := by
  rw [H.gBlocks L hC]
  intro b hb
  have hlv := List.mem_append_right bl (L.now.tableOwn b hb)
  have hl := L.sofar.live_of_lv hlv
  exact ⟨H.live b (hLv b hb), fun i hi ↦ (H.good _ (atLaunch_blk L.sofar hlv (inRange_off0 hi)) (.inl (hC.lread (L.lread_shared
      (.inr ⟨b, List.mem_cons_of_mem _ hb, inRange_off0 hi⟩))))).1,
    (L.sofar.apart.2.2 b hl).2.1⟩

/-- **`WorkerPre.sites`.** -/
theorem AtWorker.sites (H : AtWorker c rt P Lv σ tb st.data.dmem Ch segs S σ1 m)
    (L : LIn c s t yp p n es' bl own σ tb ob pg r st)
    (hC : ChOff c yp p n ob pg (bl ++ own) Ch lo hi)
    (hH : LHdrs c yp p n ob pg bl own st.data.dmem hc hd ha hpv hs hcv ent pcs)
    (hhi : hi ≤ segmentCount n c.threads) :
    ∃ prog : Nat, WordAt m.dmem (c.pl + 72#64) 8 prog ∧
      SegWalk.SitesAt m.dmem (BitVec.ofNat 64 prog) ∧
      ∀ q, (InRange (c.pl + 72#64) 8 q ∨ SegWalk.sitesFoot m.dmem (BitVec.ofNat 64 prog) q) →
        ¬ σ1.own q ∧ ¬ WorkerT yp p (Pass.bs n c.threads) ob lo hi pg yp.1.pages hpv.ptr q ∧
        ¬ InRegions ((c.R + 1744#64, ProverX64V3Clmul.Hints.gpowBytes) ::
          gBlocksOf (launchReads c r) m.dmem (c.R + 1744#64) yp.1.g) q ∧
        (∀ tb', DlogTableAt σ1 m.dmem tb' → ¬ TableMem tb' q) ∧
        ¬ scratchRet m (S + workerFrame) q := by
  have hag := H.agree L hC
  obtain ⟨ph, hK, -⟩ := L.launch.env.1.shared
  have hP := c.K.shared_plan _ _ _ _ _ hK
  have hsR := c.K.shared_sitesReads _ _ _ _ _ hK
  have hw : ∀ i < 8, c.K.reads (c.pl + 72#64 + BitVec.ofNat 64 i) := fun i hi ↦ by
    have h := (c.K.shared_hdr _ _ _ _ _ hK).2 (64 + i) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc,
      show c.pl + 8#64 + BitVec.ofNat 64 64 = c.pl + 72#64 from add2 rfl] at h
  refine ⟨ph.program.toNat, hP.program.of_agree fun i hi ↦ hag _ (.inl (hw i hi)), ?_, ?_⟩
  all_goals rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · exact (c.K.shared_sites _ _ _ _ _ hK).of_foot fun q hq ↦ hag q (.inl (hsR q hq))
  · intro q hq
    have hr : c.K.reads q := by
      rcases hq with hq | hq
      · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
        exact hw i hi
      · exact hsR q (SegWalk.sitesFoot_of_agree (fun q hq ↦ hag q (.inl (hsR q hq))) hq)
    have hlr : LRead c yp n ob pg (bl ++ own) q := L.lread_shared (.inl hr)
    have hat := L.lread_at hlr
    have hch := hC.lread hlr
    have hlv : ¬ InRegions (bl ++ own) q := fun ⟨b, hb, hin⟩ ↦
      L.sofar.lv_not_constRead hb (.inl hr) hin
    refine ⟨(H.good q hat (.inl hch)).2.1, fun h ↦ hlv (L.touch_lv hH hhi h), ?_,
      fun tb' ht ↦ H.notTable hat (.inl hch) (L.lread_notTable hlr) ht, (H.good q hat (.inl hch)).2.2⟩
    rw [H.gBlocks L hC]
    rintro ⟨x, hx, hin⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (L.launch.env.1.readsOk q hr).2.2.1
        (win_stack L.sofar (a := 1744) (n := 648) (by decide) hin)
    · exact hlv ⟨x, List.mem_append_right _ (L.now.tableOwn x hx), hin⟩

/-! ## `TABLE` -/

/-- **`WorkerPre.table`.** -/
theorem AtWorker.tableOk (H : AtWorker c rt P Lv σ tb st.data.dmem Ch segs S σ1 m)
    (L : LIn c s t yp p n es' bl own σ tb ob pg r st)
    (hC : ChOff c yp p n ob pg (bl ++ own) Ch lo hi)
    (hH : LHdrs c yp p n ob pg bl own st.data.dmem hc hd ha hpv hs hcv ent pcs)
    (hhi : hi ≤ segmentCount n c.threads) (hP : ∀ i < yp.1.pages, ∀ q, InRange (pg i) pageBytes q → P q) :
    ∃ tb1, DlogTableAt σ1 m.dmem tb1 ∧ TableOffStack m (S + workerFrame) ∧
      TableBlocksOffStack tb1 m (S + workerFrame) ∧
      (∀ hb, tb1 = some hb → ∀ b ∈ hb.blocks ProverAsm.Model.Hints.babyTable, 0 < b.2) ∧
      OffTable tb1 [(addrOf emptyGroupLabel, 16)] ∧
      ∀ q, TableMem tb1 q →
        ¬ WorkerT yp p (Pass.bs n c.threads) ob lo hi pg yp.1.pages hpv.ptr q := by
  obtain ⟨tb1, h1, hpos, hT⟩ := H.table
  refine ⟨tb1, h1, apart_of_bytes h1.2.1 H.stack_noWrap (by decide) (Nat.succ_pos _)
    fun q hq hs ↦ (hT q (.inl hq)).1 hs, fun g e b hb ↦ ?_, hpos,
    (H.ro (L.roWalk hC _ (List.mem_append_left _ SegWalk.Kit.group_mem_walkConsts))).2.1 tb1 h1,
    fun q hq hw ↦ ?_⟩
  · subst e
    exact apart_of_bytes (tableBlocks_live h1 b hb).2.2 H.stack_noWrap (hpos g rfl b hb)
      (Nat.succ_pos _) fun q hq hs ↦ (hT q (.inr ⟨g, rfl, b, hb, hq⟩)).1 hs
  · have hc : ¬ Ch q ∨ P q := by
      rcases hw with hw | hw | ⟨i, hi, hw⟩
      · exact .inl (hC.write hw)
      · exact .inl (hC.lread (L.lread_own hH.pvBlk.1 hH.pvBlk.2 (hH.pvIn hw)))
      · exact .inr (hP i hi q hw)
    obtain ⟨b, hb, hin⟩ := L.touch_lv hH hhi hw
    exact (L.sofar.wOk q (.inr ⟨b, List.mem_append_right _ hb, hin⟩)).2.1
      ((hT q hq).2 (atLaunch_blk L.sofar hb hin) hc)

end

end ProverX64V3Clmul.Execute.SegRun.Top.Prep
