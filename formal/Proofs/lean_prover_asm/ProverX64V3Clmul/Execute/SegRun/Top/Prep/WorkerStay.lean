module

public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.WorkerData
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.WorkerModel
public import ProverX64V3Clmul.Execute.WalkMem.CellStore
public import ProverAsm.Runtime.DispatchRt

/-!
# `segments::run`'s dispatch (x86-64): the bytes the segment workers read and write

`LRead`: the bytes the segments read and none writes: the frame from `R + 24`, the `Run`, the
constant data, the call's blocks but the outputs' and the pages. Every region a worker reads
(`workerReads`, `launchReads`) is among them (`LIn.lread_reads`, `LIn.lread_shared`). At the launch
they are data memory (`LIn.lread_at`), off `TABLE` (`LIn.lread_notTable`), in neither the outputs'
block nor a page (`LIn.lread_off`), and a worker finds them unchanged (`AtWorker.lread_same`).

`LIn.wOk`: no byte the segments `lo..hi` write (`WorkerW`) is one they read (`WorkerR`): the two
differ in the block, in the cell (`Pass.own_not_read`), or in the page.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Prep

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr VecHdrAt)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg segmentCount)
open ProverX64V3Clmul.Hints (GPowHdr GPowAt TableMem)
open ProverX64V3Clmul.Execute.ExecOnce (SegRunPre segRunRoRegions RoPlaced)
open ProverX64V3Clmul.Execute.SegRun (runBytes outBytes cellBytes pageCells cellAddr segReads segOwn
  seg0 ownLowLabel workerReads workerConsts WorkerR WorkerW)
open ProverX64V3Clmul.Execute.SegWalk.Kit (workerKit)
open ProverX64V3Clmul.Execute.WalkMem (pageBytes cell_in_page)
open ProverAsm.Commit.X64 (InRange.exists not_inRange_of_apart')

@[expose] public section

/-- **The bytes the segments read and none writes**, for the call's blocks `lv`: the frame from
`R + 24`; the `Run`; the constant data; a block that is neither the outputs' nor a page. -/
def LRead [Host] (c : Ctx) (yp : WalkState GPow) (n : Nat) (ob : BitVec 64) (pg : Nat → BitVec 64)
    (lv : List Region) (q : BitVec 64) : Prop :=
  (∃ i, 24 ≤ i ∧ i < 2448 ∧ c.R + BitVec.ofNat 64 i = q) ∨ InRange c.ra 288 q ∨ ConstRead c q ∨
    InRange (addrOf ownLowLabel) 4 q ∨
    ∃ b ∈ lv, b ≠ outBlock c n ob ∧ (∀ i < yp.1.pages, b ≠ (pg i, pageBytes)) ∧ InRange b.1 b.2 q

end

public section

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ σ1 : RtState}
  {tb : Option GPowHdr} {ob : BitVec 64} {pg : Nat → BitVec 64} {r : Fx} {st : MachineState}
  {Ch : BitVec 64 → Prop} {segs S lo hi : Nat} {m : MachineData} {q : BitVec 64}
  {hc hd ha hpv hs hcv : VecHdr} {ent : Nat → BitVec 64 × Nat} {pcs : Nat}
  {rt : Runtime} {P : BitVec 64 → Prop} {Lv : List Region}

/-! ## The entry's read-only regions -/

/-- **A region placed at the entry** (`RoPlaced`), off `TABLE` at the launch: at the launch its bytes
are the entry's, safe, in no live block. -/
theorem LIn.placed (L : LIn c s t yp p n es' bl own σ tb ob pg r st) {rs : List Region}
    (h : RoPlaced c.E c.S c.σ0 c.bl0 c.tb0 c.m0 rs)
    (htm : ∀ q, InRegions rs q → ¬ TableMem tb q) (hq : InRegions rs q) :
    Safe c σ st.data.dmem q ∧ ¬ InRegions σ.live q ∧ st.data.dmem.get? q = c.m0.dmem.get? q := by
  obtain ⟨k1, k2, k3, k4, -, k6, k8⟩ := h.byte hq
  obtain ⟨e, ho, hl⟩ := ro_of_sofar L.launch.base.sofar
    ⟨k1, k2, k3, k4, k6, k8.2⟩ (htm q hq)
  refine ⟨⟨⟨ho, ?_⟩, k2⟩, hl, e⟩
  rw [e]
  exact k1

/-- **`segments::run`'s read-only objects off `TABLE`** at the launch (`Sofar.image`). -/
theorem LIn.segRo_notTable (L : LIn c s t yp p n es' bl own σ tb ob pg r st)
    (hq : InRegions segRunRoRegions q) : ¬ TableMem tb q := by
  obtain ⟨x, hx, hin⟩ := hq
  exact (L.launch.base.sofar.image q (roByte_of hx hin)).2.1

/-- `segments::run`'s read-only objects at the launch. -/
theorem LIn.segRo (L : LIn c s t yp p n es' bl own σ tb ob pg r st)
    (hq : InRegions segRunRoRegions q) :
    Safe c σ st.data.dmem q ∧ ¬ InRegions σ.live q ∧ st.data.dmem.get? q = c.m0.dmem.get? q :=
  L.placed L.orig.segRo.2 (fun _ h ↦ L.segRo_notTable h) hq

omit [Host] in
/-- `LOW` is one of `segments::run`'s read-only objects. -/
theorem low_mem [Kraken.Labels] : (addrOf ownLowLabel, 4) ∈ segRunRoRegions :=
  List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

/-- The `Run` is one of the call's objects. -/
theorem ra_obj (c : Ctx) : (c.ra, runBytes) ∈ objRegions c :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-- A byte of the frame is on the call's stack. -/
theorem fr_stack {lv : List Region} {d : DataMem} (hso : Sofar c σ lv tb d) {i : Nat}
    (hi : i < 2448) : scratchRet c.m0 (c.S + ExecOnce.segRunFrame) (c.R + BitVec.ofNat 64 i) :=
  win_stack hso (a := 0) (n := 2448) (by decide) (by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact inRange_base_add hi)

/-! ## `LRead` at the launch -/

/-- **They are at the launch.** -/
theorem LIn.lread_at (L : LIn c s t yp p n es' bl own σ tb ob pg r st)
    (h : LRead c yp n ob pg (bl ++ own) q) : AtLaunch c σ st.data.dmem q := by
  rcases h with ⟨i, -, hi, rfl⟩ | h | h | h | ⟨b, hb, -, -, h⟩
  · exact atLaunch_win L.sofar (a := i) (n := 1) (by omega) (by
      have h := inRange_base_add (b := c.R + BitVec.ofNat 64 i) (show 0 < 1 by decide)
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h)
  · exact atLaunch_safe (L.sofar.obj_safe L.layout (ra_obj c) h)
  · exact atLaunch_safe (h.safe L.layout L.sofar L.launch.env.1 L.launch.env.2)
  · exact atLaunch_safe (L.segRo ⟨_, low_mem, h⟩).1
  · exact atLaunch_blk L.sofar hb h

/-- **They are off `TABLE`.** -/
theorem LIn.lread_notTable (L : LIn c s t yp p n es' bl own σ tb ob pg r st)
    (h : LRead c yp n ob pg (bl ++ own) q) : ¬ TableMem tb q := by
  rcases h with ⟨i, -, hi, rfl⟩ | h | h | h | ⟨b, hb, -, -, h⟩
  · exact fun ht ↦ L.launch.env.1.table_off L.sofar ht (fr_stack L.sofar hi)
  · exact (L.sofar.wOk q (.inr ⟨_, List.mem_append_left _ (ra_obj c), h⟩)).2.1
  · exact h.notTable L.launch.env.1 L.keep.keep.roTable
  · exact L.segRo_notTable ⟨_, low_mem, h⟩
  · exact (L.sofar.wOk q (.inr ⟨b, List.mem_append_right _ hb, h⟩)).2.1

/-- **None is in the outputs' block or a page.** -/
theorem LIn.lread_off (L : LIn c s t yp p n es' bl own σ tb ob pg r st)
    (h : LRead c yp n ob pg (bl ++ own) q) {b : Region} (hb : b ∈ bl ++ own)
    (hb' : b = outBlock c n ob ∨ ∃ i < yp.1.pages, b = (pg i, pageBytes)) :
    ¬ InRange b.1 b.2 q := fun hin ↦ by
  have hso := L.sofar
  have hlv := hso.live_of_lv hb
  rcases h with ⟨i, -, hi, rfl⟩ | h | h | h | ⟨b0, hb0, h1, h2, h⟩
  · exact (hso.live_safe hlv hin).2 (fr_stack hso hi)
  · exact not_inRange_of_apart' (hso.objsLive _ (ra_obj c) b hlv) (L.layout.objs_noWrap _ (ra_obj c))
      (hso.apart.2.2 b hlv).2.1 h hin
  · exact hso.lv_not_constRead hb h hin
  · exact (L.segRo ⟨_, low_mem, h⟩).2.1 ⟨b, hlv, hin⟩
  · refine live_not_both hso.apart (hso.live_of_lv hb0) hlv (fun e ↦ ?_) h hin
    subst e
    exact hb'.elim h1 fun ⟨i, hi, e⟩ ↦ h2 i hi e

/-- **None may have changed.** -/
theorem ChOff.lread (hC : ChOff c yp p n ob pg (bl ++ own) Ch lo hi) (h : LRead c yp n ob pg (bl ++ own) q) : ¬ Ch q := by
  rcases h with ⟨i, h1, hi, rfl⟩ | h | h | h | ⟨b, hb, h1, h2, h⟩
  · exact hC.fr i h1 hi
  · exact hC.run q h
  · exact hC.const q h
  · exact hC.low q h
  · exact hC.blk b hb h1 h2 q h

/-- **Nor what the segments write.** -/
theorem ChOff.write (hC : ChOff c yp p n ob pg (bl ++ own) Ch lo hi) (h : WorkerW yp p (Pass.bs n c.threads) ob lo hi pg yp.1.pages q) : ¬ Ch q := by
  rcases h with h | ⟨j, h1, h2, k, hk, ho, h⟩
  · exact hC.out q h
  · exact hC.cell j h1 h2 k hk (by unfold segReads; rw [ho]; rfl) q h

/-- **A worker finds them unchanged.** -/
theorem AtWorker.lread_same (H : AtWorker c rt P Lv σ tb st.data.dmem Ch segs S σ1 m)
    (L : LIn c s t yp p n es' bl own σ tb ob pg r st)
    (hC : ChOff c yp p n ob pg (bl ++ own) Ch lo hi) (h : LRead c yp n ob pg (bl ++ own) q) :
    m.dmem.get? q = st.data.dmem.get? q := by
  rcases h with ⟨i, h1, hi, rfl⟩ | h | h | h | ⟨b, hb, h1, h2, h⟩
  · exact H.frame i h1 hi (hC.fr i h1 hi)
  · exact H.same q (L.sofar.obj_safe L.layout (ra_obj c) h) (hC.run q h)
  · exact H.same q (h.safe L.layout L.sofar L.launch.env.1 L.launch.env.2) (hC.const q h)
  · exact H.same q (L.segRo ⟨_, low_mem, h⟩).1 (hC.low q h)
  · exact H.same q (L.sofar.live_safe (L.sofar.live_of_lv hb) h) (hC.blk b hb h1 h2 q h)

/-! ## What the worker reads is among them -/

/-- A window of the frame from `R + 24`. -/
theorem lread_win {a k : Nat} (h1 : 24 ≤ a) (h2 : a + k ≤ 2448)
    (hq : InRange (c.R + BitVec.ofNat 64 a) k q) {lv : List Region} :
    LRead c yp n ob pg lv q := by
  obtain ⟨i, hi, rfl⟩ := InRange.exists hq
  exact .inl ⟨a + i, by omega, by omega, (win_add c a i).symm⟩

/-- A block of the function's but the outputs'. -/
theorem LIn.lread_own (L : LIn c s t yp p n es' bl own σ tb ob pg r st) {b : Region}
    (hb : b ∈ own) (hne : b ≠ outBlock c n ob) (hq : InRange b.1 b.2 q) :
    LRead c yp n ob pg (bl ++ own) q :=
  .inr (.inr (.inr (.inr ⟨b, List.mem_append_right _ hb, hne, L.own_not_page hb, hq⟩)))

/-- The elements of a `Vec` in such blocks. -/
theorem lread_vec {d : DataMem} {a : BitVec 64} {h : VecHdr} {len size : Nat}
    (hv : VecHdrAt d a h len)
    (hb : ∀ b ∈ h.block size, ∀ q, InRange b.1 b.2 q → LRead c yp n ob pg (bl ++ own) q)
    (hq : InRange h.ptr (size * len) q) : LRead c yp n ob pg (bl ++ own) q := by
  obtain ⟨i, hi, rfl⟩ := InRange.exists hq
  have hsz : 0 < size := Nat.pos_of_ne_zero fun e ↦ by rw [e, Nat.zero_mul] at hi; omega
  obtain ⟨b, hbm, hin⟩ := vec_elem_in hv (Nat.div_lt_of_lt_mul hi) (Nat.mod_lt i hsz)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod i size] at hin
  exact hb b hbm _ hin

/-- **The shared reads** (`launchReads`). -/
theorem LIn.lread_shared (L : LIn c s t yp p n es' bl own σ tb ob pg r st)
    (hq : launchReads c r q) : LRead c yp n ob pg (bl ++ own) q := by
  rcases hq with hq | ⟨x, hx, hq⟩
  · exact .inr (.inr (.inl (.inl hq)))
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact lread_win (a := 1744) (k := 648) (by decide) (by decide) hq
    · obtain ⟨hg, hG, -, hne⟩ := L.keep.keep.table
      have hT : GPowAt st.data.dmem (c.R + 1744#64) r.gh yp.1.g := L.table ▸ L.now.table
      obtain rfl : hg = r.gh := gpowAt_uniq hG hT
      exact L.lread_own (L.now.tableOwn x hx) (hne x (L.table ▸ hx)) hq

/-- **The regions a worker reads** (`workerReads`). -/
theorem LIn.lread_reads (L : LIn c s t yp p n es' bl own σ tb ob pg r st)
    (hH : LHdrs c yp p n ob pg bl own st.data.dmem hc hd ha hpv hs hcv ent pcs)
    (hq : InRegions (workerReads yp p (Pass.bs n c.threads) (launchEnv c ob r.bp) hc hd ha hpv hs
      yp.1.pages) q) : LRead c yp n ob pg (bl ++ own) q := by
  have pr : ∀ b ∈ hc.block 8 ++ hd.block 8 ++ ha.block 48, ∀ q, InRange b.1 b.2 q →
      LRead c yp n ob pg (bl ++ own) q := fun b hb _ h ↦
    L.lread_own (hH.predOwn b hb).1 (hH.predOwn b hb).2 h
  have run : ∀ {o k : Nat}, o + k ≤ 288 → ∀ {q : BitVec 64},
      InRange (c.ra + BitVec.ofNat 64 o) k q → LRead c yp n ob pg (bl ++ own) q := fun ho _ hq ↦
    .inr (.inl (ProverX64V3Clmul.Hints.inRange_sub (M := 288) ho hq))
  obtain ⟨x, hx, hq⟩ := hq
  unfold workerReads at hx
  rcases List.mem_append.mp hx with hx | hx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
    · exact lread_win (a := 448) (k := 8) (by decide) (by decide) hq
    · exact lread_win (a := 1704) (k := 16) (by decide) (by decide) hq
    · exact lread_win (a := 704) (k := 8) (by decide) (by decide) hq
    · exact lread_win (a := 1024) (k := 72) (by decide) (by decide) hq
    · rw [bs_len] at hq
      exact L.lread_own L.bounds.1 L.bounds.2.1 hq
    · exact lread_win (a := 328) (k := 96) (by decide) (by decide) hq
    · exact lread_vec hH.pred.cursors (fun b hb ↦
        pr b (List.mem_append_left _ (List.mem_append_left _ hb))) hq
    · exact lread_vec hH.pred.dcurs (fun b hb ↦
        pr b (List.mem_append_left _ (List.mem_append_right _ hb))) hq
    · exact lread_vec hH.args.hdr (fun b hb ↦ pr b (List.mem_append_right _ hb)) hq
    · exact lread_win (a := 776) (k := 24) (by decide) (by decide) hq
    · exact L.lread_own hH.pvBlk.1 hH.pvBlk.2 (hH.pvIn hq)
    · exact lread_win (a := 768) (k := 8) (by decide) (by decide) hq
    · exact run (o := 0) (k := 24) (by decide) (by rw [BitVec.add_zero]; exact hq)
    · refine lread_vec hH.run.streams (fun b hb _ h ↦ ?_) hq
      obtain ⟨h1, h2⟩ := hH.streamsBl b hb
      exact .inr (.inr (.inr (.inr ⟨b, List.mem_append_left _ h1, L.bl_ne_out h1, h2, h⟩)))
    · exact run (o := 24) (k := 24) (by decide) hq
    · exact .inr (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq)))))))))
  · obtain ⟨x0, hx0, rfl⟩ := List.mem_map.mp hx
    rcases List.mem_append.mp hx0 with hx0 | hx0
    · exact .inr (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨x0, hx0, hq⟩)))))))))
    · rw [List.mem_singleton] at hx0
      subst hx0
      exact .inr (.inr (.inr (.inl hq)))

/-! ## What the segments write -/

/-- **The output slots `lo..hi`** are in the outputs' block. -/
theorem slots_out (hhi : hi ≤ segmentCount n c.threads) (h : SegRun.Slots ob lo hi q) :
    InRange (outBlock c n ob).1 (outBlock c n ob).2 q := by
  obtain ⟨j, -, hj, hin⟩ := h
  obtain ⟨i, hi, rfl⟩ := InRange.exists hin
  have hle : outBytes * (j + 1) ≤ outBytes * segmentCount n c.threads :=
    Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_add, Nat.mul_one] at hle
  unfold SegRun.slot
  exact ProverX64V3Clmul.Hints.inRange_off
    (show outBytes * j + i < outBytes * segmentCount n c.threads by omega)

/-- **A byte the segments `lo..hi` write** is in the outputs' block or in a cell one of them owns. -/
theorem worker_out (hhi : hi ≤ segmentCount n c.threads) {k : Nat}
    (h : WorkerW yp p (Pass.bs n c.threads) ob lo hi pg k q) :
    InRange (outBlock c n ob).1 (outBlock c n ob).2 q ∨ ∃ j, lo ≤ j ∧ j < hi ∧ ∃ x < pageCells * k,
      segOwn (seg0 yp p (Pass.bs n c.threads) j) x = true ∧ InRange (cellAddr pg x) cellBytes q :=
  h.imp (slots_out hhi) id

/-- **The pages**: blocks of the objects', none wrapping, pairwise apart. -/
theorem LIn.pages_ok (L : LIn c s t yp p n es' bl own σ tb ob pg r st) :
    (∀ i < yp.1.pages, (pg i, pageBytes) ∈ bl ∧ NoWrap (pg i) pageBytes) ∧
      ∀ i < yp.1.pages, ∀ j < yp.1.pages, i ≠ j →
        Apart (pg i) pageBytes (pg j) pageBytes := by
  refine ⟨fun i hi ↦ ⟨L.page_bl hi, L.keep.keep.disj.1 _ (List.mem_append_left _ (L.page_bl hi))⟩, ?_⟩
  obtain ⟨hm, _, _, _, _, _, _, hM, -, -, -, -, -, -, hbl, -⟩ := L.keep.objs
  have hpw := (List.pairwise_append.mp L.keep.keep.disj.2).1
  rw [hbl] at hpw
  have hB := (List.pairwise_append.mp (List.pairwise_append.mp (List.pairwise_append.mp
    (List.pairwise_append.mp hpw).1).1).1).1
  have hP := (List.pairwise_append.mp ((hm.blocks_perm (gless yp.1)).pairwise hB fun h ↦
    Merge.apart_swap h)).1
  rw [← pageRegs_congr (m := (gless yp.1).pages) (pg := pg)
    (pg_eq (x := gless yp.1) hM.full L.keep.pages)] at hP
  unfold WalkMem.pageRegs at hP
  have hR := List.pairwise_map.mp hP
  have key : ∀ i j, i < j → j < yp.1.pages → Apart (pg i) pageBytes (pg j) pageBytes := by
    intro i j hij hj
    have h := List.pairwise_iff_getElem.mp hR i j
      (by rw [List.length_range]; exact Nat.lt_trans hij hj) (by rw [List.length_range]; exact hj) hij
    rwa [List.getElem_range, List.getElem_range] at h
  intro i hi j hj hij
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact key i j h hj
  · exact Merge.apart_swap (key j i h hi)

/-- **Two cells of the pages are apart**: a byte of both is of one cell. -/
theorem LIn.cell_eq (L : LIn c s t yp p n es' bl own σ tb ob pg r st) {k k' : Nat}
    (hk : k < pageCells * yp.1.pages) (hk' : k' < pageCells * yp.1.pages)
    (h : InRange (cellAddr pg k) cellBytes q) (h' : InRange (cellAddr pg k') cellBytes q) :
    k = k' := by
  by_contra hne
  obtain ⟨h1, h2⟩ := L.pages_ok
  obtain ⟨hm, -⟩ := L.keep.objs
  have hap := SegRun.cellsApart_of_pages (fun i hi ↦ (h1 i hi).2) h2 hk hk' hne
  have nw : ∀ x, x < pageCells * yp.1.pages → NoWrap (cellAddr pg x) cellBytes := fun x hx ↦ by
    have hj : x / pageCells < yp.1.pages := by
      rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]
      exact hx
    exact WalkMem.cellAddr_noWrap (h := { hm with pg := pg }) (x := yp.1) (h1 _ hj).2 hx
  exact not_inRange_of_apart' hap (nw k hk) (nw k' hk') h h'

/-- **A cell of the pages**: its page, one of the objects' blocks. -/
theorem LIn.cell_page (L : LIn c s t yp p n es' bl own σ tb ob pg r st) {k : Nat}
    (hk : k < pageCells * yp.1.pages) (h : InRange (cellAddr pg k) cellBytes q) :
    ∃ i < yp.1.pages, (pg i, pageBytes) ∈ bl ∧ InRange (pg i) pageBytes q := by
  have hj : k / pageCells < yp.1.pages := by
    rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]
    exact hk
  exact ⟨_, hj, L.page_bl hj, cell_in_page (L.pages_ok.1 _ hj).2 h⟩

/-- **The outputs' block is no page.** -/
theorem LIn.out_not_page (L : LIn c s t yp p n es' bl own σ tb ob pg r st) {i : Nat}
    (hi : i < yp.1.pages) (h : InRange (outBlock c n ob).1 (outBlock c n ob).2 q) :
    ¬ InRange (pg i) pageBytes q := fun h' ↦
  live_not_both L.sofar.apart
    (L.sofar.live_of_lv (List.mem_append_left _ (L.page_bl hi)))
    (L.sofar.live_of_lv (List.mem_append_right _ L.keep.keep.out)) (L.bl_ne_out (L.page_bl hi)) h' h

/-- **What the segments write is at the launch**, in the call's blocks. -/
theorem LIn.write_lv (L : LIn c s t yp p n es' bl own σ tb ob pg r st)
    (hhi : hi ≤ segmentCount n c.threads)
    (h : WorkerW yp p (Pass.bs n c.threads) ob lo hi pg yp.1.pages q) : InRegions (bl ++ own) q := by
  rcases worker_out hhi h with h | ⟨j, -, -, k, hk, -, h⟩
  · exact ⟨_, List.mem_append_right _ L.keep.keep.out, h⟩
  · obtain ⟨i, -, hb, h⟩ := L.cell_page hk h
    exact ⟨_, List.mem_append_left _ hb, h⟩

/-- **No byte the segments write is one they read.** -/
theorem LIn.wOk (L : LIn c s t yp p n es' bl own σ tb ob pg r st)
    (hH : LHdrs c yp p n ob pg bl own st.data.dmem hc hd ha hpv hs hcv ent pcs)
    (hhi : hi ≤ segmentCount n c.threads)
    {KE : DataMem → BitVec 64 × Nat → Option (Array (List LeanVM.Parameters.E)) → Prop}
    (h : WorkerW yp p (Pass.bs n c.threads) ob lo hi pg yp.1.pages q) :
    ¬ WorkerR (workerKit (launchReads c r) KE) yp p (Pass.bs n c.threads) (launchEnv c ob r.bp)
      hc hd ha hpv hs lo hi pg yp.1.pages q := by
  obtain ⟨v, hv, -⟩ := L.launch.pass
  -- a byte the segments read and none writes
  have key : ¬ LRead c yp n ob pg (bl ++ own) q := fun hr ↦ by
    rcases worker_out hhi h with h | ⟨j, -, -, k, hk, -, h⟩
    · exact L.lread_off hr (List.mem_append_right _ L.keep.keep.out) (.inl rfl) h
    · obtain ⟨i, hi, hb, h⟩ := L.cell_page hk h
      exact L.lread_off hr (List.mem_append_left _ hb) (.inr ⟨i, hi, rfl⟩) h
  rintro (hr | hr | ⟨j', h1', h2', k', hk', hrd, hno, hr⟩)
  · exact key (L.lread_reads hH hr)
  · exact key (L.lread_shared hr)
  · rcases worker_out hhi h with h | ⟨j, h1, h2, k, hk, hown, h⟩
    · obtain ⟨i, hi, -, h'⟩ := L.cell_page hk' hr
      exact L.out_not_page hi h h'
    · obtain rfl := L.cell_eq hk hk' h hr
      by_cases e : j' = j
      · rw [e, hown] at hno
        cases hno
      · rw [hv.own_not_read (Nat.lt_of_lt_of_le h2 hhi) (Nat.lt_of_lt_of_le h2' hhi) e hown] at hrd
        cases hrd

end

end ProverX64V3Clmul.Execute.SegRun.Top.Prep
