module

public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Launch
public import ProverX64V3Clmul.Execute.SegWalk.Kit.Walk
public import ProverX64V3Clmul.Hints.DlogUnique

/-!
# `segments::run`'s dispatch's preparation (x86-64): the segment worker's reads at the launch

The segment worker's shared reads at the launch (`launchReads`): the call's (`c.K.reads`) and the
g-power table taken, its `648` bytes at `R + 1744` and its blocks. From `Launch` and what it gives
beside it (`LNow`, `LNow.of_facts`), for `WorkerPre` of the worker's kit on these reads:

- `launch_gOk`, `launch_gBlocks`: the table shared, its blocks the kit names (`gBlocksOf`);
- `launch_readsOk`: `readsOk`;
- `launch_pagesOk`: `pagesOk` (`0 < n` is `ready_pages_pos`).

A launch leaves the runtime at `σ` and memory at `m`; the worker enters with memory `d'` that agrees
with `m`'s where each lemma says (the dispatch writes its own frame slots and the pool's), and with
its own stack. Each byte the worker reads is safe or in the frame from `R` (`AtLaunch`), so off any
callee's stack of the call (`AtLaunch.off_callStk`, the serial path); on the pool's path the
worker's stack is another thread's, and its being off these bytes is the pool's fact.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Prep

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr VecHdrAt BlocksLive)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg segmentCount)
open ProverX64V3Clmul.Hints (GPowHdr GPowAt TableMem DlogTableAt tableLabel tableBytes inRange_off0)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Execute.SegRun (PredAt ArgsAt WorkerR workerReads workerConsts cellBytes
  pageCells cellAddr ownLowLabel)
open ProverX64V3Clmul.Execute.SegWalk.Kit (Agree Stable GOk gBlocksOf workerKit)
open ProverX64V3Clmul.Execute.SegWalk.Loop (gpowRegions)
open ProverX64V3Clmul.Execute.WalkMem (pageBytes)
open ProverAsm.Commit.X64 (InRange.exists not_inRange_of_apart')

@[expose] public section

/-- **The segment workers' shared reads**: the call's, and the g-power table taken into the
frame. -/
def launchReads [Kraken.Labels] (c : Ctx) (r : Fx) (p : BitVec 64) : Prop :=
  c.K.reads p ∨ InRegions (gpowRegions (c.R + 1744#64) r.gh r.t) p

/-- **What the segment workers need at the launch beside `Launch`** and what it keeps (`LaunchKeep`), memory `d`: the taken g-power table's blocks `gh`, the function's and
apart from each other; two segments or more; the captures and `par_lo`; the pages' pointers copied to the `Vec` at `R + 776`, a block of the function's off the table's and the shared
reads; the pages `pg`, blocks of the objects' off the shared reads; the counts' and streams' lengths. -/
structure LNow [Host] (c : Ctx) (r : Fx) (yp : WalkState GPow) (ob : BitVec 64) (pg : Nat → BitVec 64) (bl own : List Region) (d : DataMem) : Prop where
  inv : r.t.Inv
  table : GPowAt d (c.R + 1744#64) r.gh r.t
  tableOwn : ∀ b ∈ r.gh.blocks r.t, b ∈ own
  tablePw : (r.gh.blocks r.t).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2
  segs2 : 2 ≤ r.segs
  env : SegRun.WorkerEnvAt d (launchEnv c ob r.bp) (r.segs + 1)
  parLo : SegRun.ParLoAt d (c.R + 768#64) (parLo32 r.ow)
  copy : ∃ pv : VecHdr, VecHdrAt d (c.R + 776#64) pv r.pages ∧ (0 < r.pages → (pv.ptr, 8 * pv.cap.toNat) ∈ own ∧
      (∀ x ∈ r.gh.blocks r.t, Apart pv.ptr (8 * pv.cap.toNat) x.1 x.2) ∧ (∀ q, InRange pv.ptr (8 * pv.cap.toNat) q → ¬ c.K.reads q) ∧
      Apart ob (584 * r.segs) pv.ptr (8 * pv.cap.toNat)) ∧
    ∀ i < r.pages, WordAt d (pv.ptr + BitVec.ofNat 64 (8 * i)) 8 (pg i).toNat
  pgs : ∀ i < r.pages, (pg i, pageBytes) ∈ bl ∧ ∀ q, InRange (pg i) pageBytes q → ¬ c.K.reads q
  countsLen : WordAt d (c.ra + 40#64) 8 c.plan.prog.size
  streamsLen : c.plan.streams.size ≤ yp.2.1.streams.size

/-- **A byte of the launch's memory a worker may read**: mapped, not the runtime's, and safe or in
the frame from `R`. -/
def AtLaunch [Host] (c : Ctx) (σ : RtState) (d : DataMem) (p : BitVec 64) : Prop :=
  (d.get? p).isSome ∧ ¬ σ.own p ∧ (Safe c σ d p ∨ InRange c.R 2448 p)

end

public section

/-- **A `GPow`'s bytes fix its headers.** -/
theorem gpowAt_uniq {d : DataMem} {a : BitVec 64} {h h' : GPowHdr} {t : GPow}
    (H : GPowAt d a h t) (H' : GPowAt d a h' t) : h = h' := by
  have e : ∀ {b x y : BitVec 64}, WordAt d b 8 x.toNat → WordAt d b 8 y.toNat → x = y :=
    fun h1 h2 ↦ BitVec.eq_of_toNat_eq (h1.2.symm.trans h2.2)
  obtain ⟨cap, str, ⟨sl, tg⟩, ⟨sl', tg'⟩⟩ := h
  obtain ⟨cap2, str2, ⟨sl2, tg2⟩, ⟨sl2', tg2'⟩⟩ := h'
  obtain ⟨⟨c1, s1, -⟩, -, -, ⟨⟨-, i1, -⟩, ⟨-, t1, -⟩, -⟩, ⟨⟨-, j1, -⟩, ⟨-, u1, -⟩, -⟩, -⟩ := H
  obtain ⟨⟨c2, s2, -⟩, -, -, ⟨⟨-, i2, -⟩, ⟨-, t2, -⟩, -⟩, ⟨⟨-, j2, -⟩, ⟨-, u2, -⟩, -⟩, -⟩ := H'
  obtain rfl : cap = cap2 := e c1 c2
  obtain rfl : str = str2 := e s1 s2
  obtain rfl : sl = sl2 := e i1 i2
  obtain rfl : tg = tg2 := e t1 t2
  obtain rfl : sl' = sl2' := e j1 j2
  obtain rfl : tg' = tg2' := e u1 u2
  rfl

variable [Host] {c : Ctx} {σ : RtState} {lv : List Region} {tb : Option GPowHdr} {d : DataMem}

/-! ## Where the bytes are -/

/-- **Off every callee's stack of the call** (from RSP `R - 8`). -/
theorem AtLaunch.off_callStk (hso : Sofar c σ lv tb d) {p : BitVec 64}
    (h : AtLaunch c σ d p) : ¬ c.callStk p := fun hs ↦ h.2.2.elim
  (fun hf ↦ hf.2 (scratchRet_of_scratch (c.call_scratch hs))) fun hf ↦ hso.not_callStk hf hs

theorem atLaunch_safe {p : BitVec 64} (h : Safe c σ d p) : AtLaunch c σ d p :=
  ⟨h.1.2, h.1.1, .inl h⟩

/-- A window of the frame. -/
theorem atLaunch_win (hso : Sofar c σ lv tb d) {a n : Nat} (han : a + n ≤ 2448)
    {p : BitVec 64} (hp : InRange (c.R + BitVec.ofNat 64 a) n p) : AtLaunch c σ d p := by
  have hs := win_stack hso han hp
  refine ⟨hso.stack_mapped hs, hso.rtPre.2.2.2.1 p hs, .inr ?_⟩
  obtain ⟨i, hi, rfl⟩ := InRange.exists hp
  rw [win_add]
  exact inRange_base_add (show a + i < 2448 by omega)

/-- A block of the call's. -/
theorem atLaunch_blk (hso : Sofar c σ lv tb d) {x : Region} (hx : x ∈ lv) {p : BitVec 64}
    (hp : InRange x.1 x.2 p) : AtLaunch c σ d p :=
  atLaunch_safe (hso.live_safe (hso.live_of_lv hx) hp)

/-- The elements of a `Vec` in blocks of the call's. -/
theorem atLaunch_vec (hso : Sofar c σ lv tb d) {a : BitVec 64} {h : VecHdr} {len size : Nat}
    (hv : VecHdrAt d a h len) (hl : ∀ b ∈ h.block size, b ∈ lv) {p : BitVec 64}
    (hp : InRange h.ptr (size * len) p) : AtLaunch c σ d p := by
  obtain ⟨i, hi, rfl⟩ := InRange.exists hp
  have hsz : 0 < size := Nat.pos_of_ne_zero fun e ↦ by rw [e, Nat.zero_mul] at hi; omega
  have h1 : i / size < len := Nat.div_lt_of_lt_mul hi
  have h2 := Nat.mod_lt i hsz
  have h3 : size * (i / size) + i % size = i := Nat.div_add_mod i size
  obtain ⟨b, hb, hin⟩ := vec_elem_in hv h1 h2
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, h3] at hin
  exact atLaunch_blk hso (hl b hb) hin

/-- **A safe byte at `Ready` is safe at the launch.** -/
theorem Go.safe_mono {σ' : RtState} {d' : DataMem} (h : Go c σ d σ' d') {p : BitVec 64}
    (hs : Safe c σ d p) : Safe c σ' d' p :=
  ⟨⟨fun ho ↦ (h.own p ho).elim hs.1.1 (isSome_isNone hs.1.2), h.kept p hs.1.1 hs.1.2⟩, hs.2⟩

/-- **`Ready`'s memory has a page**: it is prepared for the reach (`m.reserve(reach)`). -/
theorem ready_pages_pos {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat}
    {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {st : MachineState}
    (hR : Ready c s t yp p n es' bl own σ tb st) : 0 < yp.1.pages := by
  obtain ⟨v, -, hyp⟩ := hR.pass
  have h : ProverAsm.Model.Segments.reach p n / 65536 + 1 ≤ yp.1.pages := by
    subst hyp
    exact Nat.le_max_right _ _
  exact Nat.lt_of_lt_of_le (Nat.succ_pos _) h

/-! ## The table shared -/

section Launch

variable {r : Fx} {yp : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
  {bl0 bl own : List Region} {ob : BitVec 64} {pg : Nat → BitVec 64} {m : MachineData}

/-- **They hold at the launch** that the preparation reaches. -/
theorem LNow.of_facts (hL : Layout c) (hr : FxOk c r yp es bl0) (hF : LaunchFacts c r yp es ob pg bl own σ m) : LNow c r yp ob pg bl own m.dmem := by
  obtain ⟨hm, egh, -, et, -, _, _, _, _, _, _, hMF, -, -, -, -, -, -, hbl, -⟩ := hr.objs
  have hsub : (r.gh.blocks r.t).Sublist r.lv := by
    refine List.Sublist.trans ?_ hr.blLv
    rw [hbl, WalkMem.MemHdrs.blocks_eq, egh, et]
    simp only [List.append_assoc]
    exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
  refine ⟨et ▸ hMF.inv, hF.table, hF.tableOwn, hr.disj.2.sublist hsub, hr.segs2, hF.env, hF.parLo, ?_, hF.pgs, ?_, hr.pre.streamsLen⟩
  · obtain ⟨pp, h776, h784, h792, hB, hw⟩ := hF.copy
    have ecap : (BitVec.ofNat 64 r.pages).toNat = r.pages := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
      rw [← h776.2]
      exact (ProverAsm.Runtime.wordOf_lt_pow _ _ 8).trans_eq (by norm_num)
    refine ⟨⟨BitVec.ofNat 64 r.pages, pp⟩, ⟨?_, ?_, ?_, Nat.le_of_eq ecap.symm⟩, fun h0 ↦ ?_, hw⟩
    · show WordAt _ _ 8 (BitVec.ofNat 64 r.pages).toNat
      rw [ecap]
      exact h776
    · rw [show c.R + 776#64 + 8#64 = c.R + 784#64 by rw [BitVec.add_assoc]; rfl]
      exact h784
    · rw [show c.R + 776#64 + 16#64 = c.R + 792#64 by rw [BitVec.add_assoc]; rfl]
      exact h792
    · show (pp, 8 * (BitVec.ofNat 64 r.pages).toNat) ∈ own ∧ (∀ x ∈ r.gh.blocks r.t, Apart pp (8 * (BitVec.ofNat 64 r.pages).toNat) x.1 x.2) ∧
        (∀ q, InRange pp (8 * (BitVec.ofNat 64 r.pages).toNat) q → ¬ c.K.reads q) ∧ Apart ob (584 * r.segs) pp (8 * (BitVec.ofNat 64 r.pages).toNat)
      rw [ecap]
      have hb : (pp, 8 * r.pages) ∈ pagesBlk r.pages pp := by
        unfold pagesBlk
        rw [ite_eq_right (by omega)]
        exact List.mem_singleton_self _
      exact ⟨(hB _ hb).1, (hB _ hb).2.1, (hB _ hb).2.2, hF.outCopy pp h784 _ hb⟩
  have hk0 : WordAt r.d (c.ra + 40#64) 8 c.plan.prog.size := hr.pre.countsLen
  have hra : (c.ra, SegRun.runBytes) ∈ objRegions c := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hma : (c.ma, WalkMem.memBytes) ∈ objRegions c := List.mem_cons_of_mem _ List.mem_cons_self
  refine hk0.of_agree fun i hi ↦ ?_
  have hin : InRange c.ra 288 (c.ra + 40#64 + BitVec.ofNat 64 i) := ProverX64V3Clmul.Hints.inRange_off (o := 40) (by omega)
  refine hF.go.safe _ (hr.sofar.obj_safe hL hra hin) fun ht ↦ ?_
  have hap : Apart c.ma 768 c.ra 288 := hL.apart 3 4 (c.ma, 768) (c.ra, 288) (by decide) (by decide) rfl rfl
  exact not_inRange_of_apart' hap (hL.objs_noWrap _ hma) (hL.objs_noWrap _ hra) (tab_obj ht) hin

/-- A region of the table taken: the call's to write, positive, not wrapping. -/
theorem launch_gReg (hL : Layout c) (hso : Sofar c σ (bl ++ own) tb m.dmem)
    (hF : LNow c r yp ob pg bl own m.dmem) {x : Region}
    (hx : x ∈ gpowRegions (c.R + 1744#64) r.gh r.t) :
    NoWrap x.1 x.2 ∧ 0 < x.2 ∧ ∀ p, InRange x.1 x.2 p →
      Wable c (bl ++ own) p ∧ AtLaunch c σ m.dmem p := by
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ⟨win_noWrap hL (a := 1744) (n := 648) (by decide) (by decide),
      by show 0 < 648; decide, fun p hp ↦
      ⟨win_wable hso (a := 1744) (n := 648) (by decide) hp _,
        atLaunch_win hso (a := 1744) (n := 648) (by decide) hp⟩⟩
  · have hxl : x ∈ bl ++ own := List.mem_append_right _ (hF.tableOwn x hx)
    have hla := hso.apart.2.2 x (hso.live_of_lv hxl)
    exact ⟨hla.2.1, hla.2.2.2.2.1, fun p hp ↦
      ⟨.inr ⟨x, List.mem_append_right _ hxl, hp⟩, atLaunch_blk hso hxl hp⟩⟩

/-- **The table taken is shared** on `launchReads`, stably (`GOk`). -/
theorem launch_gOk (hL : Layout c) (hso : Sofar c σ (bl ++ own) tb m.dmem) (hF : LNow c r yp ob pg bl own m.dmem) :
    Stable (launchReads c r) (fun d ↦ GOk (launchReads c r) d (c.R + 1744#64) r.t r.gh)
      m.dmem := by
  have hpw : (gpowRegions (c.R + 1744#64) r.gh r.t).Pairwise fun a b ↦
      Apart a.1 a.2 b.1 b.2 := by
    refine List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, hF.tablePw⟩
    have h := frame_apart_live hso (hso.live_of_lv
      (List.mem_append_right bl (hF.tableOwn b hb)))
    show Apart (c.R + 1744#64) 648 b.1 b.2
    rw [← Merge.frame_add c 1744]
    exact Merge.apart_win (frame_noWrap hL) (by decide) (by decide) h
  intro d' hag
  refine ⟨ProverX64V3Clmul.Hints.GPowAt.of_agree hF.table fun p hp ↦ hag p (.inr ?_), hF.inv,
    ⟨fun x hx ↦ (launch_gReg hL hso hF hx).1, hpw⟩, fun b hb ↦
      (launch_gReg hL hso hF (List.mem_cons_of_mem _ hb)).2.1,
    fun x hx p hp ↦ .inr ⟨x, hx, hp⟩⟩
  rcases hp with hp | ⟨b, hb, hp⟩
  · exact ⟨_, List.mem_cons_self, hp⟩
  · exact ⟨b, List.mem_cons_of_mem _ hb, hp⟩

/-- **The blocks the worker's kit names** for the table taken, in a memory that agrees with the
launch's on the shared reads. -/
theorem launch_gBlocks (hL : Layout c) (hso : Sofar c σ (bl ++ own) tb m.dmem) (hF : LNow c r yp ob pg bl own m.dmem)
    {d' : DataMem} (hag : Agree (launchReads c r) d' m.dmem) :
    gBlocksOf (launchReads c r) d' (c.R + 1744#64) r.t = r.gh.blocks r.t := by
  have hst := (launch_gOk hL hso hF).frame hag
  have hex : ∃ gh, Stable (launchReads c r)
      (fun d ↦ GOk (launchReads c r) d (c.R + 1744#64) r.t gh) d' := ⟨r.gh, hst⟩
  unfold gBlocksOf
  rw [dite_eq_left hex]
  exact congrArg (fun h : GPowHdr ↦ h.blocks r.t)
    (gpowAt_uniq (Classical.choose_spec hex).now.1 hst.now.1)

/-! ## The shared reads -/

/-- **`WorkerPre.readsOk`**: the shared reads none of a GOT slot or of `TABLE`'s memory. -/
theorem launch_readsOk (hL : Layout c) (hso : Sofar c σ (bl ++ own) tb m.dmem) (henv : RunEnv c σ tb m.dmem)
    (hg : ∀ p, c.K.reads p → ∀ l ∈ runtimeSyms, ∀ i < 8, p ≠ gotAddr l + BitVec.ofNat 64 i)
    (hF : LNow c r yp ob pg bl own m.dmem) {d' : DataMem}
    (hT : ∀ p, InRange (addrOf tableLabel) tableBytes p → d'.get? p = m.dmem.get? p) :
    ∀ q, launchReads c r q → (∀ l ∈ runtimeSyms, ∀ i < 8, q ≠ gotAddr l + BitVec.ofNat 64 i) ∧
      ∀ tb', DlogTableAt σ d' tb' → ¬ TableMem tb' q := by
  intro q hq
  have hu : ∀ tb', DlogTableAt σ d' tb' → tb = tb' := fun tb' h ↦
    ProverX64V3Clmul.Hints.dlog_unique henv.table.1 h hT
  rcases hq with hq | ⟨x, hx, hq⟩
  · exact ⟨hg q hq, fun tb' h ↦ hu tb' h ▸ (henv.readsOk q hq).2.2.2⟩
  · have hw := hso.wOk q ((launch_gReg hL hso hF hx).2.2 q hq).1
    exact ⟨hw.2.2.2.1, fun tb' h ↦ hu tb' h ▸ hw.2.1⟩

/-! ## The pages -/

/-- The copied pointers' `Vec` at `R + 776`: its pointer, and its block with pages. -/
theorem launch_pv (hF : LNow c r yp ob pg bl own m.dmem) (h0 : 0 < r.pages)
    {hpv : VecHdr} (hv : VecHdrAt m.dmem (c.R + 776#64) hpv r.pages) :
    (hpv.ptr, 8 * hpv.cap.toNat) ∈ own ∧
      (∀ x ∈ r.gh.blocks r.t, Apart hpv.ptr (8 * hpv.cap.toNat) x.1 x.2) ∧
      ∀ q, InRange hpv.ptr (8 * hpv.cap.toNat) q → ¬ c.K.reads q := by
  obtain ⟨pv, hv', hB, -⟩ := hF.copy
  obtain ⟨rfl, -⟩ := SegWalk.vecHdr_unique hv hv'
  exact ⟨(hB h0).1, (hB h0).2.1, (hB h0).2.2.1⟩

/-- **`WorkerPre.pagesOk`** but the worker's stack (`AtLaunch`): at least one page (`h0`), the
pointers apart from the pages, none of their bytes a shared read or a GOT slot's. -/
theorem launch_pagesOk (hL : Layout c) (hso : Sofar c σ (bl ++ own) tb m.dmem)
    (hF : LNow c r yp ob pg bl own m.dmem)
    (hdj : ProverAsm.Statement.TranscriptTier.Disjoint (bl ++ own)) (h0 : 0 < r.pages)
    {hpv : VecHdr} (hv : VecHdrAt m.dmem (c.R + 776#64) hpv r.pages) :
    (∀ i < r.pages, Apart hpv.ptr (8 * r.pages) (pg i) (cellBytes * pageCells)) ∧
      ∀ q, (InRange hpv.ptr (8 * r.pages) q ∨
        ∃ i < r.pages, InRange (pg i) (cellBytes * pageCells) q) →
        AtLaunch c σ m.dmem q ∧ ¬ launchReads c r q ∧
          ∀ l ∈ runtimeSyms, ∀ i < 8, q ≠ gotAddr l + BitVec.ofNat 64 i := by
  obtain ⟨hB, hBg, hBr⟩ := launch_pv hF h0 hv
  have hle : 8 * r.pages ≤ 8 * hpv.cap.toNat := Nat.mul_le_mul_left 8 hv.2.2.2
  have hcross := (List.pairwise_append.mp hdj.2).2.2
  -- a block of the call's off the table taken and the call's shared reads
  have key : ∀ x : Region, x ∈ bl ++ own → (∀ b ∈ r.gh.blocks r.t, Apart x.1 x.2 b.1 b.2) →
      (∀ q, InRange x.1 x.2 q → ¬ c.K.reads q) → ∀ q, InRange x.1 x.2 q →
      AtLaunch c σ m.dmem q ∧ ¬ launchReads c r q ∧
        ∀ l ∈ runtimeSyms, ∀ i < 8, q ≠ gotAddr l + BitVec.ofNat 64 i := by
    intro x hx hg hn q hq
    have hxl := hso.live_of_lv hx
    refine ⟨atLaunch_blk hso hx hq, ?_,
      (hso.wOk q (.inr ⟨x, List.mem_append_right _ hx, hq⟩)).2.2.2.1⟩
    rintro (h | ⟨b, hb, h⟩)
    · exact hn q hq h
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact (hso.live_safe hxl hq).2 (win_stack hso (a := 1744) (n := 648) (by decide) h)
      · exact not_inRange_of_apart' (hg b hb') (hso.apart.2.2 x hxl).2.1
          (launch_gReg hL hso hF hb).1 hq h
  refine ⟨fun i hi ↦ ?_, fun q hq ↦ ?_⟩
  · have h : Apart hpv.ptr (8 * hpv.cap.toNat) (pg i) (cellBytes * pageCells) := Merge.apart_swap (hcross _ (hF.pgs i hi).1 _ hB)
    unfold Apart at h ⊢
    omega
  rcases hq with hq | ⟨i, hi, hq⟩
  · exact key _ (List.mem_append_right _ hB) hBg hBr q (LoopEnv.inRange_mono hle hq)
  · exact key (pg i, pageBytes) (List.mem_append_left _ (hF.pgs i hi).1)
      (fun b hb ↦ hcross _ (hF.pgs i hi).1 b (hF.tableOwn b hb)) (hF.pgs i hi).2 q hq

end Launch

end

end ProverX64V3Clmul.Execute.SegRun.Top.Prep
