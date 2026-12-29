module

public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.WorkerSite
public import ProverX64V3Clmul.Execute.SegWalk.Kit.FromMem

/-!
# `segments::run`'s dispatch (x86-64): what a segment worker reads, at its entry

`LIn` collects the launch's facts (`Orig`, `LCut`, `LNow`, `LaunchKeep`; `LIn.of_ready`: from what the preparation gives); `ChOff` says which bytes
of the launch have not changed at the worker's entry. From them and `AtWorker`, the parts of
`WorkerPre` about the objects the worker reads: the closure's environment, the bounds, the
prediction, the pages, `par_lo`, the cells; `LHdrs`, the headers at the launch (`LIn.hdrs`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Prep

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr VecHdrAt)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg segmentCount)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute.ExecOnce (SegRunPre)
open ProverX64V3Clmul.Execute.SegRun (WorkerEnvAt PredAt ArgsAt RunAt ParLoAt CellAt outBytes
  cellBytes pageCells cellAddr segReads seg0)
open ProverX64V3Clmul.Execute.SegWalk (AgreeAt AgreeAt.of_inRange)
open ProverX64V3Clmul.Execute.WalkMem (pageBytes pageRegs page_mem cell_in_page)

@[expose] public section

/-- **What the workers need of the cut `Launch`** (2006), its fields' texts there. -/
structure LCut [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat) (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (σ : RtState)
    (tb : Option GPowHdr) (st : MachineState) : Prop where
  base : Base c 2006 σ (bl ++ own) tb st
  pass : ∃ v, Pass c s t p n v ∧ yp = (ProverAsm.Model.Segments.execDriver c.plan).prepare v (ProverAsm.Model.Segments.reach p n)
  passE : PassE c p n yp es'
  slots : ∃ it, HeadSlots c it st.data.dmem
  segs : WordAt st.data.dmem (c.R + 72#64) 8 (segmentCount n c.threads)
  env : RunEnv c σ tb st.data.dmem ∧ ArgsEnv c σ st.data.dmem
  wenv : ∃ ob bp : BitVec 64, WorkerEnvAt st.data.dmem (launchEnv c ob bp) (segmentCount n c.threads + 1) ∧
    (ob, outBytes * segmentCount n c.threads) ∈ own ∧ (bp, 8 * (segmentCount n c.threads + 1)) ∈ own ∧
    ∀ j < segmentCount n c.threads + 1, WordAt st.data.dmem (bp + BitVec.ofNat 64 (8 * j)) 8 ((Pass.bs n c.threads).getD j 0)

/-- **The launch's facts**: the entry's that `Sofar` does not carry (`Orig`), the cut (`LCut`), what the workers need beside it for `r` (`LNow`), what the merge
keeps (`LaunchKeep`); `r`'s numbers the model's. -/
structure LIn [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (σ : RtState)
    (tb : Option GPowHdr) (ob : BitVec 64) (pg : Nat → BitVec 64) (r : Fx) (st : MachineState) :
    Prop where
  layout : Layout c
  orig : Orig c
  launch : LCut c s t yp p n es' bl own σ tb st
  now : LNow c r yp ob pg bl own st.data.dmem
  keep : LaunchKeep c yp p n ob pg (c.es0 ++ es') bl own σ tb st.data.dmem
  pages : r.pages = yp.1.pages
  segs : r.segs = segmentCount n c.threads
  table : r.t = yp.1.g
  ow : r.ow = own32 p ((Pass.bs n c.threads).getD 0 0)
    ((Pass.bs n c.threads).getD (segmentCount n c.threads) 0)

/-- **The bytes `Ch` that may have changed since the launch** are none a worker of the segments
`lo..hi` reads or writes: no word of the frame, no constant data, none of the `Run`, no block of the call's but the outputs' and
the pages, no cell of the pages these segments read, none of their outputs. -/
structure ChOff [Host] (c : Ctx) (yp : WalkState GPow) (p : Prediction Arg) (n : Nat)
    (ob : BitVec 64) (pg : Nat → BitVec 64) (lv : List Region) (Ch : BitVec 64 → Prop)
    (lo hi : Nat) : Prop where
  fr : ∀ o, 24 ≤ o → o < 2448 → ¬ Ch (c.R + BitVec.ofNat 64 o)
  const : ∀ q, ConstRead c q → ¬ Ch q
  jt : ∀ q, InRegions SegRun.segJtRegions q → ¬ Ch q
  pools : ∀ q, InRegions SegWalk.segPoolRegions q → ¬ Ch q
  low : ∀ q, InRange (addrOf SegRun.ownLowLabel) 4 q → ¬ Ch q
  run : ∀ q, InRange c.ra 288 q → ¬ Ch q
  blk : ∀ b ∈ lv, b ≠ outBlock c n ob → (∀ i < yp.1.pages, b ≠ (pg i, pageBytes)) →
    ∀ q, InRange b.1 b.2 q → ¬ Ch q
  cell : ∀ j, lo ≤ j → j < hi → ∀ k < pageCells * yp.1.pages,
    segReads (seg0 yp p (Pass.bs n c.threads) j) k = true →
      ∀ q, InRange (cellAddr pg k) cellBytes q → ¬ Ch q
  out : ∀ q, SegRun.Slots ob lo hi q → ¬ Ch q

/-- **The headers of what a worker reads, at the launch** (memory `d`): the prediction's `Vec`s, in
the function's blocks but the outputs'; the pages' pointers' copy; the `Run`'s streams and counts,
in the objects' blocks, the streams' block no page. -/
structure LHdrs [Host] (c : Ctx) (yp : WalkState GPow) (p : Prediction Arg) (n : Nat)
    (ob : BitVec 64) (pg : Nat → BitVec 64) (bl own : List Region) (d : DataMem)
    (hc hd ha hpv hs hcv : VecHdr) (ent : Nat → BitVec 64 × Nat) (pcs : Nat) : Prop where
  pred : PredAt d (c.R + 328#64) hc hd p
  args : ArgsAt d (c.R + 384#64) ha p.args
  predOwn : ∀ b ∈ hc.block 8 ++ hd.block 8 ++ ha.block 48, b ∈ own ∧ b ≠ outBlock c n ob
  pv : VecHdrAt d (c.R + 776#64) hpv yp.1.pages
  pvBlk : (hpv.ptr, 8 * hpv.cap.toNat) ∈ own ∧ (hpv.ptr, 8 * hpv.cap.toNat) ≠ outBlock c n ob
  page : ∀ i < yp.1.pages, WordAt d (hpv.ptr + BitVec.ofNat 64 (8 * i)) 8 (pg i).toNat
  run : RunAt d c.ra hs ent hcv pcs yp.2.1
  entries : ∀ i (hi : i < yp.2.1.streams.size), c.K.Entries d (ent i) yp.2.1.streams[i]
  streamsBl : ∀ b ∈ hs.block 40, b ∈ bl ∧ ∀ i < yp.1.pages, b ≠ (pg i, pageBytes)
  countsBl : ∀ b ∈ hcv.block 4, b ∈ bl

end

public section

/-- Two offsets from `R`. -/
theorem add2 {R a b z : BitVec 64} (h : a + b = z) : R + a + b = R + z := by
  rw [BitVec.add_assoc, h]

/-- A page pointer copied is in the copy's block. -/
theorem LHdrs.pvIn [Host] {c : Ctx} {yp : WalkState GPow} {p : Prediction Arg} {n : Nat} {ob : BitVec 64} {pg : Nat → BitVec 64} {bl own : List Region} {d : DataMem}
    {hc hd ha hpv hs hcv : VecHdr} {ent : Nat → BitVec 64 × Nat} {pcs : Nat} (hH : LHdrs c yp p n ob pg bl own d hc hd ha hpv hs hcv ent pcs) {q : BitVec 64}
    (h : InRange hpv.ptr (8 * yp.1.pages) q) : InRange hpv.ptr (8 * hpv.cap.toNat) q :=
  LoopEnv.inRange_mono (Nat.mul_le_mul_left 8 hH.pv.2.2.2) h

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ σ1 : RtState}
  {tb : Option GPowHdr} {ob : BitVec 64} {pg : Nat → BitVec 64} {r : Fx} {st : MachineState}
  {Ch : BitVec 64 → Prop} {segs S lo hi : Nat} {m : MachineData} {d : DataMem}
  {hc hd ha hpv hs hcv : VecHdr} {ent : Nat → BitVec 64 × Nat} {pcs : Nat}
  {rt : Runtime} {P : BitVec 64 → Prop} {Lv : List Region}

/-! ## Words -/

/-- **The frame from `R + 24` is the same** in two memories. -/
@[expose] def FrSame (c : Ctx) (d d' : DataMem) : Prop :=
  ∀ o, 24 ≤ o → o < 2448 → d'.get? (c.R + BitVec.ofNat 64 o) = d.get? (c.R + BitVec.ofNat 64 o)

/-- A window of the frame from `R + 24`. -/
theorem FrSame.fa {d' : DataMem} (h : FrSame c d d') (o N : Nat) (h1 : 24 ≤ o) (h2 : o + N ≤ 2448) :
    AgreeAt d d' (c.R + BitVec.ofNat 64 o) N := fun i hi ↦ by
  rw [win_add]
  exact h _ (by omega) (by omega)

theorem FrSame.fw {d' : DataMem} (h : FrSame c d d') {a : BitVec 64} {k v : Nat} (hw : WordAt d a k v) (o : Nat)
    (e : a = c.R + BitVec.ofNat 64 o) (h1 : 24 ≤ o) (h2 : o + k ≤ 2448) : WordAt d' a k v := by
  subst e
  exact hw.of_agree (h.fa o k h1 h2)

/-- **The closure's environment** where the frame is the same. -/
theorem FrSame.env {d' : DataMem} (H : FrSame c d d') {bp : BitVec 64} {len : Nat} (h : WorkerEnvAt d (launchEnv c ob bp) len) :
    WorkerEnvAt d' (launchEnv c ob bp) len where
  env := H.fw h.env 448 rfl (by decide) (by decide)
  op := H.fw h.op 1704 rfl (by decide) (by decide)
  base := H.fw h.base 704 rfl (by decide) (by decide)
  dc := H.fw h.dc 1712 (add2 rfl) (by decide) (by decide)
  bp := H.fw h.bp 1024 rfl (by decide) (by decide)
  len := H.fw h.len 1032 (add2 rfl) (by decide) (by decide)
  pr := H.fw h.pr 1040 (add2 rfl) (by decide) (by decide)
  pv := H.fw h.pv 1048 (add2 rfl) (by decide) (by decide)
  plo := H.fw h.plo 1056 (add2 rfl) (by decide) (by decide)
  ga := H.fw h.ga 1064 (add2 rfl) (by decide) (by decide)
  sv := H.fw h.sv 1072 (add2 rfl) (by decide) (by decide)
  cv := H.fw h.cv 1080 (add2 rfl) (by decide) (by decide)
  pl := H.fw h.pl 1088 (add2 rfl) (by decide) (by decide)

/-- **`par_lo`** where the frame is the same. -/
theorem FrSame.parLo {d' : DataMem} (H : FrSame c d d') {v : Nat} (h : ParLoAt d (c.R + 768#64) v) : ParLoAt d' (c.R + 768#64) v := by
  rcases h with ⟨a, b⟩ | ⟨x, a, b⟩
  · exact .inl ⟨H.fw a 768 rfl (by decide) (by decide), H.fw b 772 (add2 rfl) (by decide) (by decide)⟩
  · exact .inr ⟨x, H.fw a 768 rfl (by decide) (by decide), b⟩

/-- **The frame from `R + 24` at the worker's entry** is the launch's. -/
theorem AtWorker.fr (H : AtWorker c rt P Lv σ tb d Ch segs S σ1 m) (hf : ∀ o, 24 ≤ o → o < 2448 → ¬ Ch (c.R + BitVec.ofNat 64 o)) : FrSame c d m.dmem :=
  fun o h1 h2 ↦ H.frame o h1 h2 (hf o h1 h2)

/-- **The launch's facts from the preparation's** (`Prep.ready_toLaunch`), whatever it started from: `r` is `fxOf`'s. -/
theorem LIn.of_ready {σ0 : RtState} {d0 : DataMem} {lv0 bl0 : List Region} {it bp : BitVec 64} {hm : WalkMem.MemHdrs} (hL : Layout c)
    (h0 : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0) (hLa : Launch c s t yp p n es' bl own σ tb st)
    (hr : FxOk c (fxOf σ0 d0 lv0 tb it bp hm yp p n c.threads) yp (c.es0 ++ es') bl0)
    (hF : LaunchFacts c (fxOf σ0 d0 lv0 tb it bp hm yp p n c.threads) yp (c.es0 ++ es') ob pg bl own σ st.data)
    (hK : LaunchKeep c yp p n ob pg (c.es0 ++ es') bl own σ tb st.data.dmem) :
    LIn c s t yp p n es' bl own σ tb ob pg (fxOf σ0 d0 lv0 tb it bp hm yp p n c.threads) st :=
  ⟨hL, .of_pre h0, ⟨hLa.base, hLa.pass, hLa.passE, hLa.slots, hLa.segs, hLa.env, hLa.wenv⟩, .of_facts hL hr hF, hK, rfl, rfl, rfl, rfl⟩

/-- **The segment workers' constant pools at the launch.** -/
theorem LIn.poolsRo (L : LIn c s t yp p n es' bl own σ tb ob pg r st)
    (hch : ∀ q, InRegions SegWalk.segPoolRegions q → ¬ Ch q) :
    PoolsRo c σ tb st.data.dmem (bl ++ own) Ch :=
  poolsRo_of L.orig L.launch.base.sofar (fun q hq ↦ (L.launch.base.sofar.image q (pool_ro hq)).2.1) hch

/-! ## The call's blocks -/

theorem LIn.sofar (L : LIn c s t yp p n es' bl own σ tb ob pg r st) :
    Sofar c σ (bl ++ own) tb st.data.dmem := L.launch.base.sofar

/-- A page is a block of the objects'. -/
theorem LIn.page_bl (L : LIn c s t yp p n es' bl own σ tb ob pg r st) {i : Nat}
    (hi : i < yp.1.pages) : (pg i, pageBytes) ∈ bl :=
  (L.now.pgs i (by rw [L.pages]; exact hi)).1

/-- A block of the function's is no page. -/
theorem LIn.own_not_page (L : LIn c s t yp p n es' bl own σ tb ob pg r st) {b : Region}
    (hb : b ∈ own) : ∀ i < yp.1.pages, b ≠ (pg i, pageBytes) := fun i hi e ↦ by
  have h := (List.pairwise_append.mp L.keep.keep.disj.2).2.2 _ (L.page_bl hi) b hb
  rw [e] at h
  exact not_apart_self (x := (pg i, pageBytes)) (by show 0 < pageBytes; decide) h

/-- **A block of the function's but the outputs'** is as at the launch. -/
theorem AtWorker.own_eq (H : AtWorker c rt P Lv σ tb st.data.dmem Ch segs S σ1 m)
    (L : LIn c s t yp p n es' bl own σ tb ob pg r st)
    (hC : ChOff c yp p n ob pg (bl ++ own) Ch lo hi) {b : Region} (hb : b ∈ own)
    (hne : b ≠ outBlock c n ob) {q : BitVec 64} (hq : InRange b.1 b.2 q) :
    m.dmem.get? q = st.data.dmem.get? q :=
  H.same q (L.sofar.live_safe (L.sofar.live_of_lv (List.mem_append_right _ hb)) hq)
    (hC.blk b (List.mem_append_right _ hb) hne (L.own_not_page hb) q hq)

/-- An element of a `Vec` in blocks of the function's but the outputs'. -/
theorem AtWorker.vec_eq (H : AtWorker c rt P Lv σ tb st.data.dmem Ch segs S σ1 m)
    (L : LIn c s t yp p n es' bl own σ tb ob pg r st)
    (hC : ChOff c yp p n ob pg (bl ++ own) Ch lo hi) {a : BitVec 64} {h : VecHdr} {len size : Nat}
    (hv : VecHdrAt st.data.dmem a h len) (hb : ∀ b ∈ h.block size, b ∈ own)
    (hne : ∀ b ∈ h.block size, b ≠ outBlock c n ob) {i : Nat} (hi' : i < len) :
    AgreeAt st.data.dmem m.dmem (h.ptr + BitVec.ofNat 64 (size * i)) size := fun k hk ↦ by
  obtain ⟨b, hbm, hin⟩ := vec_elem_in hv hi' hk
  exact H.own_eq L hC (hb b hbm) (hne b hbm) hin

/-- A block of the objects' is not the outputs'. -/
theorem LIn.bl_ne_out (L : LIn c s t yp p n es' bl own σ tb ob pg r st) {b : Region}
    (hb : b ∈ bl) : b ≠ outBlock c n ob := fun e ↦ by
  have h := (List.pairwise_append.mp L.keep.keep.disj.2).2.2 b hb _ L.keep.keep.out
  have h2 := L.now.segs2
  rw [L.segs] at h2
  rw [e] at h
  exact not_apart_self (x := outBlock c n ob)
    (by show 0 < 584 * segmentCount n c.threads; omega) h

/-- The launch's memory has a page. -/
theorem LIn.pages_pos (L : LIn c s t yp p n es' bl own σ tb ob pg r st) : 0 < yp.1.pages := by
  obtain ⟨v, -, hyp⟩ := L.launch.pass
  have h : ProverAsm.Model.Segments.reach p n / 65536 + 1 ≤ yp.1.pages := by
    subst hyp
    exact Nat.le_max_right _ _
  exact Nat.lt_of_lt_of_le (Nat.succ_pos _) h

/-- **The headers at the launch.** -/
theorem LIn.hdrs (L : LIn c s t yp p n es' bl own σ tb ob pg r st) :
    ∃ hc hd ha hpv hs hcv ent pcs,
      LHdrs c yp p n ob pg bl own st.data.dmem hc hd ha hpv hs hcv ent pcs := by
  have h0 := L.pages_pos
  obtain ⟨hc, hd, ha, hP, hA, h1, h2, h3, hne⟩ := L.keep.keep.pred
  obtain ⟨hm, hs, ent, hcv, pcs, rh, hk, hM, hRun, hE, -, -, -, -, hbl, -⟩ := L.keep.objs
  obtain ⟨pv, hpv, hB, hw⟩ := L.now.copy
  rw [L.pages] at hpv hB hw
  obtain ⟨hBo, -, -, hap⟩ := hB h0
  have hpw := (List.pairwise_append.mp L.keep.keep.disj.2).1
  rw [hbl] at hpw
  refine ⟨hc, hd, ha, pv, hs, hcv, ent, pcs, {
    pred := hP
    args := hA
    predOwn := fun b hb ↦ ⟨?_, hne b hb⟩
    pv := hpv
    pvBlk := ⟨hBo, fun e ↦ ?_⟩
    page := hw
    run := hRun
    entries := fun i hi ↦ (hE i hi).1
    streamsBl := fun b hb ↦ ⟨?_, fun i hi e ↦ ?_⟩
    countsBl := fun b hb ↦ ?_ }⟩
  · rcases List.mem_append.mp hb with hb | hb
    · exact (List.mem_append.mp hb).elim (fun h ↦ h1 h) fun h ↦ h2 h
    · exact h3 hb
  · have hcap := hpv.2.2.2
    rw [L.segs, show ob = pv.ptr from (congrArg Prod.fst e).symm,
      show 584 * segmentCount n c.threads = 8 * pv.cap.toNat from (congrArg Prod.snd e).symm] at hap
    exact not_apart_self (x := (pv.ptr, 8 * pv.cap.toNat)) (by show 0 < 8 * pv.cap.toNat; omega) hap
  · rw [hbl]
    simp only [List.mem_append]
    exact .inl (.inl (.inl (.inr hb)))
  · -- a page is among the `Mem`'s blocks, apart from the streams'
    have hpage : (pg i, pageBytes) ∈ hm.blocks (gless yp.1) := by
      rw [show pg i = hm.pg i from pg_eq (x := gless yp.1) hM.full L.keep.pages i hi]
      exact (hm.blocks_perm (gless yp.1)).mem_iff.mpr (List.mem_append_left _
        (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
    have h := (List.pairwise_append.mp (List.pairwise_append.mp (List.pairwise_append.mp
      (List.pairwise_append.mp hpw).1).1).1).2.2 _ hpage b hb
    rw [e] at h
    exact not_apart_self (x := (pg i, pageBytes)) (by show 0 < pageBytes; decide) h
  · rw [hbl]
    simp only [List.mem_append]
    exact .inl (.inl (.inr hb))

/-! ## The bounds -/

omit [Host] in
/-- There are `segs + 1` bounds. -/
theorem bs_len [Kraken.Labels] (n threads : Nat) :
    (Pass.bs n threads).length = segmentCount n threads + 1 := by
  simp only [Pass.bs, ProverAsm.Model.Segments.bounds, List.length_map, List.length_range]

/-- **The bounds at the launch**, in a block of the function's that is not the outputs'. -/
theorem LIn.bounds (L : LIn c s t yp p n es' bl own σ tb ob pg r st) :
    (r.bp, 8 * (segmentCount n c.threads + 1)) ∈ own ∧
    (r.bp, 8 * (segmentCount n c.threads + 1)) ≠ outBlock c n ob ∧
    ∀ j < segmentCount n c.threads + 1, WordAt st.data.dmem (r.bp + BitVec.ofNat 64 (8 * j)) 8
      ((Pass.bs n c.threads).getD j 0) := by
  obtain ⟨ob', bp', henv, -, hbm, hw⟩ := L.launch.wenv
  have e1 : WordAt st.data.dmem (c.R + 1024#64) 8 bp'.toNat := henv.bp
  have e2 : WordAt st.data.dmem (c.R + 1024#64) 8 r.bp.toNat := L.now.env.bp
  obtain rfl : bp' = r.bp := BitVec.eq_of_toNat_eq (e1.2.symm.trans e2.2)
  refine ⟨hbm, fun e ↦ ?_, hw⟩
  have e' : 8 * (segmentCount n c.threads + 1) = 584 * segmentCount n c.threads :=
    congrArg Prod.snd e
  omega

/-- **The bounds at the worker's entry.** -/
theorem AtWorker.bounds (H : AtWorker c rt P Lv σ tb st.data.dmem Ch segs S σ1 m)
    (L : LIn c s t yp p n es' bl own σ tb ob pg r st)
    (hC : ChOff c yp p n ob pg (bl ++ own) Ch lo hi) :
    ∀ i (hi : i < (Pass.bs n c.threads).length),
      WordAt m.dmem (r.bp + BitVec.ofNat 64 (8 * i)) 8 (Pass.bs n c.threads)[i] := by
  obtain ⟨hbm, hne, hw⟩ := L.bounds
  intro i hi
  have hi' : i < segmentCount n c.threads + 1 := Nat.lt_of_lt_of_eq hi (bs_len n c.threads)
  have h := hw i hi'
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at h
  refine h.of_agree fun k hk ↦ H.own_eq L hC hbm hne ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_base_add (show 8 * i + k < 8 * (segmentCount n c.threads + 1) by omega)

/-! ## The prediction -/

/-- **The prediction and its arguments at the worker's entry.** -/
theorem AtWorker.pred (H : AtWorker c rt P Lv σ tb st.data.dmem Ch segs S σ1 m)
    (L : LIn c s t yp p n es' bl own σ tb ob pg r st)
    (hC : ChOff c yp p n ob pg (bl ++ own) Ch lo hi)
    (hH : LHdrs c yp p n ob pg bl own st.data.dmem hc hd ha hpv hs hcv ent pcs) :
    PredAt m.dmem (c.R + 328#64) hc hd p ∧ ArgsAt m.dmem (c.R + 328#64 + 56#64) ha p.args := by
  have h1 : ∀ b ∈ hc.block 8, b ∈ own ∧ b ≠ outBlock c n ob := fun b hb ↦
    hH.predOwn b (List.mem_append_left _ (List.mem_append_left _ hb))
  have h2 : ∀ b ∈ hd.block 8, b ∈ own ∧ b ≠ outBlock c n ob := fun b hb ↦
    hH.predOwn b (List.mem_append_left _ (List.mem_append_right _ hb))
  have h3 : ∀ b ∈ ha.block 48, b ∈ own ∧ b ≠ outBlock c n ob := fun b hb ↦
    hH.predOwn b (List.mem_append_right _ hb)
  refine ⟨hH.pred.agree ((H.fr hC.fr).fa 328 96 (by decide) (by decide))
    (fun i hi ↦ H.vec_eq L hC hH.pred.cursors (fun b hb ↦ (h1 b hb).1) (fun b hb ↦ (h1 b hb).2) hi)
    fun i hi ↦ H.vec_eq L hC hH.pred.dcurs (fun b hb ↦ (h2 b hb).1) (fun b hb ↦ (h2 b hb).2) hi, ?_⟩
  rw [show c.R + 328#64 + 56#64 = c.R + 384#64 from add2 rfl]
  exact hH.args.agree ((H.fr hC.fr).fa 384 24 (by decide) (by decide)) fun i hi ↦
    H.vec_eq L hC hH.args.hdr (fun b hb ↦ (h3 b hb).1) (fun b hb ↦ (h3 b hb).2) hi

/-! ## The pages and `par_lo` -/

/-- **The copied page pointers at the worker's entry**: the `Vec` at `R + 776`. -/
theorem AtWorker.pagesVec (H : AtWorker c rt P Lv σ tb st.data.dmem Ch segs S σ1 m)
    (L : LIn c s t yp p n es' bl own σ tb ob pg r st)
    (hC : ChOff c yp p n ob pg (bl ++ own) Ch lo hi)
    (hH : LHdrs c yp p n ob pg bl own st.data.dmem hc hd ha hpv hs hcv ent pcs) :
    VecHdrAt m.dmem (c.R + 776#64) hpv yp.1.pages ∧
      ∀ i < yp.1.pages, WordAt m.dmem (hpv.ptr + BitVec.ofNat 64 (8 * i)) 8 (pg i).toNat := by
  refine ⟨SegWalk.VecHdrAt.agree hH.pv ((H.fr hC.fr).fa 776 24 (by decide) (by decide)), fun i hi ↦
    (hH.page i hi).of_agree fun k hk ↦ H.own_eq L hC hH.pvBlk.1 hH.pvBlk.2 ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_base_add (show 8 * i + k < 8 * hpv.cap.toNat by have := hH.pv.2.2.2; omega)

/-- **`Prediction::own`'s four `u32` give the model's `par_lo`** where every start fits its `u32`s. -/
theorem parLo32_fit {n threads : Nat} (hst : StartsFit p (Pass.bs n threads)) :
    parLo32 (own32 p ((Pass.bs n threads).getD 0 0) ((Pass.bs n threads).getD (segmentCount n threads) 0)) = ProverAsm.Model.Segments.parLo p (Pass.bs n threads) := by
  have mem : ∀ j ≤ segmentCount n threads, (Pass.bs n threads).getD j 0 ∈ Pass.bs n threads := fun j hj ↦ by
    have hl : j < (Pass.bs n threads).length := by rw [bs_len]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
    exact List.getElem_mem hl
  have h0 := hst _ (mem 0 (Nat.zero_le _))
  have h1 := hst _ (mem _ (Nat.le_refl _))
  exact parLo32_eq p n (segmentCount n threads) h0.1 h1.1 h0.2 h1.2

/-- **`par_lo` at the worker's entry** is the model's. -/
theorem AtWorker.parLo (H : AtWorker c rt P Lv σ tb st.data.dmem Ch segs S σ1 m)
    (L : LIn c s t yp p n es' bl own σ tb ob pg r st) (hf : ∀ o, 24 ≤ o → o < 2448 → ¬ Ch (c.R + BitVec.ofNat 64 o)) :
    ParLoAt m.dmem (c.R + 768#64) (ProverAsm.Model.Segments.parLo p (Pass.bs n c.threads)) := by
  have h := L.now.parLo
  rw [L.ow, parLo32_fit L.keep.keep.fit.1] at h
  exact (H.fr hf).parLo h

/-! ## The cells -/

/-- **A cell the worker's segments read** holds the run's, at its entry. -/
theorem AtWorker.cells (H : AtWorker c rt P Lv σ tb st.data.dmem Ch segs S σ1 m)
    (L : LIn c s t yp p n es' bl own σ tb ob pg r st)
    (hC : ChOff c yp p n ob pg (bl ++ own) Ch lo hi) {j : Nat} (h1 : lo ≤ j) (h2 : j < hi) {k : Nat}
    (hk : k < pageCells * yp.1.pages)
    (hrd : segReads (seg0 yp p (Pass.bs n c.threads) j) k = true) :
    CellAt m.dmem (cellAddr pg k) (yp.1.cells k) := by
  refine SegWalk.CellAt.agree (L.keep.cellAt hk) (AgreeAt.of_inRange fun q hq ↦ ?_)
  obtain ⟨b, hb, hin⟩ := L.keep.cell_in hk hq
  exact H.same q (L.sofar.live_safe (L.sofar.live_of_lv hb) hin) (hC.cell j h1 h2 k hk hrd q hq)

end

end ProverX64V3Clmul.Execute.SegRun.Top.Prep
