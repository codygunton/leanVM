module

public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.WorkerSite
public import ProverX64V3Clmul.Execute.SegWalk.Kit.FromMem

/-!
# `segments::run`'s dispatch (x86-64): what a segment worker reads, at its entry

`LIn` collects the launch's facts (`Launch`, `LaunchFacts`, `LaunchKeep`); `ChOff` says which bytes
of the launch have not changed at the worker's entry. From them and `AtWorker`, the parts of
`WorkerPre` about the objects the worker reads: the closure's environment, the bounds, the
prediction, the pages, `par_lo`, the run's streams and counts, the cells.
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
  cellBytes pageCells cellAddr segReads seg0 StreamAt)
open ProverX64V3Clmul.Execute.SegWalk (AgreeAt AgreeAt.of_inRange StreamNameIn)
open ProverX64V3Clmul.Execute.WalkMem (pageBytes pageRegs page_mem cell_in_page)

@[expose] public section

/-- **The launch's facts**: the cut (`Launch`), what part (b) gives beside it for `r` (`FxOk`,
`LaunchFacts`), what the merge keeps (`LaunchKeep`); `r`'s numbers the model's. -/
structure LIn [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (bl0 bl own : List Region) (σ : RtState)
    (tb : Option GPowHdr) (ob : BitVec 64) (pg : Nat → BitVec 64) (r : Fx) (st : MachineState) :
    Prop where
  layout : Layout c
  pre0 : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0
  launch : Launch c s t yp p n es' bl own σ tb st
  fx : FxOk c r yp (c.es0 ++ es') bl0
  facts : LaunchFacts c r yp (c.es0 ++ es') ob pg bl own σ st.data
  keep : LaunchKeep c yp p n ob pg (c.es0 ++ es') bl own σ tb st.data.dmem
  pages : r.pages = yp.1.pages
  segs : r.segs = segmentCount n c.threads
  table : r.t = yp.1.g
  tb : r.tb = tb
  ow : r.ow = own32 p ((Pass.bs n c.threads).getD 0 0)
    ((Pass.bs n c.threads).getD (segmentCount n c.threads) 0)

/-- **The bytes `Ch` that may have changed since the launch** are none a worker of the segments
`lo..hi` reads: no constant data, none of the `Run`, no block of the call's but the outputs' and
the pages, no cell of the pages these segments read. -/
structure ChOff [Host] (c : Ctx) (yp : WalkState GPow) (p : Prediction Arg) (n : Nat)
    (ob : BitVec 64) (pg : Nat → BitVec 64) (lv : List Region) (Ch : BitVec 64 → Prop)
    (lo hi : Nat) : Prop where
  const : ∀ q, ConstRead c q → ¬ Ch q
  jt : ∀ q, InRegions SegRun.segJtRegions q → ¬ Ch q
  pools : ∀ q, InRegions SegWalk.segPoolRegions q → ¬ Ch q
  run : ∀ q, InRange c.ra 288 q → ¬ Ch q
  blk : ∀ b ∈ lv, b ≠ outBlock c n ob → (∀ i < yp.1.pages, b ≠ (pg i, pageBytes)) →
    ∀ q, InRange b.1 b.2 q → ¬ Ch q
  cell : ∀ j, lo ≤ j → j < hi → ∀ k < pageCells * yp.1.pages,
    segReads (seg0 yp p (Pass.bs n c.threads) j) k = true →
      ∀ q, InRange (cellAddr pg k) cellBytes q → ¬ Ch q

end

public section

/-- Two offsets from `R`. -/
theorem add2 {R a b z : BitVec 64} (h : a + b = z) : R + a + b = R + z := by
  rw [BitVec.add_assoc, h]

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl0 bl own : List Region} {σ σ1 : RtState}
  {tb : Option GPowHdr} {ob : BitVec 64} {pg : Nat → BitVec 64} {r : Fx} {st : MachineState}
  {Ch : BitVec 64 → Prop} {segs S lo hi : Nat} {m : MachineData} {d : DataMem}

/-! ## Words -/

/-- **A word of the frame from `R + 24`** is the launch's at the worker's entry. -/
theorem AtWorker.fw (H : AtWorker c σ tb d Ch segs S σ1 m) {a : BitVec 64} {k v : Nat}
    (h : WordAt d a k v) (o : Nat) (e : a = c.R + BitVec.ofNat 64 o) (h1 : 24 ≤ o)
    (h2 : o + k ≤ 2448) : WordAt m.dmem a k v := by
  subst e
  exact h.of_agree fun i hi ↦ by
    rw [win_add]
    exact H.frame _ (by omega) (by omega)

/-- A window of the frame from `R + 24`. -/
theorem AtWorker.fa (H : AtWorker c σ tb d Ch segs S σ1 m) (o N : Nat) (h1 : 24 ≤ o)
    (h2 : o + N ≤ 2448) : AgreeAt d m.dmem (c.R + BitVec.ofNat 64 o) N := fun i hi ↦ by
  rw [win_add]
  exact H.frame _ (by omega) (by omega)

/-- **The closure's environment at the worker's entry.** -/
theorem AtWorker.env (H : AtWorker c σ tb d Ch segs S σ1 m) {bp : BitVec 64} {len : Nat}
    (h : WorkerEnvAt d (launchEnv c ob bp) len) : WorkerEnvAt m.dmem (launchEnv c ob bp) len where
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

/-- **The segment workers' constant pools at the launch.** -/
theorem LIn.poolsRo (L : LIn c s t yp p n es' bl0 bl own σ tb ob pg r st)
    (hch : ∀ q, InRegions SegWalk.segPoolRegions q → ¬ Ch q) :
    PoolsRo c σ tb st.data.dmem (bl ++ own) Ch :=
  poolsRo_of L.pre0 L.launch.base.sofar (fun q hq ↦ L.tb ▸ L.facts.poolsTable q hq) hch

/-! ## The call's blocks -/

theorem LIn.sofar (L : LIn c s t yp p n es' bl0 bl own σ tb ob pg r st) :
    Sofar c σ (bl ++ own) tb st.data.dmem := L.launch.base.sofar

/-- A page is a block of the objects'. -/
theorem LIn.page_bl (L : LIn c s t yp p n es' bl0 bl own σ tb ob pg r st) {i : Nat}
    (hi : i < yp.1.pages) : (pg i, pageBytes) ∈ bl :=
  (L.facts.pgs i (by rw [L.pages]; exact hi)).1

/-- A block of the function's is no page. -/
theorem LIn.own_not_page (L : LIn c s t yp p n es' bl0 bl own σ tb ob pg r st) {b : Region}
    (hb : b ∈ own) : ∀ i < yp.1.pages, b ≠ (pg i, pageBytes) := fun i hi e ↦ by
  have h := (List.pairwise_append.mp L.keep.keep.disj.2).2.2 _ (L.page_bl hi) b hb
  rw [e] at h
  exact not_apart_self (x := (pg i, pageBytes)) (by show 0 < pageBytes; decide) h

/-- **A block of the function's but the outputs'** is as at the launch. -/
theorem AtWorker.own_eq (H : AtWorker c σ tb st.data.dmem Ch segs S σ1 m)
    (L : LIn c s t yp p n es' bl0 bl own σ tb ob pg r st)
    (hC : ChOff c yp p n ob pg (bl ++ own) Ch lo hi) {b : Region} (hb : b ∈ own)
    (hne : b ≠ outBlock c n ob) {q : BitVec 64} (hq : InRange b.1 b.2 q) :
    m.dmem.get? q = st.data.dmem.get? q :=
  H.same q (L.sofar.live_safe (L.sofar.live_of_lv (List.mem_append_right _ hb)) hq)
    (hC.blk b (List.mem_append_right _ hb) hne (L.own_not_page hb) q hq)

/-- An element of a `Vec` in blocks of the function's but the outputs'. -/
theorem AtWorker.vec_eq (H : AtWorker c σ tb st.data.dmem Ch segs S σ1 m)
    (L : LIn c s t yp p n es' bl0 bl own σ tb ob pg r st)
    (hC : ChOff c yp p n ob pg (bl ++ own) Ch lo hi) {a : BitVec 64} {h : VecHdr} {len size : Nat}
    (hv : VecHdrAt st.data.dmem a h len) (hb : ∀ b ∈ h.block size, b ∈ own)
    (hne : ∀ b ∈ h.block size, b ≠ outBlock c n ob) {i : Nat} (hi' : i < len) :
    AgreeAt st.data.dmem m.dmem (h.ptr + BitVec.ofNat 64 (size * i)) size := fun k hk ↦ by
  obtain ⟨b, hbm, hin⟩ := vec_elem_in hv hi' hk
  exact H.own_eq L hC (hb b hbm) (hne b hbm) hin

/-! ## The bounds -/

omit [Host] in
/-- There are `segs + 1` bounds. -/
theorem bs_len [Kraken.Labels] (n threads : Nat) :
    (Pass.bs n threads).length = segmentCount n threads + 1 := by
  simp only [Pass.bs, ProverAsm.Model.Segments.bounds, List.length_map, List.length_range]

/-- **The bounds at the worker's entry**, in their block. -/
theorem AtWorker.bounds (H : AtWorker c σ tb st.data.dmem Ch segs S σ1 m)
    (L : LIn c s t yp p n es' bl0 bl own σ tb ob pg r st)
    (hC : ChOff c yp p n ob pg (bl ++ own) Ch lo hi) :
    (r.bp, 8 * (Pass.bs n c.threads).length) ∈ own ∧
    ∀ i (hi : i < (Pass.bs n c.threads).length),
      WordAt m.dmem (r.bp + BitVec.ofNat 64 (8 * i)) 8 (Pass.bs n c.threads)[i] := by
  obtain ⟨ob', bp', henv, -, hbm, hw⟩ := L.launch.wenv
  have e1 : WordAt st.data.dmem (c.R + 1024#64) 8 bp'.toNat := henv.bp
  have e2 : WordAt st.data.dmem (c.R + 1024#64) 8 r.bp.toNat := L.facts.env.bp
  obtain rfl : bp' = r.bp := BitVec.eq_of_toNat_eq (e1.2.symm.trans e2.2)
  have hne : (r.bp, 8 * (segmentCount n c.threads + 1)) ≠ outBlock c n ob := fun e ↦ by
    have e' : 8 * (segmentCount n c.threads + 1) = 584 * segmentCount n c.threads :=
      congrArg Prod.snd e
    omega
  refine ⟨by rw [bs_len]; exact hbm, fun i hi ↦ ?_⟩
  have hi' : i < segmentCount n c.threads + 1 := Nat.lt_of_lt_of_eq hi (bs_len n c.threads)
  have h := hw i hi'
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at h
  refine h.of_agree fun k hk ↦ H.own_eq L hC hbm hne ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_base_add (show 8 * i + k < 8 * (segmentCount n c.threads + 1) by omega)

/-! ## The prediction -/

/-- **The prediction and its arguments at the worker's entry**, their `Vec`s in the function's
blocks. -/
theorem AtWorker.pred (H : AtWorker c σ tb st.data.dmem Ch segs S σ1 m)
    (L : LIn c s t yp p n es' bl0 bl own σ tb ob pg r st)
    (hC : ChOff c yp p n ob pg (bl ++ own) Ch lo hi) :
    ∃ hc hd ha, PredAt st.data.dmem (c.R + 328#64) hc hd p ∧
      ArgsAt st.data.dmem (c.R + 384#64) ha p.args ∧ (∀ b ∈ hc.block 8, b ∈ own) ∧
      (∀ b ∈ hd.block 8, b ∈ own) ∧ (∀ b ∈ ha.block 48, b ∈ own) ∧
      PredAt m.dmem (c.R + 328#64) hc hd p ∧ ArgsAt m.dmem (c.R + 328#64 + 56#64) ha p.args := by
  obtain ⟨hc, hd, ha, hP, hA, h1, h2, h3, hne⟩ := L.keep.keep.pred
  have hn1 : ∀ b ∈ hc.block 8, b ≠ outBlock c n ob := fun b hb ↦
    hne b (List.mem_append_left _ (List.mem_append_left _ hb))
  have hn2 : ∀ b ∈ hd.block 8, b ≠ outBlock c n ob := fun b hb ↦
    hne b (List.mem_append_left _ (List.mem_append_right _ hb))
  have hn3 : ∀ b ∈ ha.block 48, b ≠ outBlock c n ob := fun b hb ↦ hne b (List.mem_append_right _ hb)
  refine ⟨hc, hd, ha, hP, hA, fun b hb ↦ h1 hb, fun b hb ↦ h2 hb, fun b hb ↦ h3 hb,
    hP.agree (H.fa 328 96 (by decide) (by decide))
      (fun i hi ↦ H.vec_eq L hC hP.cursors (fun b hb ↦ h1 hb) hn1 hi)
      fun i hi ↦ H.vec_eq L hC hP.dcurs (fun b hb ↦ h2 hb) hn2 hi, ?_⟩
  rw [show c.R + 328#64 + 56#64 = c.R + 384#64 from add2 rfl]
  exact hA.agree (H.fa 384 24 (by decide) (by decide)) fun i hi ↦
    H.vec_eq L hC hA.hdr (fun b hb ↦ h3 hb) hn3 hi

/-! ## The pages and `par_lo` -/

/-- **The copied page pointers at the worker's entry**: the `Vec` at `R + 776`. -/
theorem AtWorker.pagesVec (H : AtWorker c σ tb st.data.dmem Ch segs S σ1 m)
    (L : LIn c s t yp p n es' bl0 bl own σ tb ob pg r st)
    (hC : ChOff c yp p n ob pg (bl ++ own) Ch lo hi) :
    ∃ hpv : VecHdr, VecHdrAt st.data.dmem (c.R + 776#64) hpv yp.1.pages ∧
      VecHdrAt m.dmem (c.R + 776#64) hpv yp.1.pages ∧
      ∀ i < yp.1.pages, WordAt m.dmem (hpv.ptr + BitVec.ofNat 64 (8 * i)) 8 (pg i).toNat := by
  obtain ⟨pp, h776, h784, h792, hB, hw⟩ := L.facts.copy
  have hap := L.facts.outCopy pp h784
  rw [L.pages] at h776 h792 hB hw hap
  have hlt : yp.1.pages < 2 ^ 64 := by
    rw [← h776.2]
    exact (ProverAsm.Runtime.wordOf_lt_pow _ _ 8).trans_eq (by norm_num)
  have ecap : (BitVec.ofNat 64 yp.1.pages).toNat = yp.1.pages := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have e8 : c.R + 776#64 + 8#64 = c.R + 784#64 := add2 rfl
  have e16 : c.R + 776#64 + 16#64 = c.R + 792#64 := add2 rfl
  refine ⟨⟨BitVec.ofNat 64 yp.1.pages, pp⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, fun i hi ↦ ?_⟩
  · show WordAt _ _ 8 (BitVec.ofNat 64 yp.1.pages).toNat
    rw [ecap]
    exact h776
  · rw [e8]
    exact h784
  · rw [e16]
    exact h792
  · exact Nat.le_of_eq ecap.symm
  · show WordAt _ _ 8 (BitVec.ofNat 64 yp.1.pages).toNat
    rw [ecap]
    exact H.fw h776 776 rfl (by decide) (by decide)
  · rw [e8]
    exact H.fw h784 784 rfl (by decide) (by decide)
  · rw [e16]
    exact H.fw h792 792 rfl (by decide) (by decide)
  · exact Nat.le_of_eq ecap.symm
  · have hbP : (pp, 8 * yp.1.pages) ∈ pagesBlk yp.1.pages pp := by
      unfold pagesBlk
      rw [ite_eq_right (by omega)]
      exact List.mem_singleton_self _
    have hbm : (pp, 8 * yp.1.pages) ∈ own := (hB _ hbP).1
    have hne : (pp, 8 * yp.1.pages) ≠ outBlock c n ob := fun e ↦ by
      have h := hap _ hbP
      rw [L.segs, show ob = pp from (congrArg Prod.fst e).symm,
        show 584 * segmentCount n c.threads = 8 * yp.1.pages from (congrArg Prod.snd e).symm] at h
      exact not_apart_self (x := (pp, 8 * yp.1.pages)) (by show 0 < 8 * yp.1.pages; omega) h
    refine (hw i hi).of_agree fun k hk ↦ H.own_eq L hC hbm hne ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_base_add (show 8 * i + k < 8 * yp.1.pages by omega)

/-- **`par_lo` at the worker's entry** is the model's. -/
theorem AtWorker.parLo (H : AtWorker c σ tb st.data.dmem Ch segs S σ1 m)
    (L : LIn c s t yp p n es' bl0 bl own σ tb ob pg r st) :
    ParLoAt m.dmem (c.R + 768#64) (ProverAsm.Model.Segments.parLo p (Pass.bs n c.threads)) := by
  have hst := L.keep.keep.fit.1
  have mem : ∀ j ≤ segmentCount n c.threads, (Pass.bs n c.threads).getD j 0 ∈
      Pass.bs n c.threads := fun j hj ↦ by
    have hl : j < (Pass.bs n c.threads).length := by rw [bs_len]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
    exact List.getElem_mem hl
  have h0 := hst _ (mem 0 (Nat.zero_le _))
  have h1 := hst _ (mem _ (Nat.le_refl _))
  have h := L.facts.parLo
  rw [L.ow, show parLo32 (own32 p ((Pass.bs n c.threads).getD 0 0)
      ((Pass.bs n c.threads).getD (segmentCount n c.threads) 0)) =
        ProverAsm.Model.Segments.parLo p (Pass.bs n c.threads) from
      parLo32_eq p n (segmentCount n c.threads) h0.1 h1.1 h0.2 h1.2] at h
  rcases h with ⟨a, b⟩ | ⟨x, a, b, e⟩
  · exact .inl ⟨H.fw a 768 rfl (by decide) (by decide), H.fw b 772 (add2 rfl) (by decide) (by decide)⟩
  · exact .inr ⟨x, H.fw a 768 rfl (by decide) (by decide), b, e⟩

/-! ## The cells -/

/-- **A cell the worker's segments read** holds the run's, at its entry. -/
theorem AtWorker.cells (H : AtWorker c σ tb st.data.dmem Ch segs S σ1 m)
    (L : LIn c s t yp p n es' bl0 bl own σ tb ob pg r st)
    (hC : ChOff c yp p n ob pg (bl ++ own) Ch lo hi) {j : Nat} (h1 : lo ≤ j) (h2 : j < hi) {k : Nat}
    (hk : k < pageCells * yp.1.pages)
    (hrd : segReads (seg0 yp p (Pass.bs n c.threads) j) k = true) :
    CellAt m.dmem (cellAddr pg k) (yp.1.cells k) := by
  obtain ⟨_, _, _, hM⟩ := L.facts.mem
  have hcell : CellAt st.data.dmem (cellAddr pg k) (yp.1.cells k) := hM.pages.cell k hk
  refine SegWalk.CellAt.agree hcell (AgreeAt.of_inRange fun q hq ↦ ?_)
  obtain ⟨b, hb, hin⟩ := L.keep.cell_in hk hq
  exact H.same q (L.sofar.live_safe (L.sofar.live_of_lv hb) hin) (hC.cell j h1 h2 k hk hrd q hq)

end

end ProverX64V3Clmul.Execute.SegRun.Top.Prep
