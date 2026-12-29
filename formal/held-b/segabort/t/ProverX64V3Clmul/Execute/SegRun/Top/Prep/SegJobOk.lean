module

public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.WorkerCall
public import ProverX64V3Clmul.Execute.SegRun.Worker.Claim
public import ProverAsm.Model.Segments.PrepStream
public import ProverAsm.Model.Segments.CountBound
import ProverAsm.Heavy

/-!
# The segments' job at its dispatch (x86-64)

`launchJob`: the job that `segments::run` publishes at `Launch` (2006), and `launchJob_ok`: the machine's facts there (`LIn`, from `ready_toLaunch`) are the job's
(`SegJob.Ok`), so each claim has its confined walk (`seg_claims`) and the job's side facts (`seg_use`). The worker's precondition at a claim is `workerPre_of`, for the
claim's runtime.

`RoomIn`, the bound of the counts that the dispatch starts from, is a premise: the serial walks before it give it.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Prep

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr VecHdrAt)
open ProverAsm.Model.Execute (WalkState cellBumps maxSteps)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg segmentCount prep_stream prep_cursors)
open ProverX64V3Clmul.Hints (GPowHdr TableMem DlogTableAt tableLabel tableBytes ConstByte inRange_off0)
open ProverX64V3Clmul.Execute.SegRun (WorkerR WorkerW Slots OwnCells segOwn segReads seg0 cellBytes pageCells cellAddr walkConsts segJtRegions workerFrame outBytes)
open ProverX64V3Clmul.Execute.SegRun.Worker (SegJob)
open ProverX64V3Clmul.Execute.SegWalk.Kit (workerKit memEntries gBlocksOf workerKit_gBlocks)
open ProverX64V3Clmul.Execute.WalkMem (pageBytes)
open ProverAsm.Commit.X64 (not_inRange_of_apart')

@[expose] public section

/-- **The segments' job at `Launch`** (see the module's docstring), with `S` bytes of stack below the worker's frame. -/
noncomputable def launchJob [Host] (c : Ctx) (S : Nat) (yp : WalkState GPow) (p : Prediction Arg) (n : Nat) (ob : BitVec 64) (pg : Nat → BitVec 64) (r : Fx) (bl own : List Region)
    (hc hd ha hpv hs hcv : VecHdr) (ent : Nat → BitVec 64 × Nat) (pcs : Nat) : SegJob GPow where
  K := workerKit (launchReads c r) (memEntries c.K)
  S := S
  plan := c.plan
  s := yp
  p := p
  bs := Pass.bs n c.threads
  E := launchEnv c ob r.bp
  hc := hc
  hd := hd
  ha := ha
  hp := hpv
  hs := hs
  hcv := hcv
  es := ent
  pcs := pcs
  pg := pg
  n := yp.1.pages
  segs := segmentCount n c.threads
  X := LRead c yp n ob pg (bl ++ own)

/-- **The names at the launch are short**: the length word of each stream's name, and the names in the program's sites. `ExecError::new` and `Stream::pop` print
them, and a longer text is a capacity overflow, which is a panic. The dispatch's claims need it, as they may stop only at a failed allocation. -/
structure LaunchNames [Host] (c : Ctx) (d : DataMem) : Prop where
  streams : ∀ v, SegWalk.NameLen d c.ra v → v < 2 ^ 59
  sites : ∀ prog, WordAt d (c.pl + 72#64) 8 prog → SegWalk.NoLong (SegWalk.sitesFoot d (BitVec.ofNat 64 prog))

/-- **The job's bytes**: what the claims read and write, the pages, `TABLE` and the blocks of the table built in it. -/
def jobBytes [Host] (j : SegJob GPow) (e : DataMem) (tb : Option GPowHdr) (q : BitVec 64) : Prop :=
  j.Rd e q ∨ j.Wr 0 j.segs q ∨ j.Pages q ∨ TableMem tb q

end

public section

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n S : Nat} {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState}
  {tb : Option GPowHdr} {ob : BitVec 64} {pg : Nat → BitVec 64} {r : Fx} {st : MachineState} {q : BitVec 64} {hc hd ha hpv hs hcv : VecHdr}
  {ent : Nat → BitVec 64 × Nat} {pcs : Nat}

/-- No byte has changed. -/
private theorem chOff_none (c : Ctx) (yp : WalkState GPow) (p : Prediction Arg) (n : Nat) (ob : BitVec 64) (pg : Nat → BitVec 64) (lv : List Region) (lo hi : Nat) :
    ChOff c yp p n ob pg lv (fun _ ↦ False) lo hi :=
  ⟨fun _ _ _ ↦ id, fun _ _ ↦ id, fun _ _ ↦ id, fun _ _ ↦ id, fun _ _ ↦ id, fun _ _ ↦ id, fun _ _ _ _ _ _ ↦ id, fun _ _ _ _ _ _ _ _ ↦ id, fun _ _ ↦ id⟩

/-- A byte of the shared blocks. -/
private theorem shared_blocks (L : LIn c s t yp p n es' bl own σ tb ob pg r st) :
    (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs).F st.data.dmem = r.gh.blocks r.t := by
  show gBlocksOf (launchReads c r) st.data.dmem (c.R + 1744#64) yp.1.g = _
  rw [← L.table]
  exact launch_gBlocks L.layout L.sofar L.now fun _ _ ↦ rfl

/-- The read-only data that the claims read, at the launch. -/
private theorem ro_of (L : LIn c s t yp p n es' bl own σ tb ob pg r st) (h : InRegions (walkConsts ++ HashTable.poolRegions SegWalk.segConsts ++ segJtRegions) q) :
    ∃ x, RoAt c σ tb st.data.dmem (bl ++ own) (fun _ ↦ False) x ∧ InRange x.1 x.2 q := by
  have hC := chOff_none c yp p n ob pg (bl ++ own) 0 (segmentCount n c.threads)
  obtain ⟨x, hx, h⟩ := h
  rcases List.mem_append.mp hx with hx | hx
  · exact ⟨x, L.roWalk hC x hx, h⟩
  · exact ⟨x, L.roJt hC x hx, h⟩

/-- **What the claims read**: the launch's data that no segment writes, read-only data, or a cell of the pages that the segment does not own (the last is `WorkerR`'s). -/
theorem launchJob_rd (L : LIn c s t yp p n es' bl own σ tb ob pg r st) (hH : LHdrs c yp p n ob pg bl own st.data.dmem hc hd ha hpv hs hcv ent pcs)
    (h : (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs).Rd st.data.dmem q) :
    LRead c yp n ob pg (bl ++ own) q ∨ InRegions (walkConsts ++ HashTable.poolRegions SegWalk.segConsts ++ segJtRegions) q ∨
      (WorkerR (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs).K yp p (Pass.bs n c.threads) (launchEnv c ob r.bp) hc hd ha hpv hs 0 (segmentCount n c.threads) pg yp.1.pages q ∧
        ∃ i < yp.1.pages, (pg i, pageBytes) ∈ bl ∧ InRange (pg i) pageBytes q) := by
  obtain ⟨ph, hK, -⟩ := L.launch.env.1.shared
  have sh : ∀ {q}, c.K.reads q → LRead c yp n ob pg (bl ++ own) q := fun h ↦ L.lread_shared (.inl h)
  have hw : ∀ i < 8, c.K.reads (c.pl + 72#64 + BitVec.ofNat 64 i) := fun i hi ↦ by
    have h := (c.K.shared_hdr _ _ _ _ _ hK).2 (64 + i) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc, show c.pl + 8#64 + BitVec.ofNat 64 64 = c.pl + 72#64 from add2 rfl] at h
  rcases h with (h | h | h) | h | h | ⟨b, hb, h⟩ | h | ⟨prog, hp, h⟩ | h
  · exact .inl (L.lread_reads hH h)
  · exact .inl (L.lread_shared h)
  · obtain ⟨_, -, -, k, hk, -, -, h'⟩ := id h
    exact .inr (.inr ⟨.inr (.inr h), L.cell_page hk h'⟩)
  · exact .inr (.inl h)
  · exact .inl (lread_win (a := 1744) (k := 648) (by decide) (by decide) h)
  · refine .inl (L.lread_shared (.inr ⟨b, List.mem_cons_of_mem _ ?_, h⟩))
    rw [← shared_blocks (S := S) (hc := hc) (hd := hd) (ha := ha) (hpv := hpv) (hs := hs) (hcv := hcv) (ent := ent) (pcs := pcs) L]
    exact hb
  · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists h
    exact .inl (sh (hw i hi))
  · have hP := (c.K.shared_plan _ _ _ _ _ hK).program
    have e : prog = ph.program.toNat := hp.2.symm.trans hP.2
    rw [e, BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
    exact .inl (sh (c.K.shared_sitesReads _ _ _ _ _ hK q h))
  · exact .inl h

/-- What the segments write, and the pages, is in the call's blocks. -/
theorem launchJob_touch (L : LIn c s t yp p n es' bl own σ tb ob pg r st)
    (h : (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs).Wr 0 (segmentCount n c.threads) q ∨
      (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs).Pages q) :
    ∃ b ∈ bl ++ own, (b = outBlock c n ob ∨ ∃ i < yp.1.pages, b = (pg i, pageBytes)) ∧ InRange b.1 b.2 q := by
  rcases h with h | ⟨i, hi, h⟩
  · rcases worker_out (Nat.le_refl _) h with h | ⟨_, -, -, k, hk, -, h⟩
    · exact ⟨_, List.mem_append_right _ L.keep.keep.out, .inl rfl, h⟩
    · obtain ⟨i, hi, hb, h⟩ := L.cell_page hk h
      exact ⟨_, List.mem_append_left _ hb, .inr ⟨i, hi, rfl⟩, h⟩
  · exact ⟨_, List.mem_append_left _ (L.page_bl hi), .inr ⟨i, hi, rfl⟩, h⟩

/-- **The job's bytes are off `TABLE`.** -/
theorem launchJob_notTable (L : LIn c s t yp p n es' bl own σ tb ob pg r st) (hH : LHdrs c yp p n ob pg bl own st.data.dmem hc hd ha hpv hs hcv ent pcs)
    (h : (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs).Rd st.data.dmem q ∨
      (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs).Wr 0 (segmentCount n c.threads) q ∨
      (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs).Pages q) : ¬ TableMem tb q := by
  have blk : ∀ {b : Region}, b ∈ bl ++ own → InRange b.1 b.2 q → ¬ TableMem tb q := fun hb h ↦
    (L.sofar.wOk q (.inr ⟨_, List.mem_append_right _ hb, h⟩)).2.1
  rcases h with h | h
  · rcases launchJob_rd L hH h with h | h | ⟨-, i, -, hb, h⟩
    · exact L.lread_notTable h
    · obtain ⟨x, hx, h⟩ := ro_of L h
      exact (hx.2.2 q h).2.1
    · exact blk (List.mem_append_left _ hb) h
  · obtain ⟨b, hb, -, h⟩ := launchJob_touch L h
    exact blk hb h

/-- **The worker's entry in a claim's runtime.** -/
private theorem atWorker_of {rt : Runtime} {σ1 : RtState} {m : MachineData} {lo hi : Nat} (hhi : hi ≤ segmentCount n c.threads)
    (H : (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs).ClaimAt st.data.dmem rt lo hi σ1 m) :
    AtWorker c rt (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs).Pages
      ((launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs).F st.data.dmem) σ tb st.data.dmem
      (fun q ↦ ¬ ((launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs).Rd st.data.dmem q ∨
        (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs).Wr lo hi q)) (segmentCount n c.threads) S σ1 m where
  rt := H.rt
  df := H.df
  align := H.align
  rdi := H.rdi
  hi := H.rdx ▸ hhi
  good q _ hq := H.good q (by
    rcases hq with hq | hq
    · exact (Classical.not_not.mp hq).imp_right .inl
    · exact .inr (.inr hq))
  frame _ _ _ hq := H.same _ (Classical.not_not.mp hq)
  same q _ hq := H.same q (Classical.not_not.mp hq)
  live b hb := (H.live b hb).1
  table := by
    obtain ⟨tb1, h1, h2, h3⟩ := H.table
    refine ⟨tb1, h1, h2, fun q hq ↦ ⟨(h3 q hq).1, fun _ hc ↦ absurd ?_ (h3 q hq).2⟩⟩
    rcases hc with hc | hc
    · exact (Classical.not_not.mp hc).imp_right .inl
    · exact .inr (.inr hc)

/-- **What a claim reads and writes is unchanged.** -/
private theorem chOff_of (lo hi : Nat) (hhi : hi ≤ segmentCount n c.threads) :
    ChOff c yp p n ob pg (bl ++ own) (fun q ↦ ¬ ((launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs).Rd st.data.dmem q ∨
      (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs).Wr lo hi q)) lo hi := by
  have rd : ∀ {q}, LRead c yp n ob pg (bl ++ own) q → ¬ ¬ ((launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs).Rd st.data.dmem q ∨
      (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs).Wr lo hi q) := fun h hn ↦
    hn (.inl (.inr (.inr (.inr (.inr (.inr (.inr h)))))))
  exact {
    fr := fun o h1 h2 ↦ rd (.inl ⟨o, h1, h2, rfl⟩)
    const := fun _ h ↦ rd (.inr (.inr (.inl h)))
    jt := fun _ ⟨x, hx, h⟩ hn ↦ hn (.inl (.inr (.inl ⟨x, List.mem_append_right _ hx, h⟩)))
    pools := fun _ ⟨x, hx, h⟩ hn ↦ hn (.inl (.inr (.inl ⟨x, List.mem_append_left _ (List.mem_append_left _ (pool_mem hx)), h⟩)))
    low := fun _ h ↦ rd (.inr (.inr (.inr (.inl h))))
    run := fun _ h ↦ rd (.inr (.inl h))
    blk := fun b hb h1 h2 _ h ↦ rd (.inr (.inr (.inr (.inr ⟨b, hb, h1, h2, h⟩))))
    cell := fun j h1 h2 k hk hr _ h hn ↦ hn (by
      cases ho : segOwn (seg0 yp p (Pass.bs n c.threads) j) k with
      | true => exact .inr (.inr ⟨j, h1, h2, k, hk, ho, h⟩)
      | false => exact .inl (.inl (.inr (.inr ⟨j, Nat.zero_le _, Nat.lt_of_lt_of_le h2 hhi, k, hk, hr, ho, h⟩))))
    out := fun _ h hn ↦ hn (.inr (.inl h)) }

/-- The elements of a `Vec` of words in live blocks are fewer than `2 ^ 60`. -/
private theorem len_lt (L : LIn c s t yp p n es' bl own σ tb ob pg r st) {a : BitVec 64} {h : VecHdr} {len : Nat} (hv : VecHdrAt st.data.dmem a h len)
    (hb : ∀ b ∈ h.block 8, b ∈ own) : len < 2 ^ 60 := by
  have hle := hv.2.2.2
  by_cases h0 : h.cap = 0
  · rw [h0] at hle
    have e : len = 0 := Nat.le_zero.mp hle
    omega
  · have hb : (h.ptr, 8 * h.cap.toNat) ∈ own := hb _ (by
      unfold VecHdr.block
      rw [ite_eq_right h0]
      exact List.mem_singleton_self _)
    have h' : 8 * h.cap.toNat < 2 ^ 63 := (L.sofar.apart.2.2 _ (L.sofar.live_of_lv (List.mem_append_right bl hb))).2.2.2.1
    omega

/-- Two outputs' slots share no byte. -/
private theorem slot_eq (hw : NoWrap ob (outBytes * segmentCount n c.threads)) {i i' : Nat} (hi : i < segmentCount n c.threads) (hi' : i' < segmentCount n c.threads)
    (h : InRange (SegRun.slot ob i) outBytes q) (h' : InRange (SegRun.slot ob i') outBytes q) : i = i' := by
  obtain ⟨a, ha, rfl⟩ := ProverAsm.Commit.X64.InRange.exists h
  obtain ⟨b, hb, e⟩ := ProverAsm.Commit.X64.InRange.exists h'
  unfold SegRun.slot at e
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at e
  have e := congrArg BitVec.toNat ((BitVec.add_right_inj ob).mp e)
  unfold NoWrap at hw
  have m1 : outBytes * (i + 1) ≤ outBytes * segmentCount n c.threads := Nat.mul_le_mul_left _ hi
  have m2 : outBytes * (i' + 1) ≤ outBytes * segmentCount n c.threads := Nat.mul_le_mul_left _ hi'
  rw [Nat.mul_add, Nat.mul_one] at m1 m2
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
  rcases Nat.lt_trichotomy i i' with h | h | h
  · have := Nat.mul_le_mul_left outBytes (Nat.succ_le_of_lt h)
    rw [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at this
    omega
  · exact h
  · have := Nat.mul_le_mul_left outBytes (Nat.succ_le_of_lt h)
    rw [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at this
    omega

/-- **The names at the launch are short**, as the call's shared reads hold no `2 ^ 59` consecutive bytes: each name lies in them. -/
theorem launchNames_of (hN : SegWalk.NoLong c.K.reads) (L : LIn c s t yp p n es' bl own σ tb ob pg r st) (hH : LHdrs c yp p n ob pg bl own st.data.dmem hc hd ha hpv hs hcv ent pcs) :
    LaunchNames c st.data.dmem where
  streams v h := by
    obtain ⟨hs', len, i, hv, hi, hw⟩ := h
    have hsz : len = yp.2.1.streams.size := hv.2.2.1.2.symm.trans hH.run.streams.2.2.1.2
    obtain ⟨q, sl, -, hsl, -, hnw, hr⟩ := L.keep.objs.names hs' len hv i (hsz ▸ hi)
    obtain rfl : v = sl := hw.2.symm.trans hsl.2
    exact hN _ _ hnw hr
  sites prog hp := by
    obtain ⟨ph, hK, -⟩ := L.launch.env.1.shared
    have hP := (c.K.shared_plan _ _ _ _ _ hK).program
    have e : prog = ph.program.toNat := hp.2.symm.trans hP.2
    rw [e, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact hN.mono fun q h ↦ c.K.shared_sitesReads _ _ _ _ _ hK q h

/-- **The machine's facts at the launch are the job's** (see the module's docstring). -/
theorem launchJob_ok (hsl : ProverAsm.Runtime.SmallLive c.rt) (hln : LaunchNames c st.data.dmem) (L : LIn c s t yp p n es' bl own σ tb ob pg r st) (hH : LHdrs c yp p n ob pg bl own st.data.dmem hc hd ha hpv hs hcv ent pcs) (hR : RoomIn yp p) :
    (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs).Ok st.data.dmem
      (jobBytes (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs) st.data.dmem tb) := by
  obtain ⟨v, hv, hyp⟩ := L.launch.pass
  have hC := chOff_none c yp p n ob pg (bl ++ own) 0 (segmentCount n c.threads)
  have hF := shared_blocks (S := S) (hc := hc) (hd := hd) (ha := ha) (hpv := hpv) (hs := hs) (hcv := hcv) (ent := ent) (pcs := pcs) L
  have hsz : yp.2.1.streams.size = v.2.1.streams.size := by rw [hyp]; rfl
  have hst := prep_stream hv.prep
  have hcu := prep_cursors hv.prep 0
  simp only [ProverAsm.Model.Segments.Prediction.start, List.length_zipWith] at hcu
  have hslen := L.now.streamsLen
  have hT := L.launch.env.1.table.1
  have hG := (launch_gOk L.layout L.sofar L.now).now
  have hlive : ∀ b ∈ r.gh.blocks r.t, b ∈ σ.live := fun b hb ↦ L.sofar.live_of_lv (List.mem_append_right bl (L.now.tableOwn b hb))
  have hgR : ∀ {q}, InRegions (r.gh.blocks r.t) q → LRead c yp n ob pg (bl ++ own) q := fun ⟨b, hb, h⟩ ↦
    L.lread_shared (.inr ⟨b, List.mem_cons_of_mem _ hb, h⟩)
  have hout := L.sofar.live_of_lv (List.mem_append_right bl L.keep.keep.out)
  exact {
    pre := fun rt σ1 m lo hi _ hhi H ↦ by
      have e1 := H.rsi
      have e2 := H.rdx
      subst e1 e2
      exact workerPre_of (atWorker_of hhi H) L (chOff_of _ _ hhi) hH (fun b hb ↦ hF ▸ hb) fun i hi q hq ↦ ⟨i, hi, hq⟩
    room := fun i _ ↦ CountsRoom.of_le (ProverAsm.Model.Segments.segInit_view_count_le hR.cells hR.args)
    few := Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (len_lt L hH.pred.cursors fun b hb ↦
      (hH.predOwn b (List.mem_append_left _ (List.mem_append_left _ hb))).1)
    streams := by
      show c.plan.streams.size ≤ min yp.2.1.streams.size (min p.at2.cursors.length p.dcur.length)
      omega
    stream := by
      show p.stream < min yp.2.1.streams.size (min p.at2.cursors.length p.dcur.length)
      rwa [hsz]
    small := by
      show 40 * yp.2.1.streams.size < 2 ^ 62
      have hle := hH.run.streams.2.2.2
      by_cases h0 : hs.cap = 0
      · rw [h0] at hle
        have e : yp.2.1.streams.size = 0 := Nat.le_zero.mp hle
        rw [e]; exact Nat.two_pow_pos 62
      · have hb : (hs.ptr, 40 * hs.cap.toNat) ∈ bl := (hH.streamsBl _ (by
          unfold VecHdr.block
          rw [ite_eq_right h0]
          exact List.mem_singleton_self _)).1
        have h' : 40 * hs.cap.toNat < 2 ^ 62 := hsl _ _ L.sofar.rtPre.2.1 L.sofar.apart _ (L.sofar.live_of_lv (List.mem_append_left own hb))
        omega
    short := hln.sites
    names := fun i hi v hw ↦ hln.streams v ⟨hs, _, i, hH.run.streams, hi, hw⟩
    owned := fun i hi k hk ↦ hv.owns_lt hyp hi hk
    kitRo := fun _ h ↦ h
    gBlocks := workerKit_gBlocks _ _
    counts := hH.run.counts.2.2.1
    job := fun _ h ↦ h.imp_right fun h ↦ h.imp_right fun h ↦ h.imp_right .inl
    tableNoWrap := hT.2.1
    tableGot := hT.2.2.2.1
    tableOff := fun q h ht ↦ launchJob_notTable L hH h (.inl ht)
    got := L.sofar.rtPre.2.2.2.2.1.2.2
    gOk := fun b hb ↦ have h := (L.sofar.apart.2.2 b (hlive b (hF ▸ hb))).2
      ⟨h.1, h.2.1, hsl _ _ L.sofar.rtPre.2.1 L.sofar.apart b (hlive b (hF ▸ hb)), h.2.2.2⟩
    gApart := hF ▸ (List.pairwise_cons.mp hG.2.2.1.2).2
    gGot := fun b hb ↦ L.sofar.rtPre.2.2.2.2.1.2.1 b (hlive b (hF ▸ hb))
    gOff := fun q hq ↦ by
      rw [hF] at hq
      have off : ¬ ((launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs).Wr 0 (segmentCount n c.threads) q ∨
          (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs).Pages q) := fun h ↦ by
        obtain ⟨b, hb, hb', h⟩ := launchJob_touch L h
        exact L.lread_off (hgR hq) hb hb' h
      refine ⟨fun h ↦ off (.inl h), fun h ↦ off (.inr h), fun h ↦ ?_⟩
      obtain ⟨x, hx, hin⟩ := Worker.const_walk h
      obtain ⟨b, hb, hq⟩ := hq
      exact ((L.roWalk hC x (List.mem_append_left _ hx)).2.2 q hin).2.2.1 ⟨b, List.mem_append_right _ (L.now.tableOwn b hb), hq⟩
    wrApart := fun i hi i' hi' hne q h h' ↦ by
      have one : ∀ {i j : Nat}, i ≤ j → j < i + 1 → j = i := fun h1 h2 ↦ by omega
      rcases h with ⟨j, h1, h2, h⟩ | ⟨j, h1, h2, k, hk, ho, h⟩ <;> obtain rfl := one h1 h2 <;>
        rcases h' with ⟨j', h1', h2', h'⟩ | ⟨j', h1', h2', k', hk', ho', h'⟩ <;> obtain rfl := one h1' h2'
      · exact hne (slot_eq (L.sofar.apart.2.2 _ hout).2.1 hi hi' h h')
      · obtain ⟨x, hx, -, hin⟩ := L.cell_page hk' h'
        exact L.out_not_page hx (slots_out (Nat.succ_le_of_lt hi) ⟨j, Nat.le_refl _, Nat.lt_succ_self _, h⟩) hin
      · obtain ⟨x, hx, -, hin⟩ := L.cell_page hk h
        exact L.out_not_page hx (slots_out (Nat.succ_le_of_lt hi') ⟨j', Nat.le_refl _, Nat.lt_succ_self _, h'⟩) hin
      · obtain rfl := L.cell_eq hk hk' h h'
        exact hne (hv.own_once hi hi' ho ho')
    wrOff := fun q hw hr ↦ by
      obtain ⟨b, hb, hb', h⟩ := launchJob_touch (S := S) (hc := hc) (hd := hd) (ha := ha) (hpv := hpv) (hs := hs) (hcv := hcv) (ent := ent) (pcs := pcs) L (.inl hw)
      rcases launchJob_rd L hH hr with h2 | h2 | ⟨h2, -⟩
      · exact L.lread_off h2 hb hb' h
      · obtain ⟨x, hx, h2⟩ := ro_of L h2
        exact (hx.2.2 q h2).2.2.1 ⟨b, hb, h⟩
      · exact L.wOk hH (Nat.le_refl _) hw h2 }

end

#guard_axioms launchJob_ok

end ProverX64V3Clmul.Execute.SegRun.Top.Prep
