module

public import ProverX64V3Clmul.Execute.SegRun.Launch.Kit
public import ProverX64V3Clmul.Execute.SegRun.Launch.Frame
public import ProverX64V3Clmul.Execute.SegRun.Launch.SofarT
public import ProverX64V3Clmul.Execute.SegRun.Launch.Keep
public import ProverX64V3Clmul.Execute.SegRun.Worker.Contract
public import ProverX64V3Clmul.Hints.DlogUnique
public import ProverAsm.Model.Segments.E1
public import ProverX64V3Clmul.Execute.SegRun.Launch.Done
public import ProverX64V3Clmul.Execute.SegRun.Worker.KitFixups
public import ProverX64V3Clmul.Execute.LoopEnv

/-!
# `segments::run` part (c), the serial path: `Launch` (2006) to `Ran` (2131) with one thread

With fewer than two threads (`num_threads() < 2`), `dispatch`'s `map_collect` calls the segment worker
(`ExecuteRunClosure0`) on `[0, segments)` at once: the head (`IN_TASK` set, `TOPOLOGY`'s test,
`head_stepT`), the inline path (`inl_stepT`, the worker's call with RDI `R + 448`, RSI `0`, RDX the
frame's word at `72`), the worker (`WorkerSpec`), the clear (`clear_step`, `IN_TASK` cleared) to
`Ran`. `launch_serial` proves it from the cut `Launch` and the hypotheses below, each an open
obligation of part (c), named by its owner:

- the dispatch's context (`dc`, `HeadInv`; the pool's and the thread's facts are `PoolSite`'s,
  `FinishLink-3`), `IN_TASK`'s address the frame's word at `64` (`hitW`), the kit's frame and
  stack in `segments::run`'s (`hFr`, `LaunchFrame`: `segCtx_frame`), the worker's stack in it (`hSwk`):
  `DispatchEnv`'s pool field, ProofFinishLink;
- (two segments at least comes from the cut's `prep`: `prep_segs`, `segments.rs:236`);
- the entry's address facts and precondition (`hLy`, `hpre0`), and what the dispatch keeps for the
  merge (`hK`, `LaunchKeep`: part (b)'s producer);
- `TABLE`'s bytes at `Launch` apart from what the pool reads (`hEtab`) and from `IN_TASK` (`hitT`);
  the worker may build the table (`tb → tb'`);
- the worker's contract (`WorkerSpec`), its
  precondition at the call (`hpre`: the `Launch` cut lacks `WorkerPre`'s inputs but the streams'
  names, `launch_names`); it writes in the call's live blocks, off the stack
  (`LaunchKeep.workerW_in`);
- `IN_TASK` none of what the segments' results read (`SegFoot`): no live block's (`hitLive`; the
  segments' own cells lie in them, `Pass.owns_lt`), none of the workers' kit's reads or read-only
  data (`hitKS`, of this pass's worker's kit `workerKit Kr KE`, whose `Heap` is `c.KS`'s by `rfl`);
  so `IN_TASK`'s clear keeps them (`SegRan.keep`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Launch

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.DispKit
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Execute.SegRun (WorkerPre WorkerRoom WorkerEnv WorkerW WorkerSpec SegRan SegDone
  workerFrame WalkKit cellAddr outBytes KitFixups)
open ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.SegRun.Top
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame SegRunPre)
open ProverX64V3Clmul.Hints
open ProverAsm.Model.Execute (WalkState Plan)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg segmentCount)
open ProverX64V3Clmul.Runtime (LiveApart.of_kept GotSlots.of_sameOutside)

@[expose] public section

/-- The worker's label is `ExecuteRunClosure0`'s entry. -/
example : segTramp = ProverX64V3Clmul.Execute.ExecuteRunClosure0.entryLabel := rfl

end

public section

theorem wordAt8_lt {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) : v < 2 ^ 64 := by
  rw [← h.2]
  exact (ProverAsm.Runtime.wordOf_lt_pow d a 8).trans_eq (by norm_num)

theorem get?_of_word1 {d : DataMem} {a : BitVec 64} (h : WordAt d a 1 0) : d.get? a = some 0 := by
  have hs := h.1 0 (by decide)
  have hz := ProverX64V3Clmul.Runtime.wordOf_zero_byte h.2 (i := 0) (by decide)
  rw [ProverX64V3Clmul.Trace.add_ofNat_zero] at hs hz
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs
  rw [hx] at hz ⊢
  simp only [Option.getD_some] at hz
  rw [hz]

variable [Host] {c : Ctx}

/-- **The dispatch's head at `Launch`**: the kit's `AtHeadK` (frame base `R - 16`), the task count the
frame's word at `72` (`Launch.segs`), `IN_TASK`'s address the frame's word at `64` (`hitW`). -/
theorem launch_head {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat}
    {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState}
    {tb : Option GPowHdr} {st : MachineState} (hL : Launch c s t yp p n es' bl own σ tb st)
    {dc : DispCtx} (hbase : dc.base = c.R - 16#64) {lines : Nat → BitVec 64 × Nat}
    (hI : HeadInv segK dc σ lines st.data)
    (hitW : WordAt st.data.dmem (dc.base + BitVec.ofNat 64 80) 8 dc.X.it.toNat) :
    AtHeadK segK c.k dc σ lines (segmentCount n c.threads) st := by
  have hb := hL.base
  have hR : dc.base + 16#64 = c.R := by rw [hbase]; exact BitVec.sub_add_cancel _ _
  have hnW : WordAt st.data.dmem (dc.base + BitVec.ofNat 64 88) 8 (segmentCount n c.threads) := by
    have e : dc.base + BitVec.ofNat 64 88 = c.R + 72#64 := by rw [hbase]; bv_omega
    rw [e]; exact hL.segs
  have hhr : segK.headRegs = [] := rfl
  exact
    { pc := hb.at'.1
      rsp := by rw [hb.at'.2, hR]
      it := by
        show (segK.headEnv dc st.data).load 0 80 8 = dc.X.it
        rw [ProverX64V3Clmul.Trace.eval_load (v := dc.X.it.toNat)
          (by show WordAt st.data.dmem (dc.base + BitVec.ofNat 64 80) 8 dc.X.it.toNat; exact hitW)]
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      cnt := by
        show (segK.headEnv dc st.data).load 0 88 8 = BitVec.ofNat 64 (segmentCount n c.threads)
        exact ProverX64V3Clmul.Trace.eval_load
          (by show WordAt st.data.dmem (dc.base + BitVec.ofNat 64 88) 8 _; exact hnW)
      nLt := wordAt8_lt hnW
      inv := hI
      df := hb.df
      regs := fun _ hr ↦ by rw [hhr] at hr; cases hr
      itW := .inr (.inr (.inl hitW))
      zt := .inl rfl }

/-- **The streams' names at the workers' entry** (`WorkerPre.names`), from the cut `Launch`
(`Launch.names`): the call's shared reads among the workers' `Kr`, memory `d'` agreeing with
`Launch`'s on the streams' `Vec`'s header (at the `Run`) and block. Both paths' producers of
`WorkerPre` take it: `launch_serial`'s `hpre`, and the pool's job. -/
theorem launch_names {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat}
    {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState}
    {tb : Option GPowHdr} {st : MachineState} (hL : Launch c s t yp p n es' bl own σ tb st)
    {Kr : BitVec 64 → Prop} (hKr : ∀ q, c.K.reads q → Kr q) {d' : DataMem} {hs : VecHdr}
    (hv : VecHdrAt d' c.ra hs yp.2.1.streams.size)
    (hag : ∀ q, InRange c.ra 24 q ∨ InRegions (hs.block 40) q →
      d'.get? q = st.data.dmem.get? q) :
    ∀ i < yp.2.1.streams.size,
      SegWalk.StreamNameIn Kr d' (hs.ptr + BitVec.ofNat 64 (40 * i)) := by
  have hv0 : VecHdrAt st.data.dmem c.ra hs yp.2.1.streams.size :=
    ProverX64V3Clmul.Hints.VecHdrAt.of_agree hv fun q hq ↦ (hag q (.inl hq)).symm
  exact fun i hi ↦ (hL.names hs _ hv0 i hi).transfer hKr fun j hj ↦
    hag _ (.inr (LoopEnv.VecHdr.inBlock (size := 40) (Nat.lt_of_lt_of_le hi hv0.2.2.2) (by omega)))

/-- **The frame from `R`, but the dispatch lock's slot (`R + 16`), across a dispatch** to its end
(`AtDoneK.same`): none of the dispatch's writes (`DispW`), the outputs' bytes `Bf` (off the call's
stack) or the memory the runtime could change. -/
theorem frame_of_done {dc : DispCtx} (hbase : dc.base = c.R - 16#64) {σ : RtState}
    {lines : Nat → BitVec 64 × Nat} {d0 : MachineData} (hI : HeadInv segK dc σ lines d0)
    {Bf : BitVec 64 → Prop} (hBf : ∀ q, Bf q → ¬ segK.Stk dc q) {d : DataMem}
    (hs : SameOutside d0.dmem d (fun q ↦ DispW segK dc d0 q ∨ Bf q ∨
      RtMem σ dc.X.T lines d0.dmem q))
    {o : Nat} (ho : o < 2448) (h : o < 16 ∨ 24 ≤ o) :
    d.get? (c.R + BitVec.ofNat 64 o) = d0.dmem.get? (c.R + BitVec.ofNat 64 o) := by
  have hf := hI.fr
  have hfsz : segK.fsz = 2464 := rfl
  have hR : dc.base + 16#64 = c.R := by rw [hbase]; exact BitVec.sub_add_cancel _ _
  have e : c.R + BitVec.ofNat 64 o = dc.base + BitVec.ofNat 64 (o + 16) := by
    rw [← hR, add_add_ofNat, Nat.add_comm]
  rw [e]
  have ho' : o + 16 < segK.fsz := by rw [hfsz]; omega
  have hst := hf.frame_stack ho'
  have hos : OffSlots segK dc (o + 16) := by
    intro s hs'
    have es : segK.slots = [(32, 8, .lock)] := rfl
    rw [es, List.mem_singleton] at hs'
    subst hs'
    exact offSlot_of hf ho' (by rw [hfsz]; decide) (show o + 16 < 32 ∨ 32 + 8 ≤ o + 16 by omega)
  refine hs _ fun hx ↦ ?_
  rcases hx with hx | hx | hx
  · exact notDispW_frame hI (by omega) ho' hos hx
  · exact hBf _ hx hst
  · rcases hx with hx | hx | ⟨i, hi, hin⟩
    · exact hI.stkOwn _ hst hx
    · exact not_isNone_of_isSome (hI.stkMapped _ hst) hx
    · exact hI.stackX _ hst (.inl (.inr (.inr ⟨i, hi, hin⟩)))

/-- **Part (c), the serial path**: from `Launch` (2006) with fewer than two threads, the machine
stops or reaches `Ran` (2131), the blocks the worker handed out but its table's added to the call's
own, `TABLE` the one it leaves; with what the merge needs (`RanKept`). -/
theorem launch_serial (hp : Placed code c.k) {s t yp : WalkState GPow} {p : Prediction Arg}
    {n : Nat} {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState}
    {tb : Option GPowHdr} {st : MachineState}
    (hL : Launch c s t yp p n es' bl own σ tb st) (hLy : Layout c)
    (hpre0 : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0)
    {ob bp : BitVec 64} {pg : Nat → BitVec 64}
    (hK : LaunchKeep c yp p n ob pg (c.es0 ++ es') bl own σ tb st.data.dmem)
    (hbx : reg st.data .rbx = BitVec.ofNat 64 (outBytes * segmentCount n c.threads))
    {dc : DispCtx} (hFr : LaunchFrame c dc) {lines : Nat → BitVec 64 × Nat}
    (hI : HeadInv segK dc σ lines st.data) (hT : dc.X.T < 2)
    (hitW : WordAt st.data.dmem (dc.base + BitVec.ofNat 64 80) 8 dc.X.it.toNat)
    {Sw : Nat} (hSwk : Sw + workerFrame + 8 ≤ dc.S)
    (hEtab : ∀ q, c.E.reads (c.virt st.data.dmem) q → ¬ TableMem tb q)
    (hitT : ¬ TableMem tb dc.X.it)
    {Kr : BitVec 64 → Prop}
    {KE : DataMem → BitVec 64 × Nat → Option (Array (List LeanVM.Parameters.E)) → Prop}
    (hW : WorkerSpec (SegWalk.Kit.workerKit Kr KE) c.rt Sw)
    {hc hd ha hpg hs hcv : VecHdr} {es : Nat → BitVec 64 × Nat} {pcs : Nat}
    {np : Nat}
    (hpre : ∀ st', AtTramp segK c.k dc (segmentCount n c.threads) st.data st' →
      WorkerPre (SegWalk.Kit.workerKit Kr KE) c.rt Sw σ c.plan yp p (Pass.bs n c.threads)
        (launchEnv c ob bp) hc hd ha hpg hs hcv es pcs pg
        np st'.data ∧ WorkerRoom c.plan yp p (Pass.bs n c.threads) st'.data)
    (hitLive : ∀ b ∈ σ.live, ¬ InRange b.1 b.2 dc.X.it)
    (hitKS : ¬ Kr dc.X.it ∧ ¬ InRegions (SegWalk.Kit.workerKit Kr KE).ro dc.X.it) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ own' σ' tb', RanKept c s t yp p n es' bl own' σ' tb' st') st := by
  obtain ⟨hbase, hstk⟩ := hFr
  have hb := hL.base
  have hso := hb.sofar
  have htb0 := hpre0.table.1
  have hob := hK.keep.out
  have htbAt := (hso.table c.tb0 htb0).1
  have hn2 : 2 ≤ segmentCount n c.threads := by
    obtain ⟨v, hv, -⟩ := hL.pass
    exact (ProverAsm.Model.Segments.prep_segs hv.prep).1
  have hf := hI.fr
  have hfsz : segK.fsz = 2464 := rfl
  have hR : dc.base + 16#64 = c.R := by rw [hbase]; exact BitVec.sub_add_cancel _ _
  have hnW : WordAt st.data.dmem (dc.base + BitVec.ofNat 64 88) 8 (segmentCount n c.threads) := by
    have e : dc.base + BitVec.ofNat 64 88 = c.R + 72#64 := by rw [hbase]; bv_omega
    rw [e]; exact hL.segs
  have hnLt : segmentCount n c.threads < 2 ^ 64 := wordAt8_lt hnW
  have hhs : segK.hslots = [] := rfl
  -- the head
  have hh := launch_head hL hbase hI hitW
  have hitStk : ¬ segK.Stk dc dc.X.it := fun h ↦ hI.stackX _ h (shared_it rfl)
  have hit0 : st.data.dmem.get? dc.X.it = some 0 := get?_of_word1 hI.pub.inTask
  refine Eventually.bind (head_stepT segH hp hh hn2) fun s1 h1 ↦ ?_
  rcases h1 with ⟨hi, -⟩ | hpl
  swap
  · exact absurd hpl.T2 (by omega)
  -- the inline path
  refine Eventually.bind (inl_stepT hp hh (by omega) segD.okSl segD.okHs segD.okN rfl
    segI.okRs segI.wI segI.okI hi) fun s2 h2 ↦ ?_
  obtain ⟨ht, htrg⟩ := h2
  have hPre := hpre s2 ht
  obtain rfl : yp.1.pages = np := hPre.1.pageCount
  -- what the worker writes: the call's blocks, off its stack
  have hWW : ∀ q, WorkerW yp p (Pass.bs n c.threads) ob 0 (segmentCount n c.threads) pg yp.1.pages q →
      InRegions (bl ++ own) q ∧ ¬ segK.Stk dc q := fun q hq ↦ by
    obtain ⟨r, hr, h⟩ := hK.workerW_in hq
    exact ⟨⟨r, hr, h⟩, fun hs ↦
      (hso.live_safe (hso.live_of_lv hr) h).2 (hstk q hs)⟩
  obtain ⟨dm, pcm⟩ := s2
  have hpc0 : pcm = Kraken.label! segTramp := ht.pc
  subst hpc0
  have hkm : Kept st.data.dmem dm.dmem := ht.keep.kept
  have hlo : (reg dm .rsi).toNat = 0 := by rw [ht.rsi]; rfl
  have hhi : (reg dm .rdx).toNat = segmentCount n c.threads := by
    rw [ht.rdx, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hnLt
  -- memory from the head to the worker's entry: `IN_TASK` and the call's stack
  have hd0 : ∀ q, ¬ segK.Stk dc q → q ≠ dc.X.it → dm.dmem.get? q = st.data.dmem.get? q :=
    fun q h1 h2 ↦ ht.keep.same q fun hx ↦ by
      rcases hx with hx | hx | hx | hx
      · exact h2 hx
      · exact h1 (hf.frame_stk hx)
      · exact absurd hx.1 (by omega)
      · exact h1 (hf.out_stack hx).1
  -- the worker
  refine Eventually.bind (hW σ c.plan yp p (Pass.bs n c.threads) (launchEnv c ob bp) hc hd ha hpg hs hcv es pcs
    pg yp.1.pages
    dm hPre) fun s3 h3 ↦ ?_
  rcases h3 with ⟨hpc3, hrsp3, hpost⟩ | hstop
  swap
  · exact .done _ (.inl hstop)
  obtain ⟨σ', bl', tbw, tbw', htw, htw', hstw, hrtp, hdf3, hgift, hran, hlive, hnew, htN, hhole, hfresh, hsegD⟩ :=
    hpost
  obtain ⟨hsv3, hinv3, hla3, hso3, -, hgot3⟩ := hrtp
  have hk3 : Kept dm.dmem s3.data.dmem := hsv3.2
  -- `TABLE`: the worker's entry's is `Launch`'s
  have etb : tb = tbw := dlog_unique htbAt htw fun q hq ↦ by
    have hnT : TableMem tb q := .inl hq
    refine hd0 q (fun hs ↦ hL.env.1.table_off hso hnT (hstk q hs)) fun e ↦ hitT (e ▸ hnT)
  cases etb
  -- `TABLE`'s memory the worker leaves: `Launch`'s, or bytes of blocks it handed out
  have hT' : ∀ q, TableMem tbw' q → TableMem tb q ∨ σ.own q ∨ (dm.dmem.get? q).isNone := by
    rintro q (ht | ⟨g, e, x, hx, hin⟩)
    · exact .inl (.inl ht)
    by_cases hs : tb.isSome
    · exact .inl (.inr ⟨g, (hstw hs).symm.trans e, x, hx, hin⟩)
    have hxl := table_live htw' e hx
    have hxo : x ∉ σ.live := htN x (by rw [Option.not_isSome_iff_eq_none.mp hs, e]; exact hx)
    obtain ⟨hi, he⟩ := ProverX64V3Clmul.Execute.SegRun.Top.eq_add_of_inRange hin
    have h1 := ((hnew x hxl hxo).2.2 _ hi).1
    rw [he] at h1
    exact .inr (h1.elim .inl fun h ↦ h.elim .inr False.elim)
  -- the worker's stack is the call's
  have scrStk : ∀ q, scratch dm (Sw + workerFrame) q → segK.Stk dc q := fun q hq ↦
    (callee_low hf ht.rsp hSwk hq).elim (fun h ↦ hf.frame_stk (low_frame hf h))
      fun h ↦ (hf.out_stack h).1
  -- the frame from offset `16` off the slot, kept from the head to the worker's return
  have fr3 : ∀ o, 16 ≤ o → o < segK.fsz → OffSlots segK dc o →
      s3.data.dmem.get? (dc.base + BitVec.ofNat 64 o) =
        st.data.dmem.get? (dc.base + BitVec.ofNat 64 o) := by
    intro o h16 ho hos
    obtain ⟨f1, f2, f3⟩ := frame_hi hf h16 ho
    refine (hso3 _ fun hx ↦ ?_).trans (frame_same hI ht.keep h16 ho hos)
    rcases hx with hx | hx | hx | hx
    · exact hI.stkOwn _ f1 hx
    · rcases callee_low hf ht.rsp hSwk hx with h | h
      · exact f2 h
      · exact f3 h
    · rcases hx with hx | hx
      · rw [hlo, hhi] at hx
        exact (hWW _ hx).2 f1
      · rcases hT' _ hx with ht | ho | hn
        · exact hL.env.1.table_off hso ht (hstk _ f1)
        · exact hI.stkOwn _ f1 ho
        · exact not_isNone_of_isSome (hkm _ (hI.stkMapped _ f1)) hn
    · exact not_isNone_of_isSome (hkm _ (hI.stkMapped _ f1)) hx
  have hoff : ∀ o, o < segK.fsz → (o < 32 ∨ 40 ≤ o) → OffSlots segK dc o := by
    intro o ho h s hs
    have e : segK.slots = [(32, 8, .lock)] := rfl
    rw [e, List.mem_singleton] at hs
    subst hs
    exact offSlot_of hf ho (by rw [hfsz]; decide) h
  have hitW3 : WordAt s3.data.dmem (dc.base + BitVec.ofNat 64 segK.itO) 8 dc.X.it.toNat :=
    hitW.of_agree fun i hi ↦ by
      rw [add_add_ofNat]
      exact fr3 _ (by omega) (by rw [hfsz]; omega) (hoff _ (by rw [hfsz]; omega) (by omega))
  have hrsp3' : rspOf s3.data = dc.base + 16#64 := by
    rw [hrsp3, ht.rsp, BitVec.add_assoc]
    rfl
  -- the clear
  refine Eventually.bind (clear_step hp hh segI.okItR segI.wT segI.okT (hpc3.trans ht.retA) hrsp3'
    (fun q hq ↦ hk3 q (hkm q hq)) (fun _ ↦ hitW3) (fun r hr ↦
      (hsv3.1 r.1 (List.all_eq_true.mp segI.okSv r hr)).trans (htrg r hr))
    (fun _ hs ↦ by rw [hhs] at hs; cases hs) (fun o hfo i hi ↦ by
      have hf' := hfo
      simp only [frameFree, Bool.and_eq_true, decide_eq_true_eq] at hf'
      exact fr3 _ (by omega) (by omega) (offSlots_of_free hf segD.okSl hfo hi)))
    fun s4 h4 ↦ .done _ (.inr ?_)
  obtain ⟨hpc4, hrsp4, hdf4, hrg4, hk4, hso4, hit4⟩ := h4
  have hbx4 : reg s4.data .rbx = BitVec.ofNat 64 (outBytes * segmentCount n c.threads) :=
    (hrg4 (.rbx, .kept .rbx) (List.mem_singleton.mpr rfl)).trans hbx
  -- the segments' outputs
  let segs := segmentCount n c.threads
  have hran' : ∀ j < segs, SegRan (SegWalk.Kit.workerKit Kr KE) c.plan yp p (Pass.bs n c.threads) j
      ob pg (bl' j)
      s3.data.dmem := fun j hj ↦ hran j (by rw [hlo]; omega) (by rw [hhi]; exact hj)
  -- the blocks the worker handed out but its table's: the call's
  let nb : List Region := σ'.live.filter fun b ↦ decide (b ∉ σ.live ∧ b ∉ tableNew tb tbw')
  have hnbN : ∀ b ∈ nb, b ∉ σ.live ∧ b ∉ tableNew tb tbw' := fun b hb ↦
    of_decide_eq_true (List.mem_filter.mp hb).2
  have hliveC : ∀ x, x ∈ σ'.live ↔ x ∈ nb ∨ x ∈ σ.live ∨ x ∈ tableNew tb tbw' := fun x ↦ by
    constructor
    · intro hx
      by_cases h1 : x ∈ σ.live
      · exact .inr (.inl h1)
      by_cases h2 : x ∈ tableNew tb tbw'
      · exact .inr (.inr h2)
      exact .inl (List.mem_filter.mpr ⟨hx, decide_eq_true ⟨h1, h2⟩⟩)
    · rintro (h | h | h)
      · exact (List.mem_filter.mp h).1
      · exact (hlive x).2 (.inl h)
      · exact (hlive x).2 (.inr (.inr h))
  -- `Sofar` across the dispatch: one call from the head's memory to the end's
  let G : BitVec 64 → Prop := fun q ↦
    scratch c.m0 (c.S + segRunFrame) q ∨ InRegions (bl ++ own) q ∨ TableMem tbw' q
  let m : MachineData := { s4.data with dmem := st.data.dmem }
  have hitM : (dm.dmem.get? dc.X.it).isSome := hkm _ (by rw [hit0]; rfl)
  have hk4' : Kept st.data.dmem s4.data.dmem := fun q hq ↦ hk4 q (hk3 q (hkm q hq))
  have hsame : SameOutside st.data.dmem s4.data.dmem (fun q ↦ σ.own q ∨
      scratch c.m0 (c.S + segRunFrame) q ∨
      WorkerW yp p (Pass.bs n c.threads) ob 0 (segmentCount n c.threads) pg yp.1.pages q ∨
      TableMem tbw' q ∨ False ∨ (st.data.dmem.get? q).isNone) := by
    intro q hq
    by_cases hqi : q = dc.X.it
    · subst hqi; rw [hit4, hit0]
    by_cases hnst : segK.Stk dc q
    · -- the return address, which nothing writes
      obtain ⟨j, hj, e⟩ := LaunchFrame.ret_word ⟨hbase, hstk⟩ hnst fun h ↦ hq (.inr (.inl h))
      rw [← hR, add_add_ofNat] at e
      rw [hso4 q hqi, e]
      exact fr3 _ (by omega) (by rw [hfsz]; omega) (hoff _ (by rw [hfsz]; omega) (by omega))
    rw [hso4 q hqi, hso3 q ?_, hd0 q hnst hqi]
    rintro (hx | hx | hx | hx)
    · exact hq (.inl hx)
    · exact hnst (scrStk q hx)
    · rcases hx with hx | hx
      · rw [hlo, hhi] at hx
        exact hq (.inr (.inr (.inl hx)))
      · exact hq (.inr (.inr (.inr (.inl hx))))
    · exact hq (.inr (.inr (.inr (.inr (.inr (isNone_of_kept hkm hx))))))
  have hsoC : SameOutside st.data.dmem s4.data.dmem
      (fun q ↦ σ.own q ∨ scratch m 0 q ∨ G q ∨ (st.data.dmem.get? q).isNone) := fun q hq ↦
    hsame q fun hx ↦ hq (by
      rcases hx with h | h | h | h | h | h
      · exact .inl h
      · exact .inr (.inr (.inl (.inl h)))
      · exact .inr (.inr (.inl (.inr (.inl (hWW q h).1))))
      · exact .inr (.inr (.inl (.inr (.inr h))))
      · exact h.elim
      · exact .inr (.inr (.inr h)))
  have hgift' : ∀ q, σ'.own q → σ.own q ∨ (m.dmem.get? q).isNone := fun q hq ↦
    (hgift q hq).imp_right (isNone_of_kept hkm)
  have hpostC : RtPost c.rt 0 σ σ' G m s4.data := by
    refine ⟨⟨fun _ _ ↦ rfl, hk4'⟩, ?_, LiveApart.of_kept hla3 hk4, hsoC,
      fun q hq ↦ (hgift' q hq).imp_right .inl, ?_⟩
    · refine c.rt.inv_frame σ' _ _ hinv3 fun q hq ↦ hso4 q fun e ↦ ?_
      subst e
      rcases hgift _ hq with h | h
      · exact hI.pub.itOwn h
      · exact not_isNone_of_isSome hitM h
    · refine GotSlots.of_sameOutside hgot3 hso4 fun l hl i hi he ↦ ?_
      exact hI.pub.itGot l hl i hi
        (by rw [show gotAddr l + BitVec.ofNat 64 i = dc.X.it from he]; exact inRange_self _)
  have hholeC : HoleKept m s4.data := fun q hq hn ↦ by
    have hn' : (st.data.dmem.get? q).isNone := hn
    have hne : q ≠ dc.X.it := fun e ↦ by rw [e, hit0] at hn'; simp at hn'
    have hd : dm.dmem.get? q = st.data.dmem.get? q := ht.keep.same q fun hx ↦ by
      rcases hx with hx | hx | hx | hx
      · exact hne hx
      · exact not_isNone_of_isSome (hI.stkMapped _ (hf.frame_stk hx)) hn'
      · exact absurd hx.1 (by omega)
      · exact not_isNone_of_isSome (hI.stkMapped _ (hf.out_stack hx).1) hn'
    have h3 := hhole q hq (by rw [hd]; exact hn')
    rw [hso4 q hne]; exact h3
  have hRet : ∀ q, scratchRet m 0 q → segK.Stk dc q := fun q hq ↦ by
    have := hf.lo; have := hf.top; have := hf.f16
    have hb16 : (dc.base + 16#64).toNat = dc.base.toNat + 16 := hf.base_add (by omega)
    have hrm : rspOf m = dc.base + 16#64 := hrsp4
    unfold scratchRet at hq
    rw [hrm, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero,
      ProverX64V3Clmul.Runtime.inRange_iff (by rw [hb16]; rw [hfsz] at *; omega),
      hb16] at hq
    rw [hf.stk_iff]
    rw [hfsz] at *
    omega
  have hnewC : ∀ b ∈ σ'.live, b ∉ σ.live → Handed 0 σ σ' (fun _ ↦ False) m s4.data b.1 b.2 := by
    intro b hb hn
    have hH := hnew b hb hn
    refine ⟨fun i hi ↦ hk4 _ (hH.1 i hi), hH.2.1, fun i hi ↦ ?_⟩
    obtain ⟨hsrc, hno, -⟩ := hH.2.2 i hi
    have hsrc' : σ.own (b.1 + BitVec.ofNat 64 i) ∨
        (st.data.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone :=
      hsrc.elim .inl fun h ↦ h.elim (fun h' ↦ .inr (isNone_of_kept hkm h')) False.elim
    refine ⟨hsrc'.elim .inl (.inr ∘ .inl), hno, fun hs ↦ ?_⟩
    have hst := hRet _ hs
    rcases hsrc' with h | h
    · exact hI.stkOwn _ hst h
    · exact not_isNone_of_isSome (hI.stkMapped _ hst) h
  have htb4 : DlogTableAt σ' s4.data.dmem tbw' :=
    DlogTableAt.of_agree htw' hk4 fun q hq ↦ hso4 q fun e ↦ by
      subst e
      rcases hT' _ hq with ht | ho | hn
      · exact hitT ht
      · exact hI.pub.itOwn ho
      · exact not_isNone_of_isSome hitM hn
  have hG : ∀ q, G q → Wable c (bl ++ own) q ∨ TableMem tbw' q := fun q hq ↦ by
    rcases hq with h | ⟨r, hr, hin⟩ | h
    · exact .inl (.inl h)
    · exact .inl (.inr ⟨r, List.mem_append_right _ hr, hin⟩)
    · exact .inr h
  have hS := hso.callT (S' := 0) (G := G) (m := m) (m' := s4.data) rfl
    (fun q hq ↦ by unfold scratch InRange at hq; omega) hG htb0 hstw htb4 hEtab hpostC hgift' hholeC
    hnewC hnbN htN hliveC
  -- the segments' results, kept by `IN_TASK`'s clear
  have hran4 : ∀ j < segs, SegRan (SegWalk.Kit.workerKit Kr KE) c.plan yp p (Pass.bs n c.threads) j
      ob pg (bl' j)
      s4.data.dmem := fun j hj ↦ (hran' j hj).keep fun q hq ↦ hso4 q fun e ↦ by
    subst e
    unfold SegFoot at hq
    rcases hq with h | ⟨b, hb, hin⟩ | h | h | ⟨k, hk, hin⟩
    · obtain ⟨r, hr, hin⟩ := (hWW _ (.inl ⟨j, Nat.zero_le _, hj, h⟩)).1
      exact hitLive r (hso.live_of_lv hr) hin
    · have hbl : b ∈ σ'.live := (hlive b).2 (.inr (.inl ⟨j, by rw [hlo]; omega, by rw [hhi]; exact hj, hb⟩))
      by_cases hbo : b ∈ σ.live
      · exact hitLive b hbo hin
      obtain ⟨hi, he⟩ := ProverX64V3Clmul.Execute.SegRun.Top.eq_add_of_inRange hin
      have h1 := ((hnew b hbl hbo).2.2 _ hi).1
      rw [he] at h1
      rcases h1 with h1 | h1 | h1
      · exact hI.pub.itOwn h1
      · exact not_isNone_of_isSome hitM h1
      · exact h1
    · exact hitKS.1 h
    · exact hitKS.2 h
    · obtain ⟨v, hv, hyp⟩ := hL.pass
      obtain ⟨r, hr, h⟩ := hK.cell_in (hv.owns_lt hyp hj hk) hin
      exact hitLive r (hso.live_of_lv hr) h
  -- for the call's kit, which has the worker's kit's heap
  have hranK : ∀ j < segs, SegRan c.KS c.plan yp p (Pass.bs n c.threads) j ob pg (bl' j)
      s4.data.dmem := fun j hj ↦ (hran4 j hj).of_heap rfl
  -- the outputs and their blocks end below `2 ^ 64`: live blocks after the call (`LiveMapped`)
  have hslot : ob.toNat + outBytes * segmentCount n c.threads < 2 ^ 64 :=
    (hla3.2.2 _ ((hliveC _).2 (.inr (.inl (hL.ownLive _ hob).1)))).2.2.2.2.2
  have hblk : ∀ j < segmentCount n c.threads, ∀ b ∈ bl' j, b.1.toNat + b.2 < 2 ^ 64 :=
    fun j hj b hb ↦ (hla3.2.2 b
      ((hlive b).2 (.inr (.inl ⟨j, by rw [hlo]; omega, by rw [hhi]; exact hj, hb⟩)))).2.2.2.2.2
  -- the frame's words, kept from the head
  have fk : ∀ o, o < 2448 → (o < 16 ∨ 24 ≤ o) →
      s4.data.dmem.get? (c.R + BitVec.ofNat 64 o) = st.data.dmem.get? (c.R + BitVec.ofNat 64 o) := by
    intro o ho h
    have e : c.R + BitVec.ofNat 64 o = dc.base + BitVec.ofNat 64 (o + 16) := by
      rw [← hR, add_add_ofNat, Nat.add_comm]
    rw [e]
    obtain ⟨f1, -, -⟩ := frame_hi hf (o := o + 16) (by omega) (by rw [hfsz]; omega)
    rw [hso4 _ fun e' ↦ hitStk (e' ▸ f1)]
    exact fr3 _ (by omega) (by rw [hfsz]; omega) (hoff _ (by rw [hfsz]; omega) (by omega))
  have fw : ∀ {o v : Nat}, o + 8 ≤ 2448 → (o + 8 ≤ 16 ∨ 24 ≤ o) →
      WordAt st.data.dmem (c.R + BitVec.ofNat 64 o) 8 v →
      WordAt s4.data.dmem (c.R + BitVec.ofNat 64 o) 8 v := fun ho hlo' hw ↦
    hw.of_agree fun i hi ↦ by rw [add_add_ofNat]; exact fk _ (by omega) (by omega)
  have hsaved : Saved c s4.data.dmem := by
    obtain ⟨hs1, hs2⟩ := hb.saved
    refine ⟨fun i hi ↦ fw (by simp [savedRegs] at hi; omega) (by omega) (hs1 i hi), ?_⟩
    exact fw (o := 2440) (by decide) (by decide) hs2
  have hslots : ∃ it, HeadSlots c it s4.data.dmem := by
    obtain ⟨it0, h⟩ := hL.slots
    exact ⟨it0, ⟨fw (o := 8) (by decide) (by decide) h.ma, fw (o := 120) (by decide) (by decide) h.ra,
      fw (o := 272) (by decide) (by decide) h.la, fw (o := 320) (by decide) (by decide) h.res,
      fw (o := 440) (by decide) (by decide) h.pl, fw (o := 1016) (by decide) (by decide) h.plan8,
      fw (o := 760) (by decide) (by decide) h.plan16, fw (o := 752) (by decide) (by decide) h.plan40,
      fw (o := 1008) (by decide) (by decide) h.plan32, fw (o := 976) (by decide) (by decide) h.links,
      fw (o := 656) (by decide) (by decide) h.g, fw (o := 968) (by decide) (by decide) h.prog,
      fw (o := 1000) (by decide) (by decide) h.counts, fw (o := 992) (by decide) (by decide) h.rows,
      fw (o := 64) (by decide) (by decide) h.inTask, fw (o := 744) (by decide) (by decide) h.zero,
      fw (o := 984) (by decide) (by decide) h.mask, fw (o := 432) (by decide) (by decide) h.anon⟩⟩
  -- the dispatch's effect, for the merge
  have E : LaunchEff c yp p n ob pg bl own nb (fun _ ↦ False) σ tb st.data.dmem σ' tbw'
      s4.data.dmem :=
    { kept := hk4'
      same := hsame
      frame := fk
      own := hgift'
      live := fun x hx ↦ (hliveC x).2 (.inr (.inl hx))
      fresh := fun x hx hn ↦ ⟨(hpostC.2.2.1.2.2 x hx).2.2.2.2.1, fun q hq ↦
        handed_src (hnewC x hx hn) hq⟩
      apart := hpostC.2.2.1
      nb := ⟨fun b hb ↦ ⟨(List.mem_filter.mp hb).1, (hnbN b hb).1⟩,
        List.Pairwise.filter _ hpostC.2.2.1.2.1⟩
      step := hstw
      table := htb4
      tableNew := htN }
  have hnbm : ∀ j < segmentCount n c.threads, ∀ b ∈ bl' j, b ∈ nb := fun j hj b hb ↦ by
    have hf := hfresh j (by rw [hlo]; omega) (by rw [hhi]; exact hj) b hb
    have hbl : b ∈ σ'.live := (hlive b).2 (.inr (.inl ⟨j, by rw [hlo]; omega, by rw [hhi]; exact hj, hb⟩))
    exact List.mem_filter.mpr ⟨hbl, decide_eq_true hf⟩
  have hsegs : RanSegs c yp p n ob pg bl' (own ++ nb) s4.data.dmem :=
    ⟨List.mem_append_left _ hob, fun j hj b hb ↦ List.mem_append_right _ (hnbm j hj b hb), hslot,
      hblk, fun j hj ↦ ⟨hranK j hj,
        (hranK j hj).fixups (workerKit_fixups c.KSreads c.KSentries) (hblk j hj)⟩⟩
  have hOd : Disjoint (outsBlocks bl' (segmentCount n c.threads)) := by
    have h := hsegD
    rw [hlo, hhi, Nat.sub_zero, ← List.range_eq_range'] at h
    exact h
  refine ⟨own ++ nb, σ', tbw', ⟨⟨⟨hpc4, by rw [hrsp4, hR]⟩, hdf4.trans hdf3, hsaved, ?_⟩, hL.pass,
    hL.passE, hslots, ⟨ob, pg, bl', hsegs⟩, fun b hb ↦ ?_⟩, ob, pg, bl', hbx4, hsegs,
    hK.ran hLy hpre0 hso E (fun _ h ↦ h.elim) hS hnbm (fun b hb ↦ ((hlive b).1 (List.mem_filter.mp hb).1).elim
      (fun h ↦ absurd h (hnbN b hb).1) fun h ↦ h.elim (fun ⟨j, _, hj, hb'⟩ ↦ ⟨j, hhi ▸ hj, hb'⟩) fun h ↦
        absurd h (hnbN b hb).2) hOd⟩
  · rw [← List.append_assoc]; exact hS
  · rcases List.mem_append.mp hb with hb | hb
    · exact ⟨(hliveC b).2 (.inr (.inl (hL.ownLive b hb).1)), (hL.ownLive b hb).2⟩
    · have hbl := (List.mem_filter.mp hb).1
      exact ⟨hbl, (hla3.2.2 b hbl).2.2.2.2.1⟩

end

#guard_axioms launch_serial

end ProverX64V3Clmul.Execute.SegRun.Launch
