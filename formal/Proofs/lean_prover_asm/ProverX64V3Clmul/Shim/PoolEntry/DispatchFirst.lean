module

public import ProverX64V3Clmul.Pool.SegRun.First
public import ProverX64V3Clmul.Execute.SegRun.Top.ColdMask
public import ProverX64V3Clmul.Execute.SegRun.Top.ColdNext
public import ProverX64V3Clmul.Shim.PoolEntry.ColdSetupFirst
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.SegDispatch
import ProverX64V3Clmul.Runtime.OwnEndMask
import ProverAsm.Heavy
public meta import ProverX64V3Clmul.Pool.SegRun.ColdCode

/-!
# P.05: the segments' dispatch in `segments::run`, on one execution (x86-64)

Three clauses, each on an execution that is at directive 2006:

- **`P05SegmentsFirst`**: with a pool, to 2131;
- **`P05SegmentsSetupFirst`**: with no pool, through the pool's setup, to 2028. No dispatch is in this stretch;
- **`P05SegmentsColdFirst`**: with no pool, through the setup and the dispatch, to 2131.

The job is a premise (`JobInstance`): its claims are an instance of `drain`'s contract. `launch_instance_at` (`Execute/SegRun/Top/Prep/LaunchInstance.lean`) proves it at each launch, for a warm start and for the pool that the setup made.
-/

namespace Wave0.Runtime

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Pool.FinishCall (SiteG)
open ProverX64V3Clmul.Pool.SegRun
open ProverX64V3Clmul.Execute.SegRun.Top
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (allocAbort_ok)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Hints (GPowHdr)

@[expose] public section

/-- **The segments' dispatch with a pool**, in one execution `r` that is at directive 2006 of `segments::run` at the place `i`, with the memory `F.d`, a ready pool of `F.T ≥ 2` threads (`PassCtx`) and `IN_TASK` clear: `r` comes to directive 2131 with the job done (`SegOut`: its end is `End`), or it is at a failed allocation in a claim (`AllocAbort`).
Each place before, from `i` on, at 2131 is inside a dispatch of the pool (`InDispatch`).

`n`: the number of segments; `J`, `Rd`, `Wr`, `W`: the job's bytes, those that a claim reads, those that the claims write, and those of each claim.

**Premises on the code and the library**: `segments::run` and `drain` are placed; the library answers as its contracts say (`LibraryAnswers`). **On the job** (`JobInstance`): at each publication its claims are an instance of `drain`'s contract with the contract's premises. No run of the dispatch is a premise. -/
def P05SegmentsFirst [Host] (rt : Runtime) (S Sw : Nat) (tb cell : BitVec 64) (off : Nat) : Prop :=
  RuntimeContracts rt S Sw tb cell off → LibraryAnswers rt rt.budget tb → (∃ kd, Placed ProverX64V3Clmul.Pool.ParallelDrain.code kd) →
  ∀ (F : SiteG) (k : Nat), F.cell = cell → F.off = off → Placed code k → S ≤ F.Sd → F.Sd ≤ Sw → F.PassCtx rt → 2 ≤ F.T → WordAt F.d F.it 1 0 → WordAt F.d (F.R + BitVec.ofNat 64 64) 8 F.it.toNat →
    ∀ (n : Nat) (J Rd Wr : BitVec 64 → Prop) (W : Claim → BitVec 64 → Prop) (End : MachineData → DataMem → RtState → (Nat → BitVec 64 × Nat) → Prop),
      WordAt F.d (F.R + BitVec.ofNat 64 72) 8 n → F.JobPreWide (segJob n J Rd Wr W) →
      (∀ e, Kept F.d e → SameOutside F.d e (InRange F.it 1) → JobInstance F rt (segJob n J Rd Wr W) 16 e End AllocAbort) →
    ∀ r : Nat → MachineState, Trace r → (r 0).data.fsBase = Host.tp → ∀ i, (r i).pc = Host.addrOf (k + 2006) → reg (r i).data .rsp = F.R → (r i).data.df = false → (r i).data.dmem = F.d →
      FirstBack rt S Sw cell off r i (Host.addrOf (k + 2131)) fun st ↦ AllocAbort st ∨ (st.pc = Host.addrOf (k + 2131) ∧ SegOut F rt (segJob n J Rd Wr W) End (reg (r i).data .rbx) st.data)

/-- **The start of the segments' dispatch in a process with no pool**: directive 2006 of `segments::run` in the call `c`, with the memory `d`: no pool is set up and the statics are as the loader left them (`ColdSite`), the call's stack has room for the setup, `IN_TASK` is clear. -/
structure ColdLaunch [Host] (I : Image) (c : Ctx) (σ : RtState) (tb : BitVec 64) (off : Nat) (line : BitVec 64 × Nat) (d : DataMem) (k : Nat) (st : MachineState) : Prop where
  site : ColdSite I c σ tb off line d
  frame : ProverX64V3Clmul.Pool.FinishCall.FrameFit (c.S + WalkMem.walkFrame) c.R
  align : c.R.toNat % 16 = 0
  room : c.rt.budget ≤ c.S + WalkMem.walkFrame ∧ 8 ≤ c.S + WalkMem.walkFrame
  inTask : WordAt d (tb + addrOf inTaskDtpoffLabel) 1 0
  inTaskAt : WordAt d (c.R + BitVec.ofNat 64 64) 8 (tb + addrOf inTaskDtpoffLabel).toNat
  pc : st.pc = Host.addrOf (k + 2006)
  rsp : reg st.data .rsp = c.R
  df : st.data.df = false
  mem : st.data.dmem = d

/-- **The setup of the pool in the segments' dispatch**, in one execution `r` that is at directive 2006 at the place `i`, in a process with no pool (`ColdLaunch`): `r` comes to directive 2028 with the pool set up (`ColdUp`), or it is at one of the seven named ends of the setup, each tied to the refused call that `r` itself makes (`PoolOwn`).
`r` is at 2028 at no place before, from `i` on. No dispatch is in this stretch.

**Premises**: the setup's contract at the host itself (in `LibDf`), and that the setup does not pass 2028 (`SetupOff`). `Sd`: a worker's stack, a name in the pool's place only. -/
def P05SegmentsSetupFirst [Host] (rt : Runtime) (tb : BitVec 64) (off : Nat) : Prop :=
  LibDf rt rt.budget tb off →
  ∀ (I : Image) (c : Ctx) σ line d (k Sd : Nat), c.rt = rt → Placed code k → SetupOff (Host.addrOf (k + 2028)) rt tb off →
    ∀ r : Nat → MachineState, Trace r → (r 0).data.fsBase = Host.tp → ∀ i, ColdLaunch I c σ tb off line d k (r i) →
      ∃ j, i ≤ j ∧ (PoolOwn r rt tb off (r j) ∨ ColdUp c σ tb off Sd line d k (reg (r i).data .rbx) (r j)) ∧ ∀ l, i ≤ l → l < j → (r l).pc ≠ Host.addrOf (k + 2028)

/-- **After the first dispatch, at 2131**: the runtime `σ1` with the pool, the new blocks `pn` that the call keeps apart, the memory `d1` after the setup, in which the call's objects stand (`Sofar`, `PoolSite`) and the call's frame is as at 2006; the job done from there (`SegOut`); and the pool as the next dispatch needs it (`AtSite`), for each list of the
call's blocks and each `TABLE` that are none of the pool's. -/
def ColdOut [Host] (c : Ctx) (σ : RtState) (lv : List Region) (tbl : Option GPowHdr) (d : DataMem) (n : Nat) (J Rd Wr : Ctx → DataMem → BitVec 64 → Prop) (W : Ctx → DataMem → Claim → BitVec 64 → Prop)
    (End : Ctx → PoolPlace → RtState → DataMem → MachineData → DataMem → RtState → (Nat → BitVec 64 × Nat) → Prop) (k : Nat) (b : BitVec 64) (st' : MachineState) : Prop :=
  st'.pc = Host.addrOf (k + 2131) ∧ ∃ pn P σ1 l1 d1, (∀ b ∈ pn, b ∈ σ1.live ∧ b ∉ σ.live) ∧ Sofar (c.rebase σ1 pn) σ1 lv tbl d1 ∧
    PoolSite (c.rebase σ1 pn) P σ1 l1 tbl lv d1 ∧
    (∀ o < 2448, d1.get? (c.R + BitVec.ofNat 64 o) = d.get? (c.R + BitVec.ofNat 64 o)) ∧
    SegOut (site (c.rebase σ1 pn) P σ1 l1 d1) c.rt (segJob n (J (c.rebase σ1 pn) d1) (Rd (c.rebase σ1 pn) d1) (Wr (c.rebase σ1 pn) d1) (W (c.rebase σ1 pn) d1))
      (End (c.rebase σ1 pn) P σ1 d1) b st'.data ∧
    ∃ σ' l' d2, RtReach c.threads P.p P.wp σ1 l1 d1 σ' l' st'.data.dmem ∧
      SameOutside d2 st'.data.dmem (InRange (site (c.rebase σ1 pn) P σ1 l1 d1).it 1) ∧
      (∃ m e, (site (c.rebase σ1 pn) P σ1 l1 d1).Near m.dmem ∧ rspOf m = c.R - 8#64 ∧ End (c.rebase σ1 pn) P σ1 d1 m e σ' l' ∧ Kept e d2 ∧
        SameOutside e d2 (InRange P.p poolBytes)) ∧
      ∀ {lv' tb'}, (∀ b ∈ lv', ¬ SiteNeeds (site (c.rebase σ1 pn) P σ' l' st'.data.dmem) b) →
        (∀ q, TableMem tb' q → Quiet (site (c.rebase σ1 pn) P σ' l' st'.data.dmem) q) → AtSite (c.rebase σ1 pn) P σ' l' tb' lv' st'.data.dmem

/-- **The setup and the segments' dispatch in a process with no pool**, in one execution `r` that is at directive 2006 at the place `i` (`ColdLaunch`), with two segments or more: `r` comes to 2131 with the pool set up and the job done (`ColdOut`), or it is at one of the seven named ends of the setup, each tied to the refused call that `r` itself makes (`PoolOwn`),
or at a failed allocation in a claim (`AllocAbort`). Each place before, from `i` on, at 2131 is inside a dispatch of the pool (`InDispatch`).

`lv`, `tbl`: the blocks that the call holds and `TABLE`, none of which is the setup's (`ColdHeld`); what the setup and the dispatch write is the call's to write (`hW`).

**Premises on the code and the library**: as in the two clauses above, with `SetupOff` at 2131. **On the job**, only at the pools that the setup can leave here (`ColdPool`): its bytes (`JobPreWide`), and that its claims are an instance of `drain`'s contract (`JobInstance`). -/
def P05SegmentsColdFirst [Host] (rt : Runtime) (S Sw : Nat) (tb cell : BitVec 64) (off : Nat) : Prop :=
  cell = tb + addrOf workerIdDtpoffLabel → RuntimeContracts rt S Sw tb cell off → LibDf rt rt.budget tb off → LibraryAnswers rt rt.budget tb → (∃ kd, Placed ProverX64V3Clmul.Pool.ParallelDrain.code kd) →
  ∀ (I : Image) (c : Ctx) σ line d (k Sd : Nat) (lv : List Region) (tbl : Option GPowHdr), c.rt = rt → Placed code k → SetupOff (Host.addrOf (k + 2131)) rt tb off →
    S ≤ Sd → Sd ≤ Sw → Sd + drainFrame + 232 ≤ c.S + WalkMem.walkFrame → Sofar c σ lv tbl d → ColdHeld c σ tb line tbl lv d → ProverX64V3Clmul.Hints.DlogTableAt c.σ0 c.m0.dmem c.tb0 →
    (∀ q, PoolWrites tb c.threads q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q → c.E.writes c.m0 q ∧ ¬ TableMem tbl q ∧ ¬ c.E.reads (c.virt d) q ∧ ¬ RoByte c q) →
    (∀ r ∈ objRegions c, 0 < r.2 ∧ NoWrap r.1 r.2) → (∀ P σ' l' d', PoolHome c P σ' l' d' → c.E.Ok σ' (c.virt d') c.threads) →
    ∀ (n : Nat) (J Rd Wr : Ctx → DataMem → BitVec 64 → Prop) (W : Ctx → DataMem → Claim → BitVec 64 → Prop) (End : Ctx → PoolPlace → RtState → DataMem → MachineData → DataMem → RtState → (Nat → BitVec 64 × Nat) → Prop),
      WordAt d (c.R + BitVec.ofNat 64 72) 8 n →
      (∀ pn p wp σ' d', ColdPool c σ tb off Sd line lv tbl d pn p wp σ' d' →
        (site (c.rebase σ' pn) (coldPlace σ' tb p wp off Sd) σ' (coldLines line) d').JobPreWide (segJob n (J (c.rebase σ' pn) d') (Rd (c.rebase σ' pn) d') (Wr (c.rebase σ' pn) d') (W (c.rebase σ' pn) d')) ∧
          ∀ e, Kept d' e → SameOutside d' e (InRange (tb + addrOf inTaskDtpoffLabel) 1) →
            JobInstance (site (c.rebase σ' pn) (coldPlace σ' tb p wp off Sd) σ' (coldLines line) d') rt (segJob n (J (c.rebase σ' pn) d') (Rd (c.rebase σ' pn) d') (Wr (c.rebase σ' pn) d') (W (c.rebase σ' pn) d')) 16 e
              (End (c.rebase σ' pn) (coldPlace σ' tb p wp off Sd) σ' d') AllocAbort) →
    ∀ r : Nat → MachineState, Trace r → (r 0).data.fsBase = Host.tp → ∀ i, ColdLaunch I c σ tb off line d k (r i) →
      FirstBack rt S Sw cell off r i (Host.addrOf (k + 2131)) fun st ↦ OrOff (PoolOwn r rt tb off) r st ∨ AllocAbort st ∨ ColdOut c σ lv tbl d n J Rd Wr W End k (reg (r i).data .rbx) st

end

public section

/-- The walks to the setup and from it do not pass 2028. -/
private theorem cold_walks_2028 [Host] {k : Nat} (hp : PlacedBut 2028 code k) : ColdWalks k :=
  ⟨hp.walkFrom (F := fence2028) (by decide), hp.walkFrom (F := fence2028Cold) (by decide), hp.walkFrom (F := fence2028Ret) (by decide)⟩

/-- They do not pass 2131. -/
private theorem cold_walks_2131 [Host] {k : Nat} (hp : PlacedBut 2131 code k) : ColdWalks k :=
  ⟨hp.walkFrom (F := fence2131) (by decide), hp.walkFrom (F := fence2131Cold) (by decide), hp.walkFrom (F := fence2131Ret) (by decide)⟩

/-- **The warm clause holds.** -/
theorem p05_segments_first [Host] {rt : Runtime} {S Sw : Nat} {tb cell : BitVec 64} {off : Nat} : P05SegmentsFirst rt S Sw tb cell off := by
  rintro C L ⟨kd, hd⟩ F k rfl rfl hp h1 h2 h hT hit hwit n J Rd Wr W End hn hj hrun r hr hb i hpc hrsp hdf hmem
  have hbud : rt.budget ≤ S := C.1.1.1
  exact seg_dispatch_first hr hb L hd (C.2.1 _ h1 h2) h1 h2 hp (by omega) h hT hit hwit hn hj allocAbort_ok hrun hpc hrsp hdf hmem

/-- The setup at the host with data at an address that the walks to it and from it do not pass. -/
private theorem cold_way [H : Host] {rt : Runtime} {off k Sd : Nat} {tb : BitVec 64} {r : Nat → MachineState} {a : Int64} (hr : Trace r) (hb : (r 0).data.fsBase = Host.tp) (hdf : LibDf rt rt.budget tb off)
    (ho : SetupOff a rt tb off) (hw : @ColdWalks (H.mask (AtBad (· = a))) k) {I : Image} {c : Ctx} {σ : RtState} {line : BitVec 64 × Nat} {d : DataMem} (hc : c.rt = rt) {st : MachineState} (h : ColdLaunch I c σ tb off line d k st) :
    Eventually (@step1 (H.mask (AtBad (· = a))) (@Host.exe (H.mask (AtBad (· = a))))) (fun st' ↦ OrOff (PoolOwn r rt tb off) r st' ∨ ColdUp c σ tb off Sd line d k (reg st.data .rbx) st') st := by
  subst hc
  obtain ⟨h1, h2, h3, ⟨h4, h4'⟩, h5, h6, h7, h8, h9, h10⟩ := h
  have hinit := poolInit_own_mask (N := AtBad (· = a)) hr hb hdf (Nat.le_refl _) (fun _ hS ↦ @PoolInitEnds.up (H.mask (AtBad (· = a))) _ _ _ _ _ ho hS)
  have run := @cold_setup_std_call (H.mask (AtBad (· = a))) I (maskCtx _ c) σ tb off c.rt.budget Sd line d _ _ k hw hinit.of_true (coldSite_mask h1) h2 h3 h4 h4' (by rw [mask_inst]; exact h5) (by rw [mask_inst]; exact h6) st (by rw [mask_addrOf]; exact h7) h8 h9 h10
  have run := run.eventually (fun _ ⟨_, _, _, _, _, h, _⟩ ↦ nomatch h) (fun _ ↦ .inl)
  refine @Eventually.mono (H.mask (AtBad (· = a))) _ _ _ run fun st' h' ↦ h'.imp_right fun ⟨_, _, _, σ', p, wp, _, _, g1, g2, g3, g4, g5, g6, g7, g8, g9, _, _, _, g10⟩ ↦ ?_
  exact coldUp_unmask ⟨g1, g2, g3, g4, g5, σ', p, wp, g6, g7, g8, g9, g10⟩

/-- **The clause on the setup holds.** -/
theorem p05_segmentsSetup_first [H : Host] {rt : Runtime} {tb : BitVec 64} {off : Nat} : P05SegmentsSetupFirst rt tb off := by
  intro hdf I c σ line d k Sd hc hp ho r hr hb i h
  obtain ⟨i1, h1⟩ := code_2028
  have hbut := placedBut_mask hp h1 rfl
  obtain ⟨j, j1, j2, j3⟩ := along_on ((firstAt_iff (fun _ e ↦ e ▸ instr_noLib hp h1) ((hr.base i).trans hb)).2 (cold_way (Sd := Sd) hr hb hdf ho (cold_walks_2028 hbut) hc h)) hr rfl
  exact ⟨j, j1, j2.imp_left OrOff.on, j3⟩

/-- **The cold clause holds.** -/
theorem p05_segmentsCold_first [H : Host] {rt : Runtime} {S Sw : Nat} {tb cell : BitVec 64} {off : Nat} : P05SegmentsColdFirst rt S Sw tb cell off := by
  rintro rfl C hdf L ⟨kd, hd⟩ I c σ line d k Sd lv tbl rfl hp ho h1 h2 hsd so held hT hW hO hok n J Rd Wr W End hn job r hr hb i h
  have hbud : c.rt.budget ≤ S := C.1.1.1
  obtain ⟨i1, e1⟩ := code_2131
  refine Way.firstBack (Way.kit.bind (Way.of_mask hr hb (instr_noLib hp e1) (cold_way (Sd := Sd) hr hb hdf ho (cold_walks_2131 (placedBut_mask hp e1 rfl)) rfl h)) fun st1 h' ↦ ?_)
  rcases h' with h' | ⟨hpc1, hrsp1, hdf1, hbx1, hfr1, σ1, p, wp, home, main, fresh, src, G⟩
  · exact Way.kit.done (.inl h')
  have word : ∀ {o v : Nat}, o + 8 ≤ 2448 → WordAt d (c.R + BitVec.ofNat 64 o) 8 v → WordAt st1.data.dmem (c.R + BitVec.ofNat 64 o) 8 v :=
    fun ho hw ↦ hw.of_agree fun i hi ↦ by
      rw [ProverAsm.Runtime.add_ofNat_add_ofNat]
      exact hfr1 _ (by omega)
  have hs : (site c (coldPlace σ1 tb p wp off Sd) σ1 (coldLines line) st1.data.dmem).CtxStack := ⟨h.frame, h.align, hsd, fun q hq ↦ (stk_iff c _ q).1 hq⟩
  obtain ⟨pn, hpn, so1, S1, hq1⟩ := cold_next so hs G home main fresh src held hT (fun q hq ↦ (hW q hq).1) (fun q hq ↦ (hW q hq).2) hO (hok _ _ _ _ home)
  obtain ⟨hj, hrun⟩ := job pn _ _ _ _ ⟨hpn, main, hfr1, G, so1, S1, hq1⟩
  have hwit1 : WordAt st1.data.dmem (c.R + BitVec.ofNat 64 64) 8
      (site (c.rebase σ1 pn) (coldPlace σ1 tb p wp off Sd) σ1 (coldLines line) st1.data.dmem).it.toNat := by
    show WordAt _ _ 8 (σ1.tls 0 + addrOf inTaskDtpoffLabel).toNat
    rw [main]
    exact word (by decide) h.inTaskAt
  refine Way.kit.mono (seg_first (C := segCodeCold) (F := site (c.rebase σ1 pn) (coldPlace σ1 tb p wp off Sd) σ1 (coldLines line) st1.data.dmem) (.inr rfl) hr hb L hd (C.2.1 _ h1 h2) h1 h2 hp (Nat.le_trans hbud h1) S1.ctx h.site.two hwit1 (word (by decide) hn) hj allocAbort_ok
    (fun e h1 h2 ↦ hrun e h1 (by rw [← main]; exact h2)) hpc1 hrsp1 hdf1 (fun _ hq ↦ hq) fun _ _ ↦ rfl) fun st2 h2 ↦ ?_
  rcases h2 with h2 | ⟨hpc2, ho⟩
  · exact .inr (.inl h2)
  · rw [hbx1] at ho
    exact .inr (.inr ⟨hpc2, pn, _, σ1, _, st1.data.dmem, hpn, so1, S1, hfr1, ho, S1.seg_next hwit1 so1 hj ho⟩)

end

end Wave0.Runtime

#guard_axioms Wave0.Runtime.p05_segments_first
#guard_axioms Wave0.Runtime.p05_segmentsSetup_first
#guard_axioms Wave0.Runtime.p05_segmentsCold_first
