import ProverX64V3Clmul.Runtime.Witness.Joint.Launch.ColdLaunch
import ProverX64V3Clmul.Shim.PoolEntry.FrozenAtProver
import ProverX64V3Clmul.Shim.PoolEntry.FrozenFixed
import ProverAsm.Heavy

/-!
# P.05: the segments' dispatch, with two threads

The premises of the clauses of `P05DispatchFixed` that speak of the dispatch of `segments::run`, at the launches of `AtLaunch.lean` (a pool of two threads) and `ColdLaunch.lean` (no pool). The job is the prover's own: the claims walk the
two segments of the prediction.

- `jobAt`: the job of the segments for a call and a memory;
- `warm_job`, `cold_job`: it is a job that the pool may run, at the launch and at each pool that the setup makes (`ColdPool`), and its claims stop only at a failed allocation;
- **`dispatch_warm_two`**, **`dispatch_cold_two`**: all premises of the clauses hold together; `WarmMet.goes`, `ColdMet.goes`: the clauses applied there.

**What it does not show**: a run that sets the pool up (the heap is full).
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint.Launch

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr VecHdrAt)
open ProverAsm.Model.Execute (Plan WalkState Mem Cell)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (segmentCount Prediction Arg)
open ProverAsm.Contract.Prove.EntryImage (Image)
open ProverX64V3Clmul.DispKit (PoolInitEnds)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce ProverX64V3Clmul.Execute.WalkMem ProverX64V3Clmul.Execute.SegRun.Top
open ProverX64V3Clmul.Execute.SegRun.Worker (SegJob)
open ProverX64V3Clmul.Pool.FinishCall (SiteG)
open ProverX64V3Clmul.Pool.SegRun (CellOut segJob)
open Frozen.P06
open Frozen.P05 (code_at_prover p05_dispatch_fixed)
open Wave0.Runtime (BodiesPlaced RuntimeBodies)

section
variable [Host]

/-- The headers of the worker's objects, which a job names. -/
structure JobHdrs where
  hc : VecHdr
  hd : VecHdr
  ha : VecHdr
  hpv : VecHdr
  hs : VecHdr
  hcv : VecHdr
  ent : Nat → BitVec 64 × Nat
  pcs : Nat

/-- **What names a launch**: the walk's state, the prediction, the lengths, the outputs, the pages and the blocks. -/
structure JobOf where
  yp : WalkState GPow
  p : Prediction Arg
  n : Nat
  S : Nat
  ob : BitVec 64
  pg : Nat → BitVec 64
  r : Prep.Fx
  bl : List Region
  own : List Region

/-- The headers `h` are those in the memory `d`. -/
def JobOf.At (x : JobOf) (c : SegRun.Top.Ctx) (d : DataMem) (h : JobHdrs) : Prop := Prep.LHdrs c x.yp x.p x.n x.ob x.pg x.bl x.own d h.hc h.hd h.ha h.hpv h.hs h.hcv h.ent h.pcs

instance : Nonempty JobHdrs :=
  let h : VecHdr := ⟨0, 0⟩
  ⟨⟨h, h, h, h, h, h, fun _ ↦ (0, 0), 0⟩⟩

/-- **The job of the segments** for the call `c` with the memory `d`, whose headers are read from `d`. -/
noncomputable def jobAt (x : JobOf) (c : SegRun.Top.Ctx) (d : DataMem) : SegJob GPow :=
  let h := Classical.epsilon (x.At c d)
  Prep.launchJob c x.S x.yp x.p x.n x.ob x.pg x.r x.bl x.own h.hc h.hd h.ha h.hpv h.hs h.hcv h.ent h.pcs

/-- What the claims read, as the pool sees it. -/
def jobReads (x : JobOf) (tb : Option GPowHdr) (c : SegRun.Top.Ctx) (d : DataMem) : BitVec 64 → Prop := Prep.jobBytes (jobAt x c d) d tb

/-- What a claim reads outside the blocks that it makes. -/
def jobFixed (x : JobOf) (c : SegRun.Top.Ctx) (d : DataMem) : BitVec 64 → Prop := (jobAt x c d).Rd d

/-- What all claims write. -/
def jobWrites (x : JobOf) (c : SegRun.Top.Ctx) (d : DataMem) (q : BitVec 64) : Prop := (jobAt x c d).Wr 0 (jobAt x c d).segs q ∨ InRange (addrOf tableLabel) tableBytes q

/-- What one claim writes. -/
def jobClaim (x : JobOf) (c : SegRun.Top.Ctx) (d : DataMem) (cl : Claim) (q : BitVec 64) : Prop := (cl.stop ≤ (jobAt x c d).segs ∧ (jobAt x c d).W cl q) ∨ (tableCellZ (jobAt x c d).Pages).A q

/-- **The end of the job**: each claim has walked its segments (`SegJob.Ran`). -/
def JobEnds (x : JobOf) (l : Nat → BitVec 64 × Nat) (c : SegRun.Top.Ctx) (P : PoolPlace) (σ : RtState) (d : DataMem) : MachineData → DataMem → RtState → (Nat → BitVec 64 × Nat) → Prop :=
  CellOut (site c P σ l d) (jobAt x c d).segs (tableCellZ (jobAt x c d).Pages) (jobAt x c d).Ran

variable {c : SegRun.Top.Ctx} {s t : WalkState GPow} {x : JobOf} {es : List ProverAsm.Model.Trace.Emit} {σ : RtState} {tb : Option GPowHdr} {st : MachineState} {P : PoolPlace} {l : Nat → BitVec 64 × Nat}

/-- The job at a launch, with a pool: it may run there, and its claims stop only at a failed allocation. -/
theorem warm_job (hr : Prep.ClaimRuns AllocAbort c x.S) (L : Prep.LIn c s t x.yp x.p x.n es x.bl x.own σ tb x.ob x.pg x.r st) (hcnt : Prep.CountsBy s) (A : PoolSite c P σ l tb (x.bl ++ x.own) st.data.dmem)
    (hSd : P.Sd = x.S + SegRun.workerFrame) (hdr : DrainSpecMachine c.rt P.Sd P.cell P.off) (hro : ∀ q, RoByte c q → QuietRo (site c P σ l st.data.dmem) q) :
    let d := st.data.dmem
    (site c P σ l d).JobPreWide (segJob (segmentCount x.n c.threads) (jobReads x tb c d) (jobFixed x c d) (jobWrites x c d) (jobClaim x c d)) ∧
      ∀ e, SameOutside d e (InRange (site c P σ l d).it 1) →
        (site c P σ l d).JobRunsIn c.rt (segJob (segmentCount x.n c.threads) (jobReads x tb c d) (jobFixed x c d) (jobWrites x c d) (jobClaim x c d)) 16 e (JobEnds x l c P σ d) AllocAbort := by
  obtain ⟨hc, hd, ha, hpv, hs, hcv, ent, pcs, hH⟩ := L.hdrs
  have H : x.At c st.data.dmem (Classical.epsilon (x.At c st.data.dmem)) := Classical.epsilon_spec (p := x.At c st.data.dmem) ⟨⟨hc, hd, ha, hpv, hs, hcv, ent, pcs⟩, hH⟩
  obtain ⟨v, hv, hyp⟩ := L.launch.pass
  exact ⟨Prep.launch_jobPre (S := x.S) L H A hro, fun e he ↦ hr L H (Prep.launch_room hcnt hv hyp) A hSd hdr hro he⟩

/-- **The job at each pool that the setup makes in the call** (`ColdPool`). -/
theorem cold_job {I : Image} {tls : BitVec 64} {off Sd : Nat} {line : BitVec 64 × Nat} (hr : ∀ σ1 pn, Prep.ClaimRuns AllocAbort (c.rebase σ1 pn) x.S)
    (L : Prep.LIn c s t x.yp x.p x.n es x.bl x.own σ tb x.ob x.pg x.r st) (hcnt : Prep.CountsBy s) (C : SegRun.Top.ColdSite I c σ tls off line st.data.dmem) (held : ColdHeld c σ tls line tb (x.bl ++ x.own) st.data.dmem)
    (hW : ∀ q, ColdSetupWrites tls c.threads q → c.E.writes c.m0 q ∧ ¬ TableMem tb q ∧ ¬ c.E.reads (c.virt st.data.dmem) q ∧ ¬ RoByte c q)
    (hro : ∀ q, RoByte c q → Plain c σ tls line st.data.dmem q)
    (hgr : ∀ ctrl : BitVec 64, WordAt st.data.dmem (c.ma + 696#64) 8 ctrl.toNat → WordAt st.data.dmem (c.ma + 704#64) 8 0 → ∀ q, InRange ctrl 16 q → Plain c σ tls line st.data.dmem q)
    (hSd : Sd = x.S + SegRun.workerFrame) (hdr : DrainSpecMachine c.rt Sd (tls + addrOf workerIdDtpoffLabel) off) {pn : List Region} {p wp : BitVec 64} {σ' : RtState} {d' : DataMem}
    (A : ColdPool c σ tls off Sd line (x.bl ++ x.own) tb st.data.dmem pn p wp σ' d') :
    let c' := c.rebase σ' pn
    let P := coldPlace σ' tls p wp off Sd
    (site c' P σ' (coldLines line) d').JobPreWide (segJob (segmentCount x.n c.threads) (jobReads x tb c' d') (jobFixed x c' d') (jobWrites x c' d') (jobClaim x c' d')) ∧
      ∀ e, Kept d' e → SameOutside d' e (InRange (tls + addrOf inTaskDtpoffLabel) 1) →
        (site c' P σ' (coldLines line) d').JobRunsIn c.rt (segJob (segmentCount x.n c.threads) (jobReads x tb c' d') (jobFixed x c' d') (jobWrites x c' d') (jobClaim x c' d')) 16 e
          (JobEnds x (coldLines line) c' P σ' d') AllocAbort := by
  intro c' P
  have b := L.launch.base
  have hP : ProverX64V3Clmul.Execute.SegRun.Top.PoolOff c (x.bl ++ x.own) st.data.dmem (fun q ↦ PoolWrites tls c.threads q ∨ InRange (tls + addrOf inTaskDtpoffLabel) 1 q) := fun q hq ↦ by
    obtain ⟨o, ho, hin⟩ := Prep.setupW_obj hq
    refine ⟨fun h ↦ (hW q hq).2.2.2 (constRead_ro h), fun ⟨y, hy, hyq⟩ ↦ ?_, fun ctrl h1 h2 h3 ↦ (hgr ctrl h1 h2 q h3).2.2.2.2.1 o ho hin⟩
    rcases List.mem_append.1 hy with hy | hy
    · exact (held.objs q (.inl ⟨y, hy, hyq⟩)).1.2.2.2.2.1 o ho hin
    · exact ((C.cold.image _ (ProverAsm.Contract.Prove.EntryImage.Obj.region (ProverAsm.Contract.Prove.EntryImage.setupObj_in C.sub ho))).2 q hin).2 y (L.sofar.live_of_lv hy) hyq
  have L1 : Prep.LIn c' s t x.yp x.p x.n es x.bl x.own σ' tb x.ob x.pg x.r ⟨{ st.data with dmem := d' }, Host.addrOf (c.k + 2006)⟩ :=
    L.setup (st1 := ⟨{ st.data with dmem := d' }, Host.addrOf (c.k + 2006)⟩) A.step hP (fun q hq ↦ (hW q hq).2.1) A.frame A.new A.sofar b.at'.2 b.df
  obtain ⟨h1, h2⟩ := warm_job (c := c') (P := P) (l := coldLines line) (hr σ' pn) L1 hcnt A.pool hSd hdr fun q hq ↦ A.quiet q (hro q hq)
  exact ⟨h1, fun e _ he ↦ h2 e (by show SameOutside d' e (InRange (σ'.tls 0 + addrOf inTaskDtpoffLabel) 1); rw [A.main]; exact he)⟩

/-! ## The premises -/

/-- **The premises of `seg_dispatch_in` in `P05DispatchFixed`**, the outer ones first, for the site `F`, the job `J`, `Rd`, `Wr`, `W` of `n` claims and its end `E`, at the state `st`. -/
structure WarmMet (rt : Runtime) (tb cell : BitVec 64) (off k n : Nat) (F : SiteG) (J Rd Wr : BitVec 64 → Prop) (W : Claim → BitVec 64 → Prop)
    (E : MachineData → DataMem → RtState → (Nat → BitVec 64 × Nat) → Prop) (st : MachineState) : Prop where
  bodies : BodiesPlaced RuntimeBodies
  places : F.tbs 0 = tb ∧ F.cell = cell ∧ F.off = off
  code : NativeRustcX64.Placed SegmentsRun.code k
  budget : rt.budget ≤ F.Sd
  ctx : F.PassCtx rt
  clear : WordAt F.d F.it 1 0
  inTask : WordAt F.d (F.R + BitVec.ofNat 64 64) 8 F.it.toNat
  count : WordAt F.d (F.R + BitVec.ofNat 64 72) 8 n
  job : F.JobPreWide (segJob n J Rd Wr W)
  runs : 2 ≤ F.T → ∀ e, Kept F.d e → SameOutside F.d e (InRange F.it 1) → F.JobRunsIn rt (segJob n J Rd Wr W) 16 e E AllocAbort
  pc : st.pc = Host.addrOf (k + 2006)
  rsp : NativeRustcX64.reg st.data .rsp = F.R
  df : st.data.df = false
  mem : st.data.dmem = F.d

/-- The clause at a state with its premises, where `TOPOLOGY` has two threads or more: the pool has run the job. -/
theorem WarmMet.goes {rt : Runtime} {S : Nat} {tb cell : BitVec 64} {off k n : Nat} {F : SiteG} {J Rd Wr : BitVec 64 → Prop} {W : Claim → BitVec 64 → Prop}
    {E : MachineData → DataMem → RtState → (Nat → BitVec 64 × Nat) → Prop} {st : MachineState} (h : WarmMet rt tb cell off k n F J Rd Wr W E st) (hT : 2 ≤ F.T) :
    Eventually (step1 Host.exe) (fun st' ↦ AllocAbort st' ∨ (st'.pc = Host.addrOf (k + 2131) ∧ Pool.SegRun.SegOut F rt (segJob n J Rd Wr W) E (NativeRustcX64.reg st.data .rbx) st'.data)) st :=
  (((p05_dispatch_fixed (S := S) h.bodies).2.1 F h.places.1 h.places.2.1 h.places.2.2) _ h.code h.budget h.ctx h.clear h.inTask _ _ _ _ _ h.count h.job _ h.runs h.pc h.rsp h.df h.mem).mono
    fun _ h ↦ h.imp_right fun h ↦ h.elim (fun h ↦ absurd hT (Nat.not_le.2 h.2.1)) fun h ↦ ⟨h.1, h.2.2⟩

/-- **The premises of `cold_setup_named` and `seg_cold_named` in `P05DispatchFixed`**, the outer ones first, for the call `c`, the image `I`, the job `J`, `Rd`, `Wr`, `W` of `n` claims and its end `E`, at the state `st`. -/
structure ColdMet (rt : Runtime) (S : Nat) (tb : BitVec 64) (off Sd n : Nat) (c : SegRun.Top.Ctx) (I : Image) (σ : RtState) (line : BitVec 64 × Nat) (lv : List Region) (tbl : Option GPowHdr)
    (J Rd Wr : SegRun.Top.Ctx → DataMem → BitVec 64 → Prop) (W : SegRun.Top.Ctx → DataMem → Claim → BitVec 64 → Prop)
    (E : SegRun.Top.Ctx → PoolPlace → RtState → DataMem → MachineData → DataMem → RtState → (Nat → BitVec 64 × Nat) → Prop) (st : MachineState) : Prop where
  bodies : BodiesPlaced RuntimeBodies
  rt_eq : c.rt = rt
  code : NativeRustcX64.Placed SegmentsRun.code c.k
  init : PoolInitEnds c.rt S tb off
  budget : c.rt.budget ≤ Sd
  site : SegRun.Top.ColdSite I c σ tb off line st.data.dmem
  fit : Pool.FinishCall.FrameFit (c.S + walkFrame) c.R
  align : c.R.toNat % 16 = 0
  stack : S ≤ c.S + walkFrame ∧ 8 ≤ c.S + walkFrame ∧ Sd + drainFrame + 232 ≤ c.S + walkFrame
  sofar : Sofar c σ lv tbl st.data.dmem
  held : ColdHeld c σ tb line tbl lv st.data.dmem
  table : DlogTableAt c.σ0 c.m0.dmem c.tb0
  writes : ∀ q, PoolWrites tb c.threads q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q → c.E.writes c.m0 q ∧ ¬ TableMem tbl q ∧ ¬ c.E.reads (c.virt st.data.dmem) q ∧ ¬ RoByte c q
  objs : ∀ r ∈ objRegions c, 0 < r.2 ∧ NoWrap r.1 r.2
  env : ∀ P σ' l' d', PoolHome c P σ' l' d' → c.E.Ok σ' (c.virt d') c.threads
  clear : WordAt st.data.dmem (tb + addrOf inTaskDtpoffLabel) 1 0
  inTask : WordAt st.data.dmem (c.R + BitVec.ofNat 64 64) 8 (tb + addrOf inTaskDtpoffLabel).toNat
  count : WordAt st.data.dmem (c.R + BitVec.ofNat 64 72) 8 n
  job : ∀ pn p wp σ' d', ColdPool c σ tb off Sd line lv tbl st.data.dmem pn p wp σ' d' →
    (SegRun.Top.site (c.rebase σ' pn) (coldPlace σ' tb p wp off Sd) σ' (coldLines line) d').JobPreWide (segJob n (J (c.rebase σ' pn) d') (Rd (c.rebase σ' pn) d') (Wr (c.rebase σ' pn) d') (W (c.rebase σ' pn) d')) ∧
      ∀ e, Kept d' e → SameOutside d' e (InRange (tb + addrOf inTaskDtpoffLabel) 1) →
        (SegRun.Top.site (c.rebase σ' pn) (coldPlace σ' tb p wp off Sd) σ' (coldLines line) d').JobRunsIn c.rt (segJob n (J (c.rebase σ' pn) d') (Rd (c.rebase σ' pn) d') (Wr (c.rebase σ' pn) d') (W (c.rebase σ' pn) d')) 16 e
          (E (c.rebase σ' pn) (coldPlace σ' tb p wp off Sd) σ' d') AllocAbort
  pc : st.pc = Host.addrOf (c.k + 2006)
  rsp : NativeRustcX64.reg st.data .rsp = c.R
  df : st.data.df = false

/-- The clauses at a state with their premises: the setup comes to the dispatch's lock (2028), and the dispatch to its end (2131), or the run stops at a named end of the setup or at a failed allocation of a claim. -/
theorem ColdMet.goes {rt : Runtime} {S : Nat} {tb cell : BitVec 64} {off Sd n : Nat} {c : SegRun.Top.Ctx} {I : Image} {σ : RtState} {line : BitVec 64 × Nat} {lv : List Region} {tbl : Option GPowHdr}
    {J Rd Wr : SegRun.Top.Ctx → DataMem → BitVec 64 → Prop} {W : SegRun.Top.Ctx → DataMem → Claim → BitVec 64 → Prop}
    {E : SegRun.Top.Ctx → PoolPlace → RtState → DataMem → MachineData → DataMem → RtState → (Nat → BitVec 64 × Nat) → Prop} {st : MachineState} (h : ColdMet rt S tb off Sd n c I σ line lv tbl J Rd Wr W E st) :
    Eventually (step1 Host.exe) (fun st' ↦ DispKit.PoolEndIn tb off st st' ∨ st'.pc = Host.addrOf (c.k + 2028)) st ∧
      Eventually (step1 Host.exe) (fun st' ↦ DispKit.PoolEndIn tb off st st' ∨ AllocAbort st' ∨ st'.pc = Host.addrOf (c.k + 2131)) st := by
  obtain ⟨h1, h2⟩ := (p05_dispatch_fixed (cell := cell) h.bodies).1 c h.rt_eq
  exact ⟨(h1 _ _ (Sd := Sd) h.code h.init h.site h.fit h.align h.stack.1 h.stack.2.1 h.clear h.inTask h.pc h.rsp h.df rfl).mono fun _ h ↦ h.imp_right (·.1),
    (h2 _ _ _ _ _ _ _ _ _ h.code h.init h.budget h.site h.fit h.align h.stack.1 h.stack.2.2 h.sofar h.held h.table h.writes h.objs h.env h.clear h.inTask h.count _ _ _ _ h.job h.pc h.rsp h.df rfl).mono
      fun _ h ↦ h.imp_right fun h ↦ h.imp_right (·.1)⟩

end

/-- The launch's job. -/
noncomputable def loopJob (S : Nat) (pg : Nat → BitVec 64) (r : Prep.Fx) : JobOf := ⟨St 5, pred, 22, S, obA, pg, r, blV, ownV ++ []⟩

/-- **All premises of the clause with the pool set up hold at one state**: two threads in `TOPOLOGY`, a pool, and a launch of two segments. -/
theorem dispatch_warm_two : ∃ (_ : Host) (rt : Runtime) (tb cell : BitVec 64) (off k : Nat) (F : SiteG) (J Rd Wr : BitVec 64 → Prop) (W : Claim → BitVec 64 → Prop)
    (E : MachineData → DataMem → RtState → (Nat → BitVec 64 × Nat) → Prop) (st : MachineState), F.T = 2 ∧ WarmMet rt tb cell off k 2 F J Rd Wr W E st := by
  obtain ⟨_, c, tls, off, Sw, P, l, R, -, S0⟩ := real_exists
  obtain ⟨σ0, xb, d0, E, S1, -⟩ := entry_of R (warm_carried R.layout) S0
  obtain ⟨σ, d, H, S, -, -⟩ := launch_of R E (warm_carried (E.lib R).2.layout) (E.warm S1) false nofun
  obtain ⟨kw, hkw⟩ := R.launch.closure
  have hC := callFacts R E
  have hS := launched R E H
  obtain ⟨pg, r, L⟩ := lin_fixed hC hS
  obtain ⟨A, ⟨h1, h2, h3⟩, hclear, -, hR, hroom⟩ := warm_of R E H S
  have hcl : Prep.ClaimRuns AllocAbort (call2 c σ0 d0) _ := claims_fixed R.runtime R.linked (c := call2 c σ0 d0) rfl hkw hroom loop_short loop_room
  have htl : (call2 c σ0 d0).σ0.tls 0 = tls := (congrFun E.ok.so.threads.1 0).trans R.tls0
  have hT : segmentCount 22 (SegRun.Top.Ctx.threads (call2 c σ0 d0)) = 2 := ec_seg R
  obtain ⟨-, -, -, hcnt, -, -, ⟨it, hsl, rfl⟩, -⟩ := hS
  obtain ⟨⟨⟨hbud, -⟩, -⟩, hdr, -⟩ := R.runtime
  obtain ⟨r1, r2, -⟩ := hroom
  have b := L.launch.base
  have J := warm_job (x := loopJob _ pg r) hcl L hcnt A (by show _ = _ - SegRun.workerFrame + SegRun.workerFrame; omega) (by rw [h2, h3]; exact hdr _ (by show c.rt.budget ≤ c.rt.budget + 6128 + SegRun.workerFrame; omega) r2) hR.1
  rw [show (loopJob (_ - SegRun.workerFrame) pg r).n = 22 from rfl, hT] at J
  exact ⟨_, c.rt, tls, tls + addrOf workerIdDtpoffLabel, off, _, _, _, _, _, _, _, machine (call2 c σ0 d0) 2006 d, R.threads, {
    bodies := fun b hb ↦ code_at_prover R.list b (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hb))))
    places := ⟨h1, h2, h3⟩
    code := (E.lib R).2.placed
    budget := by show c.rt.budget ≤ c.rt.budget + 6128 + SegRun.workerFrame; omega
    ctx := A.ctx
    clear := by
      show WordAt _ (PoolPlace.tbs _ 0 + addrOf inTaskDtpoffLabel) 1 0
      rw [h1]
      exact hclear
    inTask := by
      show WordAt _ _ 8 (PoolPlace.tbs _ 0 + addrOf inTaskDtpoffLabel).toNat
      rw [h1, ← htl, ← congrFun L.sofar.threads.1 0]
      exact hsl.inTask
    count := hT ▸ L.launch.segs
    job := J.1
    runs := fun _ e _ he ↦ J.2 e he
    pc := rfl
    rsp := b.at'.2
    df := b.df
    mem := rfl }⟩

/-- **All premises of the clauses with no pool hold at one state**: two threads in `TOPOLOGY`, no pool, and a launch of two segments. -/
theorem dispatch_cold_two : ∃ (_ : Host) (rt : Runtime) (S : Nat) (tb : BitVec 64) (off Sd : Nat) (c : SegRun.Top.Ctx) (I : Image) (σ : RtState) (line : BitVec 64 × Nat) (lv : List Region) (tbl : Option GPowHdr)
    (J Rd Wr : SegRun.Top.Ctx → DataMem → BitVec 64 → Prop) (W : SegRun.Top.Ctx → DataMem → Claim → BitVec 64 → Prop)
    (E : SegRun.Top.Ctx → PoolPlace → RtState → DataMem → MachineData → DataMem → RtState → (Nat → BitVec 64 × Nat) → Prop) (st : MachineState), c.threads = 2 ∧ PoolUninit st.data.dmem ∧ σ.live ≠ [] ∧
      ColdMet rt S tb off Sd 2 c I σ line lv tbl J Rd Wr W E st := by
  obtain ⟨_, c, tls, off, Sw, I, line, kl, R, h1, S0, cw, low, parts, K⟩ := cold_real
  obtain ⟨σ0, xb, d0, E, S1, n1⟩ := entry_of R (cold_carried R.layout) S0
  obtain ⟨σ, d, H, S, hf, -, n2⟩ := launch_of R E (cold_carried (E.lib R).2.layout) (E.ok.cold S1) true fun _ ↦ (congrFun E.ok.so.threads.1 1).trans h1
  obtain ⟨kw, hkw⟩ := R.launch.closure
  have hC := callFacts R E
  have hS := launched R E H
  obtain ⟨pg, r, L⟩ := lin_fixed hC hS
  obtain ⟨C, held, hit, hW, -, hR, hroom⟩ := coldLaunch_of R E H S cw fun q ↦ line_off E S1
  have hcl : ∀ σ1 pn, Prep.ClaimRuns AllocAbort ((call2 c σ0 d0).rebase σ1 pn) _ := fun σ1 pn ↦ claims_fixed R.runtime R.linked (c := (call2 c σ0 d0).rebase σ1 pn) rfl hkw hroom loop_short loop_room
  have htl : (call2 c σ0 d0).σ0.tls 0 = tls := (congrFun E.ok.so.threads.1 0).trans R.tls0
  have hT : segmentCount 22 (SegRun.Top.Ctx.threads (call2 c σ0 d0)) = 2 := ec_seg R
  obtain ⟨-, -, -, hcnt, -, -, ⟨it, hsl, rfl⟩, -⟩ := hS
  obtain ⟨⟨⟨hbud, -⟩, hrt, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hpool, -, -⟩, hdr, -⟩ := R.runtime
  obtain ⟨r1, r2, r3⟩ := hroom
  obtain ⟨f1, f2⟩ := frameFit_of R E
  have hlive : (pl, 2128) ∈ σ.live := H.so.swap.keeps _ (E.ok.live (E.blocks _ (List.mem_cons_self ..))) fun h ↦ (E.ok.objsIn _ h).2 (List.mem_singleton_self _)
  have b := L.launch.base
  have J := @cold_job _ _ _ _ (loopJob (c.rt.budget + 6128 + SegRun.workerFrame - SegRun.workerFrame) pg r) _ _ _ _ I tls off _ line hcl L hcnt C held hW hR.1 hR.2 (by show _ = _ - SegRun.workerFrame + SegRun.workerFrame; omega) (hdr _ (by omega) r2)
  rw [show (loopJob (c.rt.budget + 6128 + SegRun.workerFrame - SegRun.workerFrame) pg r).n = 22 from rfl, hT] at J
  exact ⟨_, c.rt, c.rt.budget, tls, off, _, call2 c σ0 d0, I, σ, line, _, _, _, _, _, _, _, machine (call2 c σ0 d0) 2006 d, R.threads, S.site.cold.once, List.ne_nil_of_mem hlive, {
    bodies := fun b hb ↦ code_at_prover R.list b (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hb))))
    rt_eq := rfl
    code := (E.lib R).2.placed
    init := R.df.pool
    budget := by show c.rt.budget ≤ _; omega
    site := C
    fit := f1
    align := f2
    stack := ⟨by omega, by omega, r3⟩
    sofar := L.sofar
    held := held
    table := L.orig.table
    writes := hW
    objs := L.layout.objs_pos
    env := fun _ _ _ _ h ↦ h.env_ok _
    clear := hit
    inTask := by
      rw [← htl, ← congrFun L.sofar.threads.1 0]
      exact hsl.inTask
    count := hT ▸ L.launch.segs
    job := fun _ _ _ _ _ A ↦ J A
    pc := rfl
    rsp := b.at'.2
    df := b.df }⟩

#guard_axioms dispatch_warm_two
#guard_axioms dispatch_cold_two
#guard_axioms WarmMet.goes
#guard_axioms ColdMet.goes

end ProverX64V3Clmul.Runtime.Witness.Joint.Launch
