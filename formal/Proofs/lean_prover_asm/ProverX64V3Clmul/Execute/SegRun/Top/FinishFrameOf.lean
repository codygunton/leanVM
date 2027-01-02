module

public import ProverX64V3Clmul.Execute.SegRun.Top.ColdNext
public import ProverX64V3Clmul.Execute.SegRun.Top.FinishFrame
public import ProverX64V3Clmul.Execute.SegRun.Top.SegCuts
public import Bridge.ProverX64V3Clmul.Code.Execute.PredictionArgs
public import Bridge.ProverX64V3Clmul.Code.Execute.MemClosure20
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteCellClosure0
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteCellGrowOne
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteCellHashMap
public import Bridge.ProverX64V3Clmul.Code.Runtime.ReserveCore
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteFoldClosure02
public import Bridge.ProverX64V3Clmul.Code.Execute.MemGrow
public import Bridge.ProverX64V3Clmul.Code.Execute.MemLink
public import Bridge.ProverX64V3Clmul.Code.Execute.MemConflict
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegmentSegment
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteCellVec
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteRunVec2
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecErrorNew
public import Bridge.ProverX64V3Clmul.Code.Execute.MemSpread
public import Bridge.ProverX64V3Clmul.Code.Execute.TraceRowSetRowSet
public import Bridge.ProverX64V3Clmul.Code.Isa.RawVecInnerFinishGrow
public import Bridge.ProverX64V3Clmul.Code.Isa.RustcRustAlloc
public import Bridge.ProverX64V3Clmul.Code.Isa.RawVecInnerFinishGrow2
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteExecErrorResult2
public import Bridge.ProverX64V3Clmul.Code.Runtime.FinishGrowCore
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtPad
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtPadIntegral
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtStrCore
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtStrVerifier
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtString
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtU32
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtUsize
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtWrite
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtWritePrefix
public import Bridge.ProverX64V3Clmul.Code.Runtime.FormatInner
public import Bridge.ProverX64V3Clmul.Code.Runtime.ReserveAlloc
public import Bridge.ProverX64V3Clmul.Code.Runtime.StringWriteStr
public import Bridge.ProverX64V3Clmul.Code.Std.AllocGlobal
public import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne7
public import Bridge.ProverX64V3Clmul.Code.Std.RawVecInnerFinishGrow
public import ProverX64V3Clmul.Runtime.CutHost
public import ProverX64V3Clmul.Runtime.LibraryAnswers
import ProverX64V3Clmul.Execute.SegRun.Top.MergeLibPlaced
import ProverX64V3Clmul.Runtime.HostSame
meta import ProverX64V3Clmul.Runtime.HostSame
import ProverAsm.Heavy

/-!
# From the joined segments to `finish`, from the call's own premises (x86-64)

- **`FinishFrame`**, `finishFrame`: `finish_frame_of_pre` as one statement. The premises are the library's contracts, the placed code, the precondition of `segments::run`'s call, and the state at the
  join; the pool may be there from the start, or this dispatch sets it up (`ColdSetupAt`);
- **`finish_at_join`**, `finish_at_dispatch`: at each dispatch of the run its premises on the state hold. `LinksBy` is the bound that the loop proves (`LoopBy`).

**Not said.** What the call may write is no premise here. `SiteIn` asks that the pool stays off what the call reads, if the call keeps its reads (`ReadsOff`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.X64
open ProverX64V3Clmul.DispKit (LibraryAnswers FirstAt cutHost)
open ProverX64V3Clmul.DispKit (firstAt_iff placed_cut placedBut_label label_noLib siteOk apart)
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg SegOut RunSegs segMachine mergeAll LinksBy)
open ProverAsm.Model.Trace (Emit)
open ProverX64V3Clmul
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Runtime (AllocAbort)

@[expose] public section

/-- The code of the formatting path below `ExecError::new`. The C library's functions that it calls are not here: `RuntimeContracts` has them. -/
def errorFormatCode : List (List Directive) :=
  [Runtime.FormatInner.code, Runtime.FmtWrite.code, Runtime.StringWriteStr.code,
   Runtime.ReserveAlloc.code, Runtime.FmtPad.code, Runtime.FmtPadIntegral.code,
   Runtime.FmtWritePrefix.code, Runtime.FmtStrVerifier.code, Runtime.FmtStrCore.code,
   Runtime.FmtString.code, Runtime.FmtUsize.code, Runtime.FmtU32.code]

/-- The code of the functions that the merge calls. -/
def mergeCode : List (List Directive) :=
  [MemGrow.code, MemLink.code, MemConflict.code, MemSpread.code, MemClosure20.code,
   ExecuteCellClosure0.code, ExecuteCellGrowOne.code, ExecuteCellHashMap.code, ExecuteCellVec.code,
   ExecErrorNew.code, PredictionArgs.code, ExecuteRunVec2.code, SegmentsSegmentSegment.code,
   TraceRowSetRowSet.code, ExecuteFoldClosure02.code, Isa.RustcRustAlloc.code,
   Isa.RawVecInnerFinishGrow.code, Runtime.ReserveCore.code, Runtime.FinishGrowCore.code,
   Std.RawVecGrowOne7.code, Std.AllocGlobal.code, ExecuteExecErrorResult2.code] ++ errorFormatCode

/-- **The functions `fns` are placed on the host, and the bodies `localBodies` are among them**, each as its own list of directives. `Placed` speaks of code; `FileAt` speaks of data alone. -/
def PinnedCalleePlacement [Host] (fns : List (Kraken.Label × List Directive))
    (localBodies : List (List Directive)) : Prop :=
  localBodies ⊆ fns.map Prod.snd ∧ ∀ f ∈ fns, ∃ k, Placed f.2 k

/-- What the pool's setup in a dispatch may write, and `IN_TASK`. -/
def ColdSetupWrites [Host] (tls : BitVec 64) (threads : Nat) (q : BitVec 64) : Prop :=
  PoolWrites tls threads q ∨ InRange (tls + addrOf inTaskDtpoffLabel) 1 q

/-- **The pool's setup in a dispatch of the call `c`**, from its launch `start` to its end `warm` (2028): the runtime goes from `σ` to `σ1`, with the new blocks `pn`, and memory changes in
`ColdSetupWrites` only. The call goes on as `c.rebase σ1 pn`. -/
def ColdSetupAt [Host] (c : SegRun.Top.Ctx) (σ σ1 : RtState) (pn : List Region)
    (start warm : MachineState) : Prop :=
  (∃ lv tb0, Sofar c σ lv tb0 start.data.dmem) ∧
  c.At 2028 warm ∧ (∀ b ∈ pn, b ∈ σ1.live ∧ b ∉ σ.live) ∧
    SetupStep c (ColdSetupWrites (σ.tls 0) c.threads) σ start.data.dmem σ1 warm.data.dmem

/-- **The merge of a pass's segments.** At 2131 all workers of the pass from `s` have joined (`AtRan`), and in the model the segments `gs` succeed and their merge gives `w`. Then the machine reaches `finish` (3625) with
everything that `finish` asks, or it ends at a refused allocation; **and no state before is at the address of 3625** (`FirstAt`).

**The library** is given by its answers (`LibraryAnswers`): its contracts are needed at the host with data at 3625 (`cutHost`), and a contract at the host itself does not give them. So is that of the stub of `__tls_get_addr`, which is code of the linked file: to run it does not pass 3625.
`LinksBy s` holds at each pass of the loop (`finish_at_join`). -/
def FinishFrame [H : Host] (fns : List (Kraken.Label × List Directive)) (libcStack : Nat) (tls : BitVec 64) : Prop :=
  ∀ (c : SegRun.Top.Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat) (es : List Emit) (bl own : List Region) (σ : RtState) (tb : Option GPowHdr) (st : MachineState)
    (ob : BitVec 64) (s' : WalkState GPow) (gs : List SegOut) (w : WalkState GPow) (z : StackParts),
    -- the library, the stack, the placed code
    LibraryAnswers c.rt libcStack tls → @PltJmp (cutHost H (c.k + 3625)) "__tls_get_addr" → libcStack ≤ c.S →
    PinnedCalleePlacement fns mergeCode → Placed SegmentsRun.code c.k →
    -- the run is in the thread of the host
    st.data.fsBase = Host.tp →
    -- the call: `c` is the call as it started, or as it goes on after a dispatch that set the pool up
    (∀ q, c.KSreads q → c.K.reads q) →
    (∃ entry : SegRun.Top.Ctx, NoWrap entry.pl 48 ∧
      ExecOnce.SegRunPre entry.K entry.E entry.rt entry.S entry.σ0 entry.plan entry.prog entry.threads entry.x0 entry.es0 entry.bl0 entry.tb0 entry.m0 ∧
      (c = entry ∨ ∃ σ0 σ1 pn launch warm, ColdSetupAt entry σ0 σ1 pn launch warm ∧ c = entry.rebase σ1 pn)) →
    -- the state at the join: the workers' results, the pool, the address `ob` of the results
    Merge.AtRan c s t yp p n es bl own σ tb st →
    SiteIn c σ tb (bl ++ own) st.data.dmem →
    WordAt st.data.dmem (c.R + 536#64) 8 ob.toNat →
    -- the bound on the model's lists of linked cells at the head of the pass
    LinksBy s →
    -- the model: the segments succeed with `gs`, their merge with `w`
    RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)) →
    mergeAll (segMachine c.plan) p (Pass.bs n c.threads) ((Pass.bs n c.threads).length - 1) 0 s' gs = some w →
    (∀ P l, AtSite c P σ l tb (bl ++ own) st.data.dmem → z.Fit (c.S + WalkMem.walkFrame) P.Sd) →
    FirstAt (· = Host.addrOf (c.k + 3625)) (fun fin ↦ AllocAbort fin ∨
      ∃ bl' own' σ' tb' P l obl fx sb,
        let F := finG c P σ' l fin.data.dmem obl fx z
        c.At 3625 fin ∧ AtFin c s t yp p n es bl' own' σ' tb' fin ∧
        AtSite c P σ' l tb' (bl' ++ own') fin.data.dmem ∧ (ReadsOff c → PoolHeld c P σ' l fin.data.dmem) ∧
        z.Fit (c.S + WalkMem.walkFrame) P.Sd ∧
        F.base = ob ∧ F.L = gs.length ∧ 0 < F.L ∧
        WordAt fin.data.dmem (c.R + 984#64) 8 (2 ^ 55 - 2) ∧
        WalkMem.InsMatch c.plan c.prog ∧ F.FinPre c.rt ∧ F.OutsHeap obl ∧
        PassOff F c.ra ∧ F.FinEntry ∧ F.FixPre sb ∧ F.CntPre c.ra ∧ F.SrcPcs ∧
        F.RowSetForm fin.data.dmem) st

end

public section

variable [H : Host] {fns : List (Kraken.Label × List Directive)} {libcStack : Nat} {tls : BitVec 64}

omit [Host] in
private theorem mergeFnCodes_subset : Merge.mergeFnCodes ⊆ mergeCode := by
  intro code h
  simp only [Merge.mergeFnCodes, List.mem_cons, List.not_mem_nil, or_false] at h
  repeat' (rcases h with rfl | h)
  all_goals simp only [mergeCode, errorFormatCode, List.mem_append, List.mem_cons, true_or, or_true]

/-- The merge, for each host where `segments::run` is placed but for 3626, from the contracts of the C library. -/
private theorem finish_run [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat} {es : List Emit} {bl own : List Region} {σ : RtState} {tb : Option GPowHdr} {st : MachineState}
    {ob : BitVec 64} {s' : WalkState GPow} {gs : List SegOut} {w : WalkState GPow} {z : StackParts} (hl : LoneLib (c.rt.withBudget libcStack) tls) (hS : libcStack ≤ c.S) (hM : Merge.MergePlaced)
    (hp : PlacedBut 3626 SegmentsRun.code c.k) (hks : ∀ q, c.KSreads q → c.K.reads q)
    (hc : ∃ entry : SegRun.Top.Ctx, NoWrap entry.pl 48 ∧
      ExecOnce.SegRunPre entry.K entry.E entry.rt entry.S entry.σ0 entry.plan entry.prog entry.threads entry.x0 entry.es0 entry.bl0 entry.tb0 entry.m0 ∧
      (c = entry ∨ ∃ σ0 σ1 pn launch warm, ColdSetupAt entry σ0 σ1 pn launch warm ∧ c = entry.rebase σ1 pn))
    (hA : Merge.AtRan c s t yp p n es bl own σ tb st) (hsi : SiteIn c σ tb (bl ++ own) st.data.dmem) (hob : WordAt st.data.dmem (c.R + 536#64) 8 ob.toNat) (hlk : LinksBy s)
    (hr : RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)))
    (hm : mergeAll (segMachine c.plan) p (Pass.bs n c.threads) ((Pass.bs n c.threads).length - 1) 0 s' gs = some w)
    (hz : ∀ P l, AtSite c P σ l tb (bl ++ own) st.data.dmem → z.Fit (c.S + WalkMem.walkFrame) P.Sd) :
    Eventually (step1 Host.exe) (fun fin ↦ AllocAbort fin ∨ AtFinish c s t yp p n es ob gs z fin) st := by
  obtain ⟨e, hpl, he, hc⟩ := hc
  have hks' : ∀ q, e.KSreads q → e.K.reads q := by
    rcases hc with rfl | ⟨_, _, _, _, _, _, rfl⟩ <;> exact hks
  have hO : Origin e c := by
    rcases hc with rfl | ⟨σ0, σ1, pn, launch, warm, ⟨⟨lv, tb0, so⟩, _, hpn, H⟩, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨σ0, σ1, pn, lv, tb0, _, _, _, so, H, hpn, rfl⟩
  exact finish_frame_of_pre (mergeLib_of_lib (S := c.S + WalkMem.walkFrame) hl (by unfold WalkMem.walkFrame; omega) hM) hp he hks' hpl hO hA hlk hob hr hm hsi hz

host_same ExecOnce.SegRunPre ColdSetupAt Merge.AtRan SiteIn AtSite AllocAbort AtFinish

private theorem code_3625 : ∃ l, SegmentsRun.code[3625]? = some (.label l) := ⟨_, by decide +kernel⟩

private theorem code_3626 : ∃ i, SegmentsRun.code[3625 + 1]? = some (.instr i) := ⟨_, by decide +kernel⟩

/-- No function that the merge calls has an instruction at 3625. -/
private theorem merge_apart : (siteOk SegmentsRun.code 3625 && Merge.mergeFnCodes.all fun F ↦ apart F SegmentsRun.code) = true := by heavy_decide

/-- **The merge comes to `finish`, at the first place at its address.** -/
theorem finishFrame : FinishFrame fns libcStack tls := by
  intro c s t yp p n es bl own σ tb st ob s' gs w z hL hplt hS hP hp hb hks hc hA hsi hob hlk hr hm hz
  obtain ⟨_, h1⟩ := code_3625
  obtain ⟨_, h2⟩ := code_3626
  obtain ⟨hsite, hap⟩ := Bool.and_eq_true_iff.1 merge_apart
  have Q : HostSame (cutHost H (c.k + 3625)) H := .mask H _
  have hM : @Merge.MergePlaced (cutHost H (c.k + 3625)) := .of_codes fun code h ↦ by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp (hP.1 (mergeFnCodes_subset h))
    exact (hP.2 f hf).imp fun _ ↦ placed_cut hp hsite (List.all_eq_true.1 hap _ h)
  refine (firstAt_iff (fun a (e : a = Host.addrOf (c.k + 3625)) ↦ e ▸ label_noLib hp h1 h2) hb).2 ?_
  have r := @finish_run libcStack tls (cutHost H (c.k + 3625)) c s t yp p n es bl own σ tb st ob s' gs w z (hL.lone_mask hplt) hS hM (placedBut_label hp h1 h2) hks
    (by rw [ExecOnce.SegRunPre.hostSame _ _ Q, ColdSetupAt.hostSame _ _ Q]; exact hc) (by rw [Merge.AtRan.hostSame _ _ Q]; exact hA) (by rw [SiteIn.hostSame _ _ Q]; exact hsi) hob hlk hr hm
    (by rw [AtSite.hostSame _ _ Q]; exact hz)
  rw [AllocAbort.hostSame _ _ Q, AtFinish.hostSame _ _ Q] at r
  exact r

/-- **At the workers' join (2131) of a dispatch in the run** (`JoinedCut`), for the pass from `s` with the loop's bounds (`LoopBy`), `FinishFrame`'s premises on the state are there: `LinksBy s` from the
bounds (`SizesBy.links`), and `AtRan`, `SiteIn` and the address of the results from the join. So `finish`'s entry follows, as in `FinishFrame`.

- `LoopBy`: at the first pass `loopBy_seed`, at each later one `LoopBy.pass`; `segRun_cuts` and `prove_to_segcuts` have it beside the cuts (`bounds`).
- `JoinedCut`: `cuts_of_launch` and `cuts_of_ready`, for each dispatch of each pass, with a pool or with the pool that the dispatch sets up.
- The call's own premises in `FinishFrame` (the library, the stack, the placed code, `SegRunPre`, what the workers read) are used up in `JoinedCut`: they are `CallLib` there, which `RunCall.libs` gives. -/
theorem finish_at_join {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat} {st : MachineState} (hs : Serial.LoopBy s) (h : JoinedCut c s t yp p n st) :
    LinksBy s ∧ ∃ (es : List Emit) (bl own : List Region) (σ : RtState) (tb : Option GPowHdr) (ob : BitVec 64),
      Merge.AtRan c s t yp p n es bl own σ tb st ∧ SiteIn c σ tb (bl ++ own) st.data.dmem ∧ WordAt st.data.dmem (c.R + 536#64) 8 ob.toNat ∧
      ∀ (s' w : WalkState GPow) (gs : List SegOut) (z : StackParts), RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)) →
        mergeAll (segMachine c.plan) p (Pass.bs n c.threads) ((Pass.bs n c.threads).length - 1) 0 s' gs = some w →
        (∀ P l, AtSite c P σ l tb (bl ++ own) st.data.dmem → z.Fit (c.S + WalkMem.walkFrame) P.Sd) →
        Eventually (step1 Host.exe) (fun fin ↦ AllocAbort fin ∨ AtFinish c s t yp p n es ob gs z fin) st :=
  let ⟨es, bl, own, σ, tb, ob, h1, h2, _, h4, h5⟩ := h
  ⟨hs.sizes.links, es, bl, own, σ, tb, ob, h1, h2, h4, h5⟩

/-- **From the launch (2006) of each dispatch in the run**, with the loop's bounds: the join with `finish_at_join`, or a stop. The call goes on as `c'` (`GoesOn`): `c`, or `c` after the pool's setup.
`h`: `segRun_cuts`, `prove_to_segcuts` (the first dispatch) and `cuts_of_ready` (each one) have it. -/
theorem finish_at_dispatch {Stop : MachineState → Prop} {off : Nat} {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat} {st : MachineState} (hs : Serial.LoopBy s)
    (h : DispatchCuts Stop off c s t yp p n st) :
    LinksBy s ∧ Eventually (step1 Host.exe) (fun st' ↦ Stop st' ∨ ∃ c', GoesOn c off c' ∧ ∃ (es : List Emit) (bl own : List Region) (σ : RtState) (tb : Option GPowHdr) (ob : BitVec 64),
      Merge.AtRan c' s t yp p n es bl own σ tb st' ∧ SiteIn c' σ tb (bl ++ own) st'.data.dmem ∧ WordAt st'.data.dmem (c'.R + 536#64) 8 ob.toNat ∧
      ∀ (s' w : WalkState GPow) (gs : List SegOut) (z : StackParts), RunSegs (segMachine c'.plan) p (Pass.bs n c'.threads) 0 yp (some (s', gs)) →
        mergeAll (segMachine c'.plan) p (Pass.bs n c'.threads) ((Pass.bs n c'.threads).length - 1) 0 s' gs = some w →
        (∀ P l, AtSite c' P σ l tb (bl ++ own) st'.data.dmem → z.Fit (c'.S + WalkMem.walkFrame) P.Sd) →
        Eventually (step1 Host.exe) (fun fin ↦ AllocAbort fin ∨ AtFinish c' s t yp p n es ob gs z fin) st') st :=
  ⟨hs.sizes.links, h.2.mono fun _ h ↦ h.imp_right fun ⟨c', h1, h2⟩ ↦ ⟨c', h1, (finish_at_join hs h2).2⟩⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.finishFrame
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.finish_at_join
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.finish_at_dispatch
