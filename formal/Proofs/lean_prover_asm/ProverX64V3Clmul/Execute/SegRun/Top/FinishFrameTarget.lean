import ProverX64V3Clmul.Execute.SegRun.Top.FinishFrameCut
import ProverAsm.Heavy

/-!
# P.07: the statement of `finishFrame`, written out

`finishFrame` is `FinishFrame`, written out. It is that statement by definition (`finishFrame_eq`), so its theorem proves it (`finishFrame_holds`).
-/

namespace Deployment.P07.Target

section

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg SegOut RunSegs segMachine mergeAll LinksBy)
open ProverAsm.Model.Trace (Emit)
open ProverX64V3Clmul ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Execute.SegRun.Top
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.DispKit (LibraryAnswers FirstAt cutHost)

/-- **P.07: from the workers' join (2131) to `finish` (3625), or to a refused allocation.** At the join all workers of the pass from `s` have ended (`AtRan`), and in the model the segments `gs` succeed and their merge gives `w`.

**Why `LinksBy s` is a premise.** It bounds the model's lists of linked cells at the head of the pass; `finish_at_join` has it at each dispatch of the run. By review only, not by a proof, the statement is false without it: with a list of `2 ^ 60` links the
next link asks the allocator for `2 ^ 63` bytes, and the run stops at the capacity overflow, which is no refused allocation.

**The pool's place** (`PoolHeld`) is asked only where the call's writes stay off its reads (`ReadsOff`). `finishFrame_first_of_landed` has the same conclusion from `AtSite` alone, with these two facts as premises.

**First arrival.** No state before the end is at the address of 3625 (`FirstAt`). So a run that comes there without the claim, and that stops later, does not meet the text.

**The C library** is given by its answers (`LibraryAnswers`), as its contracts are needed at the host with data at 3625 (`cutHost`) too. There is no dispatch to the pool on the way, so nothing of the pool is asked. `__tls_get_addr`'s stub is code of the linked file: a run of it does not pass 3625.

**An example**: `Runtime.Witness.Joint.Launch.finishFrame_met`, a state that meets all premises, on a host with two threads. -/
def finishFrame [H : Host] (fns : List (Kraken.Label × List Directive)) (libcStack : Nat) (tls : BitVec 64) : Prop :=
  ∀ (c : SegRun.Top.Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat) (es : List Emit) (bl own : List Region) (σ : RtState) (tb : Option GPowHdr) (st : MachineState)
    (ob : BitVec 64) (s' : WalkState GPow) (gs : List SegOut) (w : WalkState GPow) (z : StackParts),
    -- the library, the stack, the placed code
    LibraryAnswers c.rt libcStack tls → @PltJmp (cutHost H (c.k + 3625)) "__tls_get_addr" → libcStack ≤ c.S →
    PinnedCalleePlacement fns mergeCode → NativeRustcX64.Placed SegmentsRun.code c.k →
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
    -- at 3625, or at a refused allocation, and at no state before is the run at the address of 3625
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

theorem finishFrame_eq : @Deployment.P07.Target.finishFrame = @ProverX64V3Clmul.Execute.SegRun.Top.FinishFrame := rfl

theorem finishFrame_holds [Host] (fns : List (Kraken.Label × List Directive)) (libcStack : Nat) (tls : BitVec 64) :
    Deployment.P07.Target.finishFrame fns libcStack tls := ProverX64V3Clmul.Execute.SegRun.Top.finishFrame

end

#guard_axioms finishFrame_eq
#guard_axioms finishFrame_holds

end Deployment.P07.Target
