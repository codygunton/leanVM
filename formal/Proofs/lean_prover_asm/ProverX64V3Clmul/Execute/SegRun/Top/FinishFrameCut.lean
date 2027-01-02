module

public import ProverX64V3Clmul.Execute.SegRun.Top.FinishFrameOf
public import ProverX64V3Clmul.Runtime.CutHost
public import ProverX64V3Clmul.Runtime.LibraryAnswers
import ProverX64V3Clmul.Execute.SegRun.Top.HostCtx
import ProverX64V3Clmul.Execute.ExecOnce.ExitUnmask
meta import ProverX64V3Clmul.Runtime.HostSame
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Merge.MergePlaced
public meta import ProverX64V3Clmul.Execute.ExecOnce.ExitUnmask
public meta import ProverX64V3Clmul.Runtime.BodyOff
import ProverAsm.Heavy

/-!
# From the joined segments to the first place at `finish` (x86-64)

**`FinishFrame`**, `finishFrame`: the merge of a pass's segments comes to `finish` (3625) with all that `finish` asks, or to a refused allocation, and no state before is at the address of 3625. It is `finish_run` at the host with data at 3625.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.X64
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg SegOut RunSegs segMachine mergeAll LinksBy)
open ProverAsm.Model.Trace (Emit)
open ProverX64V3Clmul
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Runtime (AllocAbort)

open ProverX64V3Clmul.DispKit

@[expose] public section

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

private theorem mergeFnCodes_subset : Merge.mergeFnCodes ⊆ mergeCode := by
  intro code h
  simp only [Merge.mergeFnCodes, List.mem_cons, List.not_mem_nil, or_false] at h
  repeat' (rcases h with rfl | h)
  all_goals simp only [mergeCode, errorFormatCode, List.mem_append, List.mem_cons, true_or, or_true]

private theorem code_3625 : ∃ l i, SegmentsRun.code[3625]? = some (.label l) ∧ SegmentsRun.code[3625 + 1]? = some (.instr i) := by
  have h : (match SegmentsRun.code[3625]?, SegmentsRun.code[3625 + 1]? with | some (.label _), some (.instr _) => true | _, _ => false) = true := by heavy_decide
  split at h
  · next l i h1 h2 => exact ⟨l, i, h1, h2⟩
  · cases h

/-- No function that the merge calls has an instruction at 3625, nor has the serial walk. -/
private theorem merge_apart : (siteOk SegmentsRun.code 3625 && Merge.mergeFnCodes.all fun F ↦ apart F SegmentsRun.code) = true := by heavy_decide

private theorem walk_apart : (ExecOnce.noData ExecuteMem.code && apart ExecuteMem.code SegmentsRun.code) = true := by heavy_decide

variable [H : Host] {fns : List (Kraken.Label × List Directive)} {libcStack : Nat} {tls : BitVec 64}

host_same_at ExecuteMem.code ExecOnce.SegRunPre ColdSetupAt Merge.AtRan SiteIn AtSite AllocAbort AtFinish

/-- **The merge comes to `finish`, at the first place at its address.** -/
theorem finishFrame : FinishFrame fns libcStack tls := by
  intro c s t yp p n es bl own σ tb st ob s' gs w z hL hplt hS hP hp hb hks ⟨entry, he1, he2, he3⟩ hA hsi hob hlk hr hm hz
  obtain ⟨_, _, h1, h2⟩ := code_3625
  obtain ⟨hsite, hap⟩ := Bool.and_eq_true_iff.1 merge_apart
  obtain ⟨hnd, hw⟩ := Bool.and_eq_true_iff.1 walk_apart
  have Q : HostSameAt ExecuteMem.code (cutHost H (c.k + 3625)) H := .cut hnd hp hsite hw
  have hM : @Merge.MergePlaced (cutHost H (c.k + 3625)) := @Merge.MergePlaced.of_codes (_) fun code h ↦ by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp (hP.1 (mergeFnCodes_subset h))
    exact (hP.2 f hf).imp fun _ ↦ placed_cut hp hsite (List.all_eq_true.1 hap _ h)
  refine (firstAt_iff (fun a (e : a = Host.addrOf (c.k + 3625)) ↦ e ▸ label_noLib hp h1 h2) hb).2 ?_
  have r := @finish_run (cutHost H (c.k + 3625)) libcStack tls (c.to Q.toHostSame) s t yp p n es bl own σ tb st ob s' gs w z (hL.lone_mask hplt) hS hM (placedBut_label hp h1 h2) hks
    ⟨entry.to Q.toHostSame, he1, by
      show @ExecOnce.SegRunPre (cutHost H (c.k + 3625)) entry.K (entry.E.to Q.toHostSame) _ _ _ _ _ _ _ _ _ _ _
      rw [ExecOnce.SegRunPre.hostSame _ _ Q]; exact he2,
      he3.imp (fun h ↦ congrArg _ h) fun ⟨σ0, σ1, pn, l, m, h, e⟩ ↦ ⟨σ0, σ1, pn, l, m, by rw [ColdSetupAt.hostSame _ _ Q.toHostSame]; exact h, congrArg _ e⟩⟩
    (by rw [Merge.AtRan.hostSame _ _ Q]; exact hA) (by rw [SiteIn.hostSame _ _ Q.toHostSame]; exact hsi) hob hlk hr hm
    (by rw [AtSite.hostSame _ _ Q.toHostSame]; exact hz)
  rw [AllocAbort.hostSame _ _ Q.toHostSame, AtFinish.hostSame _ _ Q] at r
  exact r

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.finishFrame
