module

public import ProverX64V3Clmul.Execute.SegRun.Top.AtRet
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Tail
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.ToTailDef
public meta import Bridge.ProverX64V3Clmul.Code.Execute.MemoryWord
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Runtime.X64.GrowOne
public meta import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne4
public meta import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne7
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public meta import ProverX64V3Clmul.Execute.Ends.DropDef
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Merge.InDropDef

/-!
# `segments::run`'s tail (x86-64): from a failed dispatch to the epilogue with `Ok(false)`

`Fail` is the cut at 4355, where the outputs of a failed dispatch are dropped: a segment's walk did not stop where it
should, or a merge's check failed.

- `Fail.to_tail`: EBP is cleared, to the tail's cut `TailAt` (4693);
- `Fail.run`: to the epilogue (`AtRet`, 4843), where the model's end is `Ok(false)`. So `execute_once` returns `Ok(None)`
  (`ExecOnce.once_none`) and `execute_with` runs the program again without segments.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Leave
open ProverAsm.Statement (AtAllocFailure)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg SegOut Dispatch RunSegs SegsCountRows reach segmentCount execDriver segMachine)
open ProverX64V3Clmul.Hints (GPowHdr GPowAt TableMem)
open ProverX64V3Clmul.Execute.SegmentsRun (code jumpTargets)
open ProverX64V3Clmul.Execute.Ends (LSpec LeafIs meets walk_meets leaf_pc)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Execute.SegRun (slot outBytes)
open ProverX64V3Clmul.Execute.SegRun.Top.Merge
open ProverX64V3Clmul.KeccakGkr (apart_of_pairwise)
open ProverX64V3Clmul.Trace (ofNat_toNat')
section
set_option Elab.async false
sym_walk wFail := run code jumpTargets [4693] 4355 frS
end

/-- 4355's shape: EBP cleared. -/
def failSp : List LSpec := [⟨[], .at 4693, [], [(.rsp, .ptr 0 8), (.rbp, .lit 0)]⟩]

theorem fail_meets : ∃ lv, run code jumpTargets [4693] 4355 frS = some lv ∧ meets lv failSp = true :=
  ⟨_, wFail, by decide⟩

public section

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState} {tb : Option GPowHdr} {st : MachineState}

/-- A failed dispatch merges nothing. -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.Top.Failed.not_merged (h : Failed c p n yp) {w : WalkState GPow}
    (hd : Dispatch (segMachine c.plan) p (Pass.bs n c.threads) yp (some w)) : False := by
  generalize hx : (some w : Option (WalkState GPow)) = x at hd
  cases hd with
  | failed => cases hx
  | ran hr =>
    rcases h with h | ⟨s', gs, h, hm⟩
    · cases hr.det h
    · cases hr.det h
      rw [hm] at hx
      cases hx

/-- **EBP cleared**, from the outputs' drops to the tail. -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.Top.Fail.to_tail [ObPin] (hp : Placed code c.k)
    (h : Fail c s t yp p n es' bl own σ tb st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ buf, st'.data.dmem = st.data.dmem ∧ TailAt c s t yp p n es' bl own buf σ tb st') st := by
  obtain ⟨w, es'', hobj⟩ := h.objs
  have hwf := base_wf h.base 0
  refine walk_meets hp fail_meets hwf (r := 0) rfl rfl h.base.at'.1 (frEnv_match h.base.at'.2)
    fun sp hsp lf st1 his hl ↦ ?_
  obtain ⟨hM, -, hpc⟩ := hl
  simp only [failSp, List.mem_cons, List.not_mem_nil, or_false] at hsp
  subst hsp
  have hP : DropPost c yp n 4355 w (c.es0 ++ es'') bl own σ tb st :=
    ⟨h.base, h.slots, h.env, hobj, h.ownLive, h.disj, h.held⟩
  have hP1 : DropPost c yp n 4693 w (c.es0 ++ es'') bl own σ tb st1 :=
    DropPost.move hP ⟨leaf_pc his rfl hpc,
      (his.reg hM (r := .rsp) (v := .ptr 0 8) (by simp)).trans (frEnv_rsp _ _)⟩
      (hM.df.trans hP.base.df) (hM.dmem_eq_ro hwf his.2.2.1)
  obtain ⟨buf, hT⟩ := DropPost.carry hP1 h.passE.1 (segs_ne h.pass)
  refine .done _ ⟨buf, hM.dmem_eq_ro hwf his.2.2.1, hP1.base, h.pass, h.passE, hP1.slots, hT, .inl ⟨?_, h.failed, w, es'', hP1.objs⟩⟩
  rw [his.reg hM (r := .rbp) (v := .lit 0) (by simp)]
  rfl

/-- **From the outputs' drops of a failed dispatch to the epilogue** (4843), with `Ok(false)` written. -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.Top.Fail.run [ObPin] (hp : Placed code c.k) (hL : Layout c) (hpre : EntryPre c)
    (hfree : FreeSpec c.rt (c.S + WalkMem.walkFrame)) (hcpy : MemcpySpec (c.S + WalkMem.walkFrame))
    (hdrop : DropGlue.GPow.GPowDropSpecH c.rt (c.S + WalkMem.walkFrame)) (hdc : DispatchCounts c)
    (hk : ObPin.links) (h : Fail c s t yp p n es' bl own σ tb st) : Eventually (step1 Host.exe) (AtRet c) st := by
  have hT0 : 0 < c.threads := by
    obtain ⟨_, _, hS, -⟩ := h.site
    obtain ⟨_, _, -, -, -, -, h1⟩ := hS.ready.1.1
    exact h1
  have hP := h.site.poolAt h.base.sofar hT0 (h.links hk)
  refine (h.to_tail hp).bind fun _ ⟨_, hd, hT⟩ ↦ (tail_run hp hL hpre hfree hcpy hdrop hdc hT).mono fun _ h2 ↦ ?_
  rcases h2 with ⟨_, hd2, _⟩ | ⟨_, _, _, _, hR, hP2⟩
  · exact (h.failed.not_merged hd2).elim
  · exact ⟨_, _, _, _, hR, hP2 (hd ▸ hP)⟩

end

#guard_axioms Fail.run

end ProverX64V3Clmul.Execute.SegRun.Top.Leave
