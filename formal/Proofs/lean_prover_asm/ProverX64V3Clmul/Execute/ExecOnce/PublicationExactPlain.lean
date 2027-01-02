module

public import ProverX64V3Clmul.Execute.ExecOnce.StopFrom
public import ProverX64V3Clmul.Execute.ExecOnce.PublicationNested
public import ProverX64V3Clmul.Execute.ExecOnce.PublicationPlain
public import ProverX64V3Clmul.Execute.ExecOnce.ProgramPages
import ProverAsm.Contract.Prove.RunLibs
import ProverAsm.Contract.Prove.RunCode
import ProverAsm.Contract.Prove.PublishCaller
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverX64V3Clmul.Execute.ExecOnce.EnvLookupOf
import ProverX64V3Clmul.Runtime.AllocAbort
import ProverX64V3Clmul.Shim.ExecuteWith
import ProverAsm.Heavy

/-!
# The conclusion of P.08 by plain steps, with the serial run's page count, for a program that meets a condition (x86-64)

**This does not prove `P08ExecutionPublication`.** The frozen text is for each program that halts, and it has no condition on the pages. Here `GrowsAfterMarks` is a premise: the serial run covers a cell after each state at a marked `pc`.

**`publication_exact_plain`**: from the call of `cpu::prove` to 23, 69 and 118 on states, nested, with the text's words for the published run itself. No premise here is a new clause on the library.

**What the text has and this has not:** that 23, 69, 118 and 112 are the first arrivals at their exits, and that no stop entry was passed on the way. They come in this order.

The exact count is `run_pages_exact` (`SegSerial.lean`), taken through `execute_once` by `once_fits_pages`; no walk is made again.

**More premises than the text**: `GrowsAfterMarks`; `eventsFit`; `LibDf` (in `ProveLibraryDf`); `DBG_PROF` not set; the linked file; the state at the prover's own call (`AtProve`, `ExecLoaded`) in the place of `PublicationEntry`. The stack of `layout_of` is `execStack b`, with its contract proved.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Shim
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Model.End (HeapBlock EntryTypes)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Segments (GrowsAfterMarks run0)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Contract.Layout (LayoutOfFragErr proveLayoutOfLoc)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Wave0 (Completed publishedRun PublishedWords LayoutWords BuildWords)

public section

section
variable {x : Input} {tb : BitVec 64} {off Sw S Sc : Nat} {Block : Type} {Et Ep : MachineState → Prop}

/-- **`executor_any` for the page counts `N`** that hold of each run of `execute_once` on the input (`hpg`). -/
theorem executor_any_pages [H : Host] {N : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block) → Nat → Prop} {rt : Runtime} {S0 T ko kx kg kh : Nat} {program : ProverAsm.Model.Shim.Program} {y : WalkState GPow} {es : List Emit} (hpg : EachPages N x program y es) (hf : ProverAsm.Model.Segments.eventsFit x.adv = true) (hkx : Placed ProverX64V3Clmul.Execute.ExecuteExecuteWith.code kx) (hpl : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code ko)
    (hps : Placed SegmentsRun.code kg) (hkm : Placed ExecuteMemMem.code kh) (hvar : ∃ k, Placed ProverX64V3Clmul.Runtime.EnvVarInner.code k) (hget : ∃ k, Placed ProverX64V3Clmul.Runtime.Getenv0.code k) (c1 : OnceCode) (c2 : ProverX64V3Clmul.Execute.SegRun.Top.SegRunPlaced) (c3 : ExtraPlaced)
    {σ : RtState} {H0 : BitVec 64 → Prop} {bl : List HeapBlock} {m : MachineData} (hs1 : PublishStart rt tb off S0 x program bl x.rho σ H0 m) (hld : ExecLoaded (fun q ↦ callMine S0 m q ∨ HeldMem σ H0 q) σ m tb off)
    (hst : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hRC : RuntimeContracts rt rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt rt.budget tb off) (hge : GetenvDbgProfSpec rt rt.budget)
    (h1 : rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame) (h4 : S + segRunFrame + frameSize + 672 ≤ T)
    (s0 : MachineState) (hN : PoolUninit m.dmem → SetupsEnd Et Ep rt tb off) {m1 : ProverAsm.Model.Execute.Mem GPow} (hser : SerialRun x program m1 y es)
    {C : Callees (EntryTypes RunTrace Block)} (hC : ∀ p, OnceRuns C (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) x p) :
    ExecuteWithShared (fun st ↦ (AllocAbort st ∨ SetupStopOf Et Ep rt tb off s0 st) ∨ ¬ Runs Host.exe s0 st) (publishVocab tb off σ m m.dmem) (shimRepr.only (· = program)) C (pagedReprOf Block N) rt T x (fun q ↦ callMine S0 m q ∨ HeldMem σ H0 q) σ m :=
  ProverX64V3Clmul.Shim.ExecuteWith.execute_with_spec hkx hC (fun σ' H' program' bl' seg m' hm' ↦ once_fits_pages (Block := Block) (N := N) (Et := Et) (Ep := Ep) hpl hps hkm c1 c2 c3 hs1 hld hst hv hser hpg hf hRC hdk
    (envLookup_once hvar hget hge hs1 hRC h1 h3) h1 h2 h3 s0 hN σ' H' program' bl' seg m' hm') h4

end

variable [H : Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : Input} {tb : BitVec 64} {off Sw S Sc kp ke : Nat} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}

/-- **The same words by plain steps of the machine, with no new clause on the library**, for a program and an input that meet `hg`. What is lost: that 23, 69, 118 and 112 are the first arrivals, and that no stop entry was passed.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). -/
theorem publication_exact_plain
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code, and the linked file.
    (hl : ListPlaced) (hm : MorePlaced) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The call of `cpu::prove`, and the program's serial run.
    {Hm : DataMem → BitVec 64 → Prop} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} (_hrule : CallRule m) (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off Hm x σ program bl m) (hap : ProgramApart bl m)
    (hld : ExecLoaded (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m tb off) {y : WalkState GPow} {es : List Emit} (hcomp : Completed x program y es)
    -- **The condition on the program and the input**: the serial run covers a cell after each state at a marked `pc`.
    (hg : ∀ {m1 : ProverAsm.Model.Execute.Mem GPow}, SerialRun x program m1 y es → GrowsAfterMarks (onePlan program) (m1, run0 (onePlan program), #[]) y) :
    Eventually (step1 Host.exe) (fun out ↦ ColdStop out ∨ ∃ ebl kbl, PublishedWords kp b.rt σ x bl m (publishedRun program y es) ⟨y.2.2.toList⟩ ebl kbl out ∧
        ((publishedRun program y es).unconstrainedReads = [] → Eventually (step1 Host.exe) (fun layout ↦ ∃ σL,
          LayoutWords ke (execStack b) b.rt σ x program m (publishedRun program y es) ⟨y.2.2.toList⟩ ebl kbl σL layout ∧
          Eventually (step1 Host.exe) (fun next ↦ BuildWords ke (execStack b) b.rt σ tb off x program bl m (publishedRun program y es) ⟨y.2.2.toList⟩ ebl kbl σL layout next ∨
            (next.pc = Host.addrOf (ke + 112) ∧ LayoutOfFragErr b.rt (execStack b + 8) σL proveLayoutOfLoc layout.data next.data) ∨ AtStop next) layout) out))
      ⟨m, Kraken.label! cpuProveLabel⟩ := by
  obtain ⟨_, hser⟩ := hcomp.serial
  have b1 := B.build
  have b2 := B.once
  have hrate : (reg m .r9).toNat = x.rho := A.pre.2.2.2.2.2.2.2.2.2.1
  have K : LegStepsBy (step1 Host.exe) (fun _ ↦ step1 Host.exe) kp ke m (step1 Host.exe) (step1 Host.exe) (fun _ ↦ step1 Host.exe) ColdStop fun _ ↦ AllocAbort :=
    legSteps_of hkp hke (hrate ▸ hρ) (fun _ _ h _ ↦ h.2) (fun _ _ h _ ↦ h.2) (fun _ _ h _ ↦ h.2) (fun _ _ ↦ id) (fun _ _ ↦ id) fun _ _ ↦ id
  have hc := callees_plain (Block := Unit) hf hl hm hke L E B hge h1 h2 h3 hv hρ A hap hld hcomp
  obtain ⟨c1, c2, c3⟩ := execCode_of_listPlaced hl
  obtain ⟨⟨_, hpl⟩, ⟨_, hps⟩, ⟨_, hkm⟩, hvar, hget⟩ := execFns_of_listPlaced hl hm
  obtain ⟨_, hkx⟩ := (runCode hl hm hke).executeWith
  have h := nested_pages (N := PagesExact) (fun h ↦ Nat.le_of_eq (Eq.symm h)) hke hkp L (Nat.le_trans (by omega) B.build) hv hρ A hap hcomp (fun C hC σ' H' program' bl' m' hm' ↦ ?_) hc.copy hc.layout K
  · refine Eventually.monoR h fun _ ↦ Or.imp_right fun ⟨P, ebl, kbl, hP, w, h⟩ ↦ ?_
    obtain rfl : P = (publishedRun program y es).mem.pages := hP
    exact ⟨ebl, kbl, w, fun hu ↦ Eventually.monoR (h hu) fun _ ⟨σL, w, h⟩ ↦ ⟨σL, w, Eventually.monoR h fun _ ↦ Or.imp_right (·.imp_right fun h ↦ atStop_of_atAllocFailure h.1)⟩⟩
  · have h := executor_any_pages (Block := Unit) (pagesExact_each hv A.made hser (hg hser)) hf hkx hpl hps hkm hvar hget c1 c2 c3 (publish_start A.pre A.shared hap hρ L.path) hld A.made hv B.contracts B.df hge h1 h2 h3
      (show S + segRunFrame + frameSize + 672 ≤ b.S - 1024 by omega) ⟨m', Kraken.label! ProverAsm.Contract.Prove.executeWithLabel⟩ (fun _ ↦ (ProverX64V3Clmul.DispKit.SetupsEnd.wide (s0 := ⟨m', Kraken.label! ProverAsm.Contract.Prove.executeWithLabel⟩))) hser hC σ' H' program' bl' m' hm'
    exact Eventually.monoR (eventually_tied h) fun _ ↦ Or.imp_right fun h ↦ h.elim (fun h ↦ .inl h.1) fun h ↦ .inr h.setupStop

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.executor_any_pages
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.publication_exact_plain
