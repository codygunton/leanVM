module

public import ProverX64V3Clmul.Execute.ExecOnce.StopFrom
public import ProverX64V3Clmul.Execute.ExecOnce.PublicationNested
public import ProverX64V3Clmul.Execute.ExecOnce.CallPublication
import ProverAsm.Contract.Prove.RunLibs
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverX64V3Clmul.Runtime.AllocAbort
import ProverAsm.Heavy

/-!
# P.08 in the nested form, by plain steps of the machine and with its real stops (x86-64)

- `callees_plain`: the contracts of `execute_with`, `memcpy` and `layout_of` that the publication uses, by plain steps, from the placed code and the library's contracts. A stop of `execute_with` is a `ColdStop`, one of `layout_of` a failed allocation;
- **`publication_plain`**: `publication_nested` with these. No step relation, no stop and no callee is a parameter, and nothing new is asked of the library.

**Weaker than `P08ExecutionPublication`**: 23, 69, 118 and 112 come in this order, but are not said to be first arrivals; the page count (`PagesOf`); the premises on the entry (`AtProve`, `ExecLoaded`); `DfKept` (in `ProveLibrary`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Shim
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Model.End (HeapBlock)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Contract.Layout (LayoutOfFragErr proveLayoutOfLoc)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Wave0 (Completed publishedRun PublishedWords LayoutWords BuildWords)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Contract.Prove.PlacedCode (runCode)
open ProverAsm.Contract.Bus.Callees (layoutOfLabel)

public section

variable [H : Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : Input} {tb : BitVec 64} {off Sw S Sc kp ke : Nat} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}

/-- **The callees' contracts by plain steps**, with their real stops. -/
theorem callees_plain {Block : Type}
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code, and the linked file.
    (hl : ListPlaced) (hm : MorePlaced) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The call of `cpu::prove`, and the program's serial run.
    {Hm : DataMem → BitVec 64 → Prop} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off Hm x σ program bl m) (hap : ProgramApart bl m)
    (hld : ExecLoaded (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m tb off) {y : WalkState GPow} {es : List Emit} (hcomp : Completed x program y es) :
    LegCallees (step1 Host.exe) (fun _ ↦ step1 Host.exe) Block (ColdStop b.rt) (fun _ ↦ AllocAbort) ke b x tb off Hm σ program m y es := by
  obtain ⟨m1, hser⟩ := hcomp.serial
  have b1 := B.build
  have b2 := B.once
  have b3 := B.layout
  have hS : execStack b = b.S - 3968 := rfl
  have K := runCode hl hm hke
  have D := LayoutCall.of_run K (LayoutLib.of_contracts B.contracts.1 (Nat.le_add_right _ 176)) E (S := execStack b) (by omega) (by omega) (by omega) (by omega)
  have hown : ∀ d r, CallOrStop AllocAbort (Kraken.label! layoutOfLabel) (LayoutEntry b.rt (execStack b) ke d r) (LayoutBack b.rt (execStack b) d r) := fun _ r m hm ↦ (layoutOf_placed_alloc D) r _ _ _ m hm.1
  obtain ⟨c1, c2, c3⟩ := execCode_of_listPlaced hl
  obtain ⟨⟨_, hpl⟩, ⟨_, hps⟩, ⟨_, hkm⟩, hvar, hget⟩ := execFns_of_listPlaced hl hm
  have hlib := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S - 1024 by omega)
  have hs1 := publish_start A.pre A.shared hap hρ L.path
  obtain ⟨_, hkx⟩ := K.executeWith
  refine ⟨fun C hC ↦ ?_, hlib.1, hown⟩
  intro σ' H' program' bl' m' hm'
  have h := executor_any (Block := Block) hf hkx hpl hps hkm hvar hget c1 c2 c3 hs1 hld A.made hv B.contracts B.df hge h1 h2 h3 (show S + segRunFrame + frameSize + 672 ≤ b.S - 1024 by omega)
    ⟨m', Kraken.label! ProverAsm.Contract.Prove.executeWithLabel⟩ (fun _ ↦ SetupsEnd.wide (s0 := ⟨m', Kraken.label! ProverAsm.Contract.Prove.executeWithLabel⟩)) hser hC σ' H' program' bl' m' hm'
  exact Eventually.monoR (eventually_tied h) fun _ ↦ Or.imp_right fun h ↦ h.elim (fun h ↦ .inl h.1) fun h ↦ .inr h.setupStop

/-- **P.08's three stretches, nested, by plain steps, with their words**, for the serial run `y`, `es` that is given. The ends before 23 are `ColdStop`, those after 69 `AtStop`, as in the text. -/
theorem publication_plain
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code, and the linked file.
    (hl : ListPlaced) (hm : MorePlaced) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The call of `cpu::prove`, and the program's serial run.
    {Hm : DataMem → BitVec 64 → Prop} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off Hm x σ program bl m) (hap : ProgramApart bl m)
    (hld : ExecLoaded (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m tb off) {y : WalkState GPow} {es : List Emit} (hcomp : Completed x program y es) :
    Eventually (step1 Host.exe) (fun out ↦ ColdStop b.rt out ∨ ∃ P ebl kbl, PagesOf (publishedRun program y es) P ∧ PublishedWords kp b.rt σ x bl m (withPages (publishedRun program y es) P) ⟨y.2.2.toList⟩ ebl kbl out ∧
        ((publishedRun program y es).unconstrainedReads = [] → Eventually (step1 Host.exe) (fun layout ↦ ∃ σL,
          LayoutWords ke (execStack b) b.rt σ x program m (withPages (publishedRun program y es) P) ⟨y.2.2.toList⟩ ebl kbl σL layout ∧
          Eventually (step1 Host.exe) (fun next ↦ BuildWords ke (execStack b) b.rt σ tb off x program bl m (withPages (publishedRun program y es) P) ⟨y.2.2.toList⟩ ebl kbl σL layout next ∨
            (next.pc = Host.addrOf (ke + 112) ∧ LayoutOfFragErr b.rt (execStack b + 8) σL proveLayoutOfLoc layout.data next.data) ∨ AtStop next) layout) out))
      ⟨m, Kraken.label! cpuProveLabel⟩ := by
  have hrate : (reg m .r9).toNat = x.rho := A.pre.2.2.2.2.2.2.2.2.2.1
  have K : LegStepsBy (step1 Host.exe) (fun _ ↦ step1 Host.exe) kp ke m (step1 Host.exe) (step1 Host.exe) (fun _ ↦ step1 Host.exe) (ColdStop b.rt) fun _ ↦ AllocAbort :=
    legSteps_of hkp hke (hrate ▸ hρ) (fun _ _ h ↦ h.2) (fun _ _ h ↦ h.2) (fun _ _ h ↦ h.2) (fun _ _ ↦ id) (fun _ _ ↦ id) fun _ _ ↦ id
  have h := publication_nested hke hkp L (Nat.le_trans (by omega) B.build) hv hρ A hap hcomp (callees_plain (Block := Unit) hf hl hm hke L E B hge h1 h2 h3 hv hρ A hap hld hcomp) K
  refine Eventually.monoR h fun _ ↦ Or.imp_right fun ⟨P, ebl, kbl, hP, w, h⟩ ↦ ⟨P, ebl, kbl, hP, w, fun hu ↦ ?_⟩
  exact Eventually.monoR (h hu) fun _ ⟨σL, w, h⟩ ↦ ⟨σL, w, Eventually.monoR h fun _ ↦ Or.imp_right (·.imp_right fun h ↦ atStop_of_atAllocFailure h.1)⟩

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.callees_plain
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.publication_plain
