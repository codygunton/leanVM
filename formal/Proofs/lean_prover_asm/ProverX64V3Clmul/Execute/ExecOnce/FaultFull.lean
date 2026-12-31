module

public import ProverX64V3Clmul.Execute.ExecOnce.FaultIn
public import ProverX64V3Clmul.Execute.SegRun.Top.PassesFull
import ProverX64V3Clmul.Execute.ExecOnce.OnceClosed
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.ClaimNarrow
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.JoinStopLeast
import ProverX64V3Clmul.Execute.SegRun.Top.RunLanesNarrow
import ProverX64V3Clmul.Execute.WalkMem.LanesSpec
import ProverX64V3Clmul.Execute.WalkMem.HolesOfLib
import ProverX64V3Clmul.Execute.SegRun.Top.Merge.MergePlaced
import ProverAsm.Heavy

/-!
# `cpu::prove`'s calls of `execute_once` on an input that fails, with all passes and the states in them (x86-64)

**`faultCalls_full`**: `faultCalls_in` on the way `SegWayFullIn`, for some path or for each trace. The stops are those of `WayStopOf .alloc`: a failed allocation, or an end of a setup in the given sets. The narrow contracts of the callees give this: `walkMem_placed_few` for the walks, also for one that fails; `claimRuns_narrow` for the claims (`eventsFit`); `BareMerge` for the merge. That the names are
short is no premise: the kit of the call has it (`FewKit`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Model.End (HeapBlock EntryTypes fieldOf)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (WalkState ExecError planNew)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Statement (faultStatus)
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverX64V3Clmul.DispKit (namedLeg Runs CanIn ChainKind SetupsFrom SetupStopOf)
open ProverX64V3Clmul.Execute.SegRun.Top (HeadsFullOf SegWayFullIn SegWayFullIn.bind segRun_full_lanes_if_in walkRoom_start)
open ProverAsm.Model.Segments (eventsFit)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (allocAbort_ok)
open ProverX64V3Clmul.Execute.WalkMem (fixedKit rowsHeld WalkMemPre)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Shim (cpuProveLabel)
open ProverX64V3Clmul.Shim.ExecuteWith (OnceLeft)
open scoped List

open ProverAsm.Contract.Layout (TablesBuilt)
open ProverX64V3Clmul.Execute.WalkMem (LanesOnErr)

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {tb : BitVec 64} {off Sw S Sc k ks ke : Nat} {Block : Type} {Et Ep : MachineState → Prop}

/-- **From `cpu::prove`'s call at `m0`, all calls of `execute_once` for a run whose walk fails with `e`**, for some path or for each trace (`μ`), with all passes of `segments::run` and the states in them (`HeadsFullOf`). `TOPOLOGY` is set at `cpu::prove`'s return with the fault, and for `tp = false` nothing is asked of it at the entry. A stop says nothing of `TOPOLOGY`. -/
theorem faultCalls_full [ProverAsm.Model.End.Repr.CallShape] {tp : Bool} {μ : ChainKind}
    {km kp kw : Nat} {program : ProverAsm.Model.Shim.Program} {e : ExecError} {m1 : ProverAsm.Model.Execute.Mem GPow} {bl0 : List HeapBlock} {σ0 : RtState} {m0 : MachineData}
    {Hm : DataMem → BitVec 64 → Prop} {C : List MachineState} {a0 : MachineState}
    -- The chain's first state, in a run from the call `b` of Prove; the stops are those of the runs from `b`.
    (hr0 : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ a0)
    -- The placed code.
    (hcp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (hcw : Placed ProverX64V3Clmul.Execute.ExecuteExecuteWith.code kw)
    (hpl : Placed ExecuteExecuteOnce.code k) (hkm : Placed ExecuteMemMem.code km) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke) (c1 : OnceCode) (c2 : SegRun.Top.SegRunPlaced) (c3 : ExtraPlaced)
    -- The state at `cpu::prove`'s call, and the run.
    (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off Hm x σ0 program bl0 m0) (hs : PublishStart b.rt tb off b.S x program bl0 x.rho σ0 (Hm m0.dmem) m0)
    (hl : ExecLoaded (fun p ↦ callMine b.S m0 p ∨ HeldMem σ0 (Hm m0.dmem) p) σ0 m0 tb off) (hb : TablesBuilt m0.dmem) (hv : ProverAsm.Statement.ValidInput x) (hf : FaultRun x program m1 e)
    -- The library and the stacks.
    (hRC : RuntimeContracts b.rt b.rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf b.rt b.rt.budget tb off) (henv : EnvLookupSite (b.rt.withBudget b.rt.budget) (S + segRunFrame) off)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (h4 : S + segRunFrame + frameSize + 672 ≤ b.S - 1024) (h5 : b.S - 1024 + 1024 ≤ b.S)
    -- The setups' ends, as far as this run can call them; `SetupsEnd.wide` is the case of the trusted contracts. For `tp = true`, `TOPOLOGY` is set at `cpu::prove`'s call, and `Et` can be empty.
    (hN : SetupsFrom tp m0.dmem Et Ep b.rt tb off) (hT : tp = true → TopologySet m0.dmem)
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : eventsFit x.adv = true) :
    CanIn μ a0 C ⟨m0, Kraken.label! cpuProveLabel⟩ (fun L ↦ FaultCallsIn (fun End L c D ↦ HeadsFullOf namedLeg (WayStopOf .alloc Et Ep b tb off) off (End L) L c D) (WayStopOf .alloc Et Ep b tb off) (FaultAt23 Block kp (publishVocab tb off σ0 m0 m0.dmem).topoed b.rt b.S σ0 (Hm m0.dmem) x program e m0) Block b tb off S k ks ke Hm x program e bl0 σ0 m0 L
      (C ++ [⟨m0, Kraken.label! cpuProveLabel⟩])) := by
  have hR := hRC.withBudget
  have hal' : (addrOf ".LCPI195_0").toNat % 32 = 0 := hl.align (by decide +kernel)
  have e1 : WalkMem.walkFrame = 2688 := rfl
  have e2 : SegRun.workerFrame = 2096 := rfl
  have e3 : drainFrame = 128 := rfl
  let G (st : MachineState) : Prop := WayStopOf .alloc Et Ep b tb off st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st
  have hab : ∀ st, AllocAbort st → G st := fun _ h ↦ .inl (.inl h)
  have hset : SetupsFrom tp m0.dmem G G (b.rt.withBudget b.rt.budget) tb off := hN.tied (s0 := ⟨b.m0, Host.addrOf b.k⟩) (G := WayStopOf .alloc Et Ep b tb off) fun _ _ h ↦ .inr h
  refine faultCalls_in (hr0 := hr0) (Way := SegWayFullIn μ a0 G (WayStopOf .alloc Et Ep b tb off) off) (fun h ↦ SegWayFullIn.bind h) (fun h End C hend ↦ h End C hend) hcp hcw hpl hkm hks hke c1 c2 c3 A hs hl hb hv hf
    hRC hdk henv h1 h2 h3 h4 h5 hN hT fun e a1 a2 a3 a4 L F hE hT' hk hpu ⟨f1, f2, f3⟩ ↦
      segRun_full_lanes_if_in (N := False) (Stop := G) (fun _ h hr ↦ h.resolve_right fun hn ↦ hn (hr0.trans hr)) allocAbort_ok (fun c k0 k1 k2 k3 F' ↦ ?_) hab (by rw [a2, a4]; exact fun hu ↦ hset.pool (hpu hu)) L F (fun c k0 k1 k2 ↦ ?_) (a1 ▸ hks)
        (by rw [a2, a4]; exact hR.1) (show b.rt.budget ≤ e.S by rw [a3]; omega) hE hT' hk
  · -- the stops of a call that goes on
    have hkit : SegRun.Top.FewKit c.K := k1 ▸ f1
    obtain ⟨_, hcl⟩ := F'.closure
    have r1 := F'.claimRoom
    have r2 := F'.room
    have hlib : LibSpecs c.rt c.rt.budget := by rw [k0, a2]; exact .of_contracts hR
    have hb : SegRun.Top.Merge.BareMerge c := ⟨WalkMem.BareKit.short hkit.1, WalkMem.memConflictBareHole_of_lib c2.merge.mem hlib (by omega), WalkMem.memSpreadBareHole_of_lib c2.merge.mem hlib (by omega)⟩
    exact ⟨SegRun.Top.Prep.claimRuns_narrow hcl F'.code F'.claimRoom F'.table (WalkMem.BareKit.short hkit.1) hkit.2 (k2.trans f2 ▸ walkRoom_start hv A.made hfit), hab _, fun _ h ↦ hab _ (h.abort And.right), fun h ↦ hab _ (h.abort fun h ↦ h.2 hb)⟩
  · -- `walk::<Mem>` with the steps' `Vec`, and with no overflow, as the kit's names are short
    have few : WalkMem.WalkMemSpecLanesIf (¬ SegWalk.NoLong c.K.reads) c.K c.rt c.S := by
      rw [k0, a2, k1, a3]
      exact WalkMem.walkMem_placed_few (fns := WalkMem.walkMemCode.map fun b ↦ ("", b)) hR hal' (by
        rw [List.map_map]
        exact fun b hb ↦ List.mem_map.2 ⟨b, hb, rfl⟩) (fun f hf ↦ by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hf
        exact c2.walk b hb) (by omega)
    have hn : SegWalk.NoLong c.K.reads := (k2 ▸ f1 : SegRun.Top.FewKit c.K).2
    exact fun σ plan prog x es stop bl tb hin m hm ↦ (few σ plan prog x es stop bl tb hin m hm).mono fun _ h ↦ h.imp_right (·.imp fun h ↦ ⟨h.1, h.2 hn⟩)

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.faultCalls_full
