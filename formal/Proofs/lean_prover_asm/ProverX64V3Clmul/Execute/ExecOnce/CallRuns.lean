module

public import ProverX64V3Clmul.Execute.ExecOnce.RunIn
public import ProverX64V3Clmul.Execute.ExecOnce.FaultFull
public import ProverX64V3Clmul.Runtime.OwnEnd
public import ProverX64V3Clmul.Runtime.ChainEnd
import ProverX64V3Clmul.Execute.ExecOnce.EnvLookupOf
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverAsm.Contract.Prove.RunLibs
import ProverAsm.Heavy

/-!
# The executor in one given execution, from its call of `cpu::prove` (x86-64)

`r` is one execution, and `c` its place at `cpu::prove`'s entry. The state at the call is a premise (`AtProve`); no caller is shown to meet it. **`CallRuns`**: the executor's states in `r` from `c` on, in their order, all of this one call of `cpu::prove`:

- for a program whose serial run halts: `RunCallsIn`, up to directive 23 of `cpu::prove`, where the run is published (`MidOf`). This is a run that comes to the build's start, to the error of a stack that is too large (18), or to that of an unwritten
  read (17);
- for a program whose run fails in the interpreter: `FaultCallsIn`, up to 23 with the error (`FaultAt23`).

So the executor's last return comes before 23. **The end of the chain** is one of two (`ChainEnd`): the whole chain, with no listed stop in `r` up to its end; or the first listed stop, before which no whole chain ended. So a stop that comes after 23 does not take the place of an
executor's state. The listed stops are the same in both parts: a failed allocation, or an end inside a setup of `TOPOLOGY` (`Et`; `Ef` for a run that fails) or `POOL` (`Ep`). A capacity overflow outside the setups is not one of them. **`call_runs`** gives both parts from the state at the call.

**The program is the C entry's** (`shimShape`): nothing is said here of one with function ranges and source lines.

**Not said**: a run whose main frame alone is too large fails before any call of `segments::run`, and has no part here; that this 23 and the place of `RunAt23` are one place.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Model.End (HeapBlock)
open ProverAsm.Model.Execute (WalkState ExecError)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Trace (Emit)
open ProverX64V3Clmul.DispKit (namedLeg firstLeg CanIn EachTrace ChainEnd chain_end met_le Met OrOff Runs SetupStopOf SetupsFrom Trace states)
open ProverX64V3Clmul.Execute.SegRun.Top (HeadsFullOf)
open ProverX64V3Clmul.Shim (cpuProveLabel)
open scoped List

@[expose] public section

/-- **The executor's states in the execution `r` from its place `c`, `cpu::prove`'s entry with the state `m`**, on `program` in the blocks `bl` with the runtime at `σ` and the shared memory `H0`. `kp`, `k`, `ks`, `ke`: the places of
`cpu::prove`, `execute_once`, `segments::run` and `walk::<Mem>`. The serial run of the program decides which of the two parts speaks. `tpr`: with `true`, the end of the whole chain also says that `TOPOLOGY` is set at
`cpu::prove`'s return; with `false`, "no whole chain" says more. -/
structure CallRuns [ProverAsm.Model.End.Repr.CallShape] [Host] (r : Nat → MachineState) (Block : Type) (Et Ef Ep : MachineState → Prop) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off S kp k ks ke : Nat) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input)
    (σ : RtState) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m : MachineData) (c : Nat) : Prop where
  /-- The run halts, with or without an unwritten read. -/
  halts : ∀ {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit}, SerialRun x program m1 y es → ∀ tpr : Bool,
    ChainEnd (fun i ↦ r (c + i)) (WayStopOf .alloc Et Ep b tb off) (fun L ↦ RunCallsIn namedLeg (fun _ ↦ False) (MidOfAt tpr PagesOf kp b.rt tb off b.S (b.S - 1024) b.σ₀ σ b.m0 m (Hm m.dmem) x program bl x.rho (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩) Block b tb off S k ks ke (Hm m.dmem) x program y es bl σ m L [⟨m, Kraken.label! cpuProveLabel⟩])
      (fun L ↦ RunCallsIn firstLeg (WayStopOf .alloc Et Ep b tb off) (MidOfAt tpr PagesOf kp b.rt tb off b.S (b.S - 1024) b.σ₀ σ b.m0 m (Hm m.dmem) x program bl x.rho (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩) Block b tb off S k ks ke (Hm m.dmem) x program y es bl σ m L [⟨m, Kraken.label! cpuProveLabel⟩])
  /-- The run fails in the interpreter. -/
  fails : ∀ {m1 : ProverAsm.Model.Execute.Mem GPow} {e : ExecError}, FaultRun x program m1 e → ∀ tpr : Bool,
    ChainEnd (fun i ↦ r (c + i)) (WayStopOf .alloc Ef Ep b tb off) (fun L ↦ FaultCallsIn (fun End L c D ↦ HeadsFullOf namedLeg (fun _ ↦ False) off (End L) L c D) (fun _ ↦ False) (FaultAt23 Block kp ((publishVocab tb off σ m m.dmem).topoIf tpr) b.rt b.S σ (Hm m.dmem) x program e m) Block b tb off S k ks ke Hm x program e bl σ m L [⟨m, Kraken.label! cpuProveLabel⟩])
      (fun L ↦ FaultCallsIn (fun End L c D ↦ HeadsFullOf namedLeg (WayStopOf .alloc Ef Ep b tb off) off (End L) L c D) (WayStopOf .alloc Ef Ep b tb off) (FaultAt23 Block kp ((publishVocab tb off σ m m.dmem).topoIf tpr) b.rt b.S σ (Hm m.dmem) x program e m) Block b tb off S k ks ke Hm x program e bl σ m L [⟨m, Kraken.label! cpuProveLabel⟩])

end

public section

variable [Host] {r : Nat → MachineState} {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {tb : BitVec 64} {off Sw S Sc cd kp k ks ke c : Nat} {Block : Type} {Et Ef Ep : MachineState → Prop} {Hm : DataMem → BitVec 64 → Prop}
  {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}

/-- **The end of a setup, at a state of the execution**, is one of the given ends. -/
theorem setupStop_on_run {q : MachineState} (hq : ∃ i, r i = q) (h : SetupStopOf (OrOff Et r) (OrOff Ep r) b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ q) : SetupStopOf Et Ep b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ q := by
  obtain ⟨i, rfl⟩ := hq
  exact h.imp (fun ⟨S, h1, h2, σ, h⟩ ↦ ⟨S, h1, h2, σ, h.1.on, h.2⟩) fun ⟨S, h1, h2, σ, T, h⟩ ↦ ⟨S, h1, h2, σ, T, h.1.on, h.2⟩

/-- **The executor in one given execution from its call of `cpu::prove`**, for a valid input. `A`: the state at the call. -/
theorem call_runs [ProverAsm.Model.End.Repr.CallShape] {tp : Bool} (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The ends of the two setups on `r`, as far as this run can call them, for a run that halts and for one that fails. For `tp = true`, `TOPOLOGY` is set at the call.
    (hN : SetupsFrom tp m.dmem (OrOff Et r) (OrOff Ep r) b.rt tb off) (hNf : SetupsFrom tp m.dmem (OrOff Ef r) (OrOff Ep r) b.rt tb off) (hT : tp = true → TopologySet m.dmem)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd) (hcp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- `r` is one execution, with the call at the place `c`, on the way from the entry `b`; and the state at the call.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (hc : r c = ⟨m, Kraken.label! cpuProveLabel⟩) (hr0 : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ (r c))
    (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off Hm x σ program bl m) (hs : PublishStart b.rt tb off b.S x program bl x.rho σ (Hm m.dmem) m)
    (hld : ExecLoaded (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m tb off) (hb : TablesBuilt m.dmem) (hv : ProverAsm.Statement.ValidInput x) :
    CallRuns r Block Et Ef Ep b tb off S kp k ks ke Hm x σ program bl m c := by
  have K := runCode hl hm hcd
  obtain ⟨_, hcw⟩ := K.executeWith
  obtain ⟨c1, c2, c3⟩ := execCode_of_listPlaced hl
  obtain ⟨-, -, ⟨_, hkm⟩, hvar, hget⟩ := execFns_of_listPlaced hl hm
  have b1 := B.build
  have b2 := B.once
  have on : ∀ {L : List MachineState}, (∀ q ∈ L, ∃ i, r (c + i) = q) → ∀ q ∈ L, ∃ i, r i = q := fun h q hq ↦ let ⟨i, h⟩ := h q hq; ⟨c + i, h⟩
  refine ⟨fun {_ y es} hser tpr ↦ ?_, fun {_ e} hf tpr ↦ ?_⟩
  · have h : CanIn .each (r c) [] ⟨m, Kraken.label! cpuProveLabel⟩ _ := runCalls_in (Block := Block) (μ := .each) (md := .alloc) (C := []) hr0 hfit hN hT hl hm hcd hcp hpl hks hke B hge h1 h2 h3 A hs hld hb hv hser
    rw [← hc] at h
    obtain ⟨n, h⟩ := h.each.met_from hr rfl ((hr.base c).trans hbase)
    have h1 := met_le (P' := fun L ↦ RunCallsIn namedLeg (WayStopOf .alloc Et Ep b tb off) (MidOfAt tpr PagesOf kp b.rt tb off b.S (b.S - 1024) b.σ₀ σ b.m0 m (Hm m.dmem) x program bl x.rho (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩) Block b tb off S k ks ke (Hm m.dmem) x program y es bl σ m L [⟨m, Kraken.label! cpuProveLabel⟩]) h fun L hL h ↦ by
      rw [List.nil_append, hc] at h
      exact (h.stops fun q hq ↦ .imp_right (setupStop_on_run (on (fun q hq ↦ (hL q hq).imp fun _ h ↦ h.2) q hq))).ends fun _ h ↦ h.le tpr
    exact (chain_end ⟨n, h1⟩ fun L hL h ↦ h.stops hL).mono fun _ h ↦ h.first
  · have h : CanIn .each (r c) [] ⟨m, Kraken.label! cpuProveLabel⟩ _ := faultCalls_full (Block := Block) (μ := .each) (C := []) hr0 hcp hcw hpl hkm hks hke c1 c2 c3 A hs hld hb hv hf B.contracts B.df
      (envLookup_once hvar hget hge hs B.contracts h1 h3) h1 h2 h3 (by omega) (by omega) hNf hT hfit
    rw [← hc] at h
    obtain ⟨n, h⟩ := h.each.met_from hr rfl ((hr.base c).trans hbase)
    have h1 := met_le (P' := fun L ↦ FaultCallsIn (fun End L c D ↦ HeadsFullOf namedLeg (WayStopOf .alloc Ef Ep b tb off) off (End L) L c D) (WayStopOf .alloc Ef Ep b tb off) (FaultAt23 Block kp ((publishVocab tb off σ m m.dmem).topoIf tpr) b.rt b.S σ (Hm m.dmem) x program e m) Block b tb off S k ks ke Hm x program e bl σ m L [⟨m, Kraken.label! cpuProveLabel⟩]) h fun L hL h ↦ by
      have stops : ∀ q ∈ L, WayStopOf .alloc (OrOff Ef r) (OrOff Ep r) b tb off q → WayStopOf .alloc Ef Ep b tb off q := fun q hq ↦ .imp_right (setupStop_on_run (on (fun q hq ↦ (hL q hq).imp fun _ h ↦ h.2) q hq))
      rw [List.nil_append, hc] at h
      exact (h.stops stops fun hE h ↦ h.map stops hE).ends (fun _ h ↦ h.le tpr) fun hE h ↦ h.map (fun _ _ ↦ id) hE
    exact chain_end ⟨n, h1⟩ fun L hL h ↦ h.stops hL fun hE h ↦ h.map hL hE

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.call_runs
