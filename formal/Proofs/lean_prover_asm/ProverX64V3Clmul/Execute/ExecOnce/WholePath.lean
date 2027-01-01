module

public import ProverX64V3Clmul.Execute.ExecOnce.ProveInOrder
import ProverAsm.Heavy

/-!
# A path of Prove with no stop has all its cuts (x86-64)

In `ProveInOrder` each clause may end at a stop, and the path goes on. So its text alone admits a path where one clause ends early and a later cut of another clause is there. **`ProveInOrder.whole`**:
if no state that the path names is at a stop entry or at a named end of `POOL`'s setup (`StopFrom`), no clause ends early. The path then has, *in this order*: `start`'s return, `cpu::prove`'s call, the call of `execute_once`, the
seed, the launch and the join (or the epilogue, with no launch named), `execute_once`'s return, `prove_execution`'s entry, 69, 118, 1856, 2009, 2656, 2658, and after 118 all six fills in their order.
What is left are two ends with an error: Prove's return for a bad input (`ReturnK`), and `FrontErr`: `prove_execution`'s return for unconstrained reads, or its state at 112 after `layout_of`'s error.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape callRepr)
open NativeRustcX64 LeanVM LeanVM.Protocol.Verifier LeanVM.Semantics LeanVM.Extraction LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (gPowBlocks)
open ProverAsm.Layout.X64.Build.S4 (WarmCall ColdCall WarmDone ColdDone FillsOn)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Trace (Emit)
open ProverX64V3Clmul.DispKit (Runs SetupStopIn)
open ProverX64V3Clmul.Execute.SegRun.Top (AtRet AtLaunch JoinedCut GoesOn)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (joinStop_ok)
open ProverX64V3Clmul.Runtime (AllocAbort holeRt)
open ProverX64V3Clmul.Shim.ProveExec (At69)
open ProverX64V3Clmul.Shim (cpuProveLabel atStop_of_atAllocFailure)
open scoped List

@[expose] public section

/-- No state of the path is at a stop entry, or at a named end of `POOL`'s setup. -/
def NoStop [Host] (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off : Nat) (L : List MachineState) : Prop := ∀ q ∈ L, ¬ StopFrom b tb off q

/-- **The six fills in their order on the path `L`, after the states `D`, with no stop**: `FillsInOrderOf Ep` where no chain ends early. `Ep`: the ends of `POOL`'s setup. -/
def FillsWhole [Host] (Ep : MachineState → Prop) (rt : Runtime) (S Si k : Nat) (tb : BitVec 64) (tlsOff : Nat) (a : BuildArgs) (m : MachineData) (L D : List MachineState) : Prop :=
  FillsOn L (WarmCall FailStop rt (S - 8) (tb + addrOf workerIdDtpoffLabel) tb tlsOff (k + 2113) a) (WarmDone rt (S - 8) (tb + addrOf workerIdDtpoffLabel) tb tlsOff (k + 2113) a) (fun _ ↦ False) 6 0 D ∨
  (PoolUninit m.dmem ∧ ∃ n, 2 ≤ n ∧ TopologyAt n m.dmem ∧
    let rt' := holeRt rt m.dmem
    let Stp := ColdEndStopOf Ep rt' Si tb tlsOff ⟨m, Host.addrOf (k + 118)⟩
    FillsOn L (fun t s ↦ ColdCall Stp rt' (S - 8) Si (tb + addrOf workerIdDtpoffLabel) tb tlsOff (k + 2113) a t n s ∨ WarmCall Stp rt' (S - 8) (tb + addrOf workerIdDtpoffLabel) tb tlsOff (k + 2113) a t s)
      (fun t s r ↦ ColdDone rt' (S - 8) Si (tb + addrOf workerIdDtpoffLabel) tb tlsOff (k + 2113) a t n s r ∨ WarmDone rt' (S - 8) (tb + addrOf workerIdDtpoffLabel) tb tlsOff (k + 2113) a t s r)
      (fun _ ↦ False) 6 0 D)

/-- **From `prove_execution`'s entry `mx`, the last of `D`, on the path `L`, with no early end**: 69, 118 with the build's arguments `a`, the window (1856), the lanes (2009), the end of the build
(2656) and of the trace's drop (2658), in this order, and after 118 the six fills with no stop. Or `prove_execution`'s end with an error (`Err`), at the place of 69 or of 118. -/
def ExecutionWhole [Host] (Ep : MachineState → Prop) (rt : Runtime) (S Si k : Nat) (tb : BitVec 64) (off : Nat) (x : ProverAsm.Statement.Input) {κ : Nat} (img : MemoryImage κ) (steps : Array Step) (bl : List HeapBlock)
    (mx : MachineData) (Err : MachineState → Prop) (L D : List MachineState) : Prop :=
  (∃ s, D ++ [s] <+ L ∧ (Err s ∨ s.pc = Host.addrOf (k + 69) ∧ ∃ s', D ++ [s] ++ [s'] <+ L ∧ Err s')) ∨
  ∃ (d m1 : MachineData) (w j e f : MachineState) (σ : RtState) (M : BitVec 64 → Prop) (a : BuildArgs),
    D ++ [⟨d, Host.addrOf (k + 69)⟩] ++ [⟨m1, Host.addrOf (k + 118)⟩] ++ [w] ++ [j] ++ [e] ++ [f] <+ L ∧ At69 mx d ∧
      ProverAsm.Contract.Prove.Handoff.Entry rt S σ tb off x (reg mx .r8) img steps (bl ++ gPowBlocks m1.dmem) a m1 ∧ w.pc = Host.addrOf (k + 1856) ∧ j.pc = Host.addrOf (k + 2009) ∧ e.pc = Host.addrOf (k + 2656) ∧
      RetainedCut rt S k σ M tb off x (reg mx .r8) (bl ++ gPowBlocks m1.dmem) a m1 w.data e ∧ DropDone rt S k σ M tb off x (reg mx .r8) (bl ++ gPowBlocks m1.dmem) a m1 w.data e f ∧
      FillsWhole Ep rt S Si k tb off a m1 L (D ++ [⟨d, Host.addrOf (k + 69)⟩] ++ [⟨m1, Host.addrOf (k + 118)⟩])

end

public section

section
variable {L D : List MachineState}

private theorem last_mem {α : Type} {L D : List α} {a : α} (h : D ++ [a] <+ L) : a ∈ L := h.subset (List.mem_append_right _ (List.mem_singleton_self a))

/-- With no stop on the path, the fills' chain does not end early. -/
theorem fillsOn_noStop {Call : Nat → MachineState → Prop} {Done : Nat → MachineState → MachineState → Prop} {Stp : MachineState → Prop} (hS : ∀ q ∈ L, ¬ Stp q) :
    ∀ {n t : Nat} {C : List MachineState}, FillsOn L Call Done Stp n t C → FillsOn L Call Done (fun _ ↦ False) n t C
  | 0, _, _, _ => trivial
  | _ + 1, _, _, ⟨c, h1, h2⟩ => ⟨c, h1, .inr (by
      obtain ⟨h3, r, h4, h5⟩ := h2.resolve_left (hS c (last_mem h1))
      obtain ⟨h6, h7⟩ := h5.resolve_left (hS r (last_mem h4))
      exact ⟨h3, r, h4, .inr ⟨h6, fillsOn_noStop hS h7⟩⟩)⟩

variable [Host] {st : MachineState} {b : ProverX64V3Clmul.Shim.Ctx} {tb cell : BitVec 64} {off cd S k ks ke : Nat}

/-- A `WayStop` is one of the ends of `StopFrom`. -/
theorem WayStopOf.stopFrom (h : WayStop b tb off st) : StopFrom b tb off st := h.elim (fun h ↦ .inl (.stop (joinStop_ok.1 st h))) ProverX64V3Clmul.DispKit.SetupStopOf.ends

/-- A `RunOnceStop` is one of the ends of `StopFrom`. -/
theorem RunOnceStopOf.stopFrom {σ0 : RtState} {m0 : MachineData} (h : RunOnceStop b tb off S σ0 m0 st) : StopFrom b tb off st :=
  h.elim (fun h ↦ .inl (.stop (atStop_of_atAllocFailure h.1))) fun h ↦ h.elim ProverX64V3Clmul.DispKit.SetupStopOf.ends fun h ↦ .inl (.stop (joinStop_ok.1 st h.1))

/-- A stop at a failed allocation is a stop entry. -/
theorem allocationStop_atStop (h : AllocationStop st) : AtStop st := atStop_of_atAllocFailure h.1

/-- A stop of the build is one of the ends of `StopFrom`. -/
theorem buildStop_stopFrom {rt : Runtime} {m : MachineData} (h : BuildStopOf (PoolStops b tb off) rt k tb off m st) : StopFrom b tb off st := by
  rcases h with h | ⟨-, -, _, -, _, _, h⟩
  · exact .inl (.stop (allocationStop_atStop h))
  · exact .inr h.1

/-- A stop inside `layout_of` is a stop entry. -/
theorem layoutStopIn_atStop {rt : Runtime} {d : MachineData} (h : LayoutStopIn rt S k d st) : AtStop st := by
  obtain ⟨_, h, -⟩ := h
  exact h.1

/-- A `ColdEndStopOf` is one of the ends of `StopFrom`. -/
theorem coldEndStop_stopFrom {rt : Runtime} {Si : Nat} {s : MachineState} (h : ColdEndStopOf (PoolStops b tb off) rt Si tb off s st) : StopFrom b tb off st := by
  rcases h with h | ⟨_, _, h⟩
  · exact .inl (.stop h.atStop)
  · exact .inr h.1

/-- **`prove_execution` with no early end.** -/
theorem executionOn_whole {Block : Type} {Bs : HeapBlock → Prop} {cold : Option Nat} {C : Callees (EntryTypes RunTrace Block)} {Z : BitVec 64 → Prop} {σ0 σ : RtState} {m0 mx : MachineData} {rt : Runtime}
    {Si T : Nat} {pool wp : BitVec 64} {sc : Scratches} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {e : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block)}
    {kss : ProverAsm.Model.Orch.Blocks} {bl ebl kbl : List HeapBlock} {ρ κ : Nat} {img : MemoryImage κ} {steps : Array Step}
    (h : ExecutionOnOf (PoolStops b tb off) Bs cold C Z σ0 m0 rt S Si k σ T pool wp cell tb sc off x program e kss bl ebl kbl ρ img steps mx L D) (hn : NoStop b tb off L) :
    ExecutionWhole (PoolStops b tb off) rt (S + 8) Si k tb off x img steps bl mx (FrontErr (warmHold σ tb T pool wp sc mx.dmem) C rt S k σ x program e kss ebl kbl ρ mx) L D := by
  obtain ⟨s, hs, h | ⟨d, rfl, h69, s', hs', h⟩⟩ := h
  · exact .inl ⟨s, hs, .inl h⟩
  rcases h with h | h | ⟨m1, σ1, a, rfl, -, hE, -, -, M, t, -, -, -, hb⟩
  · exact .inl ⟨_, hs, .inr ⟨rfl, s', hs', h⟩⟩
  · exact absurd (.inl (.stop (layoutStopIn_atStop h))) (hn s' (last_mem hs'))
  obtain ⟨w, hw, h⟩ := hb.cuts
  obtain ⟨⟨w1, -⟩, j, hj, h⟩ := h.resolve_left fun h ↦ hn w (last_mem hw) (buildStop_stopFrom h)
  obtain ⟨⟨j1, -⟩, e, he, h⟩ := h.resolve_left fun h ↦ hn j (last_mem hj) (buildStop_stopFrom h)
  obtain ⟨⟨e1, e2⟩, f, hf, h⟩ := h.resolve_left fun h ↦ hn e (last_mem he) (buildStop_stopFrom h)
  replace h := h.resolve_left fun h ↦ hn f (last_mem hf) (.inl (.stop (allocationStop_atStop h)))
  rcases hb.fills with hF | ⟨hu, n, h2, hT, hF⟩
  · exact .inr ⟨d, m1, w, j, e, f, σ1, M, a, hf, h69, hE, w1, j1, e1, e2, h, .inl (fillsOn_noStop (fun q hq h ↦ hn q hq (.inl (.stop (FailStop.atStop h)))) hF)⟩
  · exact .inr ⟨d, m1, w, j, e, f, σ1, M, a, hf, h69, hE, w1, j1, e1, e2, h, .inr ⟨hu, n, h2, hT, fillsOn_noStop (fun q hq h ↦ hn q hq (coldEndStop_stopFrom h)) hF⟩⟩

/-- **From a state in the call of `execute_once` at `m`, with no early end**: its return `r`, then `prove_execution`'s entry `q` with the published run, then `ExecutionWhole`. -/
theorem BackOnOf.whole_on [CallShape] {Block : Type} {Hm : DataMem → BitVec 64 → Prop} {x : ProverAsm.Statement.Input} {ex : Execution x.prog} {Rp : ReplayFacts x.prog x.input ex} {program : ProverAsm.Model.Shim.Program}
    {y : WalkState GPow} {es : List Emit} {bl0 : List HeapBlock} {σ0 : RtState} {m0 m : MachineData} (h : BackOn Block b tb off cd S Hm x Rp program y es bl0 σ0 m0 m L D) (hn : NoStop b tb off L) :
    ∃ r q, D ++ [r] ++ [q] <+ L ∧ r.pc = retOf m ∧ rspOf r.data = rspOf m + 8#64 ∧
      ExecuteOncePost (publishVocab tb off σ0 m0 m0.dmem) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedRepr Block) b.rt (S + segRunFrame + frameSize) σ0 (Hm m0.dmem) program true m r.data ∧
      q.pc = Host.addrOf cd ∧ ∃ (C : Callees (EntryTypes RunTrace Block)) (P : Nat), y.1.pages ≤ P ∧
        AtExecutionWith (OwnBlocks σ0 (Hm m0.dmem)) C (runRepr Block) b.rt tb (tb + addrOf workerIdDtpoffLabel) off b.σ₀ b.m0 (Hm m0.dmem) σ0 m0 b.S (b.S - 1024) x program bl0 x.rho q ∧
        ∃ σ1 ebl kbl T pool wp sc, ExecutionWhole (PoolStops b tb off) b.rt (execStack b + 8) (b.rt.budget + 8) cd tb off x ex.memory Rp.steps bl0 q.data (FrontErr (warmHold σ1 tb T pool wp sc q.data.dmem) C b.rt (execStack b) cd σ1 x program
          (withPages (serialExec program y es) P) ⟨y.2.2.toList⟩ ebl kbl x.rho q.data) L (D ++ [r] ++ [q]) := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨⟨r1, r2, r3⟩, q, hq, h⟩ := h.resolve_left fun h ↦ hn r (last_mem hr) h.stopFrom
  obtain ⟨mx, P, C, rfl, hP, -, e1, -, σ1, ebl, kbl, cold, T, pool, wp, sc, h⟩ := h.resolve_left fun h ↦ hn q (last_mem hq) h.1.stopFrom
  exact ⟨r, _, hq, r1, r2, r3, rfl, C, P, hP, e1, σ1, ebl, kbl, T, pool, wp, sc, executionOn_whole h hn⟩

/-- **`whole_on` for the C entry's program** (`shimRepr`). -/
theorem BackOnOf.whole {Block : Type} {Hm : DataMem → BitVec 64 → Prop} {x : ProverAsm.Statement.Input} {ex : Execution x.prog} {Rp : ReplayFacts x.prog x.input ex} {program : ProverAsm.Model.Shim.Program}
    {y : WalkState GPow} {es : List Emit} {bl0 : List HeapBlock} {σ0 : RtState} {m0 m : MachineData} (h : BackOn Block b tb off cd S Hm x Rp program y es bl0 σ0 m0 m L D) (hn : NoStop b tb off L) :
    ∃ r q, D ++ [r] ++ [q] <+ L ∧ r.pc = retOf m ∧ rspOf r.data = rspOf m + 8#64 ∧
      ExecuteOncePost (publishVocab tb off σ0 m0 m0.dmem) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedRepr Block) b.rt (S + segRunFrame + frameSize) σ0 (Hm m0.dmem) program true m r.data ∧
      q.pc = Host.addrOf cd ∧ ∃ (C : Callees (EntryTypes RunTrace Block)) (P : Nat), y.1.pages ≤ P ∧
        AtExecutionWith (OwnBlocks σ0 (Hm m0.dmem)) C (runRepr Block) b.rt tb (tb + addrOf workerIdDtpoffLabel) off b.σ₀ b.m0 (Hm m0.dmem) σ0 m0 b.S (b.S - 1024) x program bl0 x.rho q ∧
        ∃ σ1 ebl kbl T pool wp sc, ExecutionWhole (PoolStops b tb off) b.rt (execStack b + 8) (b.rt.budget + 8) cd tb off x ex.memory Rp.steps bl0 q.data (FrontErr (warmHold σ1 tb T pool wp sc q.data.dmem) C b.rt (execStack b) cd σ1 x program
          (withPages (serialExec program y es) P) ⟨y.2.2.toList⟩ ebl kbl x.rho q.data) L (D ++ [r] ++ [q]) :=
  BackOnOf.whole_on h hn

/-- **From `cpu::prove`'s call, with no early end**: the call of `execute_once` at `m`, the seed's call `c` of `segments::run`, its launch and join (or its epilogue, with no launch named), and from the last
of these `BackOn.whole`. `J`: the join, if the path names a launch. -/
theorem WayOnOf.whole_on [CallShape] {Block : Type} {Hm : DataMem → BitVec 64 → Prop} {x : ProverAsm.Statement.Input} {ex : Execution x.prog} {Rp : ReplayFacts x.prog x.input ex} {program : ProverAsm.Model.Shim.Program}
    {y : WalkState GPow} {es : List Emit} {bl0 : List HeapBlock} {σ0 : RtState} {m0 : MachineData} (h : WayOn Block b tb off cd S k ks ke Hm x Rp program y es bl0 σ0 m0 L D) (hn : NoStop b tb off L) :
    ∃ (m : MachineData) (c : SegRun.Top.Ctx) (u : MachineState) (J : List MachineState), RunCall b.rt tb off S ks x program m c ∧
      ((AtRet c u ∧ J = []) ∨ ∃ s t yp p n j c', AtLaunch c s t yp p n u ∧ GoesOn c off c' ∧ JoinedCut c' s t yp p n j ∧ J = [j]) ∧
      BackOn Block b tb off cd S Hm x Rp program y es bl0 σ0 m0 m L (D ++ [⟨m, Kraken.label! executeOnceLabel⟩] ++ [⟨c.m0, Host.addrOf c.k⟩] ++ [u] ++ J) := by
  obtain ⟨m, _, -, -, -, -, q, hq, h⟩ := h
  obtain ⟨c, hc, rfl, u, hu, h⟩ := h.resolve_left fun h ↦ hn q (last_mem hq) h.stopFrom
  rcases h.resolve_left fun h ↦ hn u (last_mem hu) h.stopFrom with ⟨h1, h⟩ | ⟨s, t, yp, p, n, -, h1, j, hj, h⟩
  · exact ⟨m, c, u, [], hc, .inl ⟨h1, rfl⟩, by rwa [List.append_nil]⟩
  · obtain ⟨c', h2, h3, h⟩ := h.resolve_left fun h ↦ hn j (last_mem hj) h.stopFrom
    exact ⟨m, c, u, [j], hc, .inr ⟨s, t, yp, p, n, j, c', h1, h2, h3, rfl⟩, h⟩

/-- **`whole_on` for the C entry's program** (`shimRepr`). -/
theorem WayOnOf.whole {Block : Type} {Hm : DataMem → BitVec 64 → Prop} {x : ProverAsm.Statement.Input} {ex : Execution x.prog} {Rp : ReplayFacts x.prog x.input ex} {program : ProverAsm.Model.Shim.Program}
    {y : WalkState GPow} {es : List Emit} {bl0 : List HeapBlock} {σ0 : RtState} {m0 : MachineData} (h : WayOn Block b tb off cd S k ks ke Hm x Rp program y es bl0 σ0 m0 L D) (hn : NoStop b tb off L) :
    ∃ (m : MachineData) (c : SegRun.Top.Ctx) (u : MachineState) (J : List MachineState), RunCall b.rt tb off S ks x program m c ∧
      ((AtRet c u ∧ J = []) ∨ ∃ s t yp p n j c', AtLaunch c s t yp p n u ∧ GoesOn c off c' ∧ JoinedCut c' s t yp p n j ∧ J = [j]) ∧
      BackOn Block b tb off cd S Hm x Rp program y es bl0 σ0 m0 m L (D ++ [⟨m, Kraken.label! executeOnceLabel⟩] ++ [⟨c.m0, Host.addrOf c.k⟩] ++ [u] ++ J) :=
  WayOnOf.whole_on h hn

/-- **A path of Prove with no stop has all its cuts, in order.** `Sp`: the stops of `start`, which are stop entries. Else Prove returned with an error of the input. -/
theorem ProveInOrder.whole_on [CallShape] {Block : Type} {Sp : MachineState → Prop} {C₀ : Callees (EntryTypes RunTrace Block)} {H : BitVec 64 → Prop} {Hm : DataMem → BitVec 64 → Prop} {x : ProverAsm.Statement.Input}
    {ex : Execution x.prog} {Rp : ReplayFacts x.prog x.input ex} (h : ProveInOrder Sp C₀ b tb cell off cd S k ks ke H Hm x Rp L D) (hSp : ∀ st, Sp st → AtStop st) (hn : NoStop b tb off L) :
    ∃ r q, D ++ [r] ++ [q] <+ L ∧ StartReturned callRepr b tb x r ∧ (ReturnK C₀ b tb x q ∨
      ∃ (program : ProverAsm.Model.Shim.Program) (y : WalkState GPow) (es : List Emit) (bl0 : List HeapBlock) (σ0 : RtState) (m0 m : MachineData) (c : SegRun.Top.Ctx) (u : MachineState) (J : List MachineState),
        q = ⟨m0, Kraken.label! cpuProveLabel⟩ ∧ AtProve b tb cell off Hm x σ0 program bl0 m0 ∧ RunCall b.rt tb off S ks x program m c ∧
        ((AtRet c u ∧ J = []) ∨ ∃ s t yp p n j c', AtLaunch c s t yp p n u ∧ GoesOn c off c' ∧ JoinedCut c' s t yp p n j ∧ J = [j]) ∧
        ∃ r' mx, D ++ [r] ++ [q] ++ [⟨m, Kraken.label! executeOnceLabel⟩] ++ [⟨c.m0, Host.addrOf c.k⟩] ++ [u] ++ J ++ [r'] ++ [mx] <+ L ∧ r'.pc = retOf m ∧
          ExecuteOncePost (publishVocab tb off σ0 m0 m0.dmem) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedRepr Block) b.rt (S + segRunFrame + frameSize) σ0 (Hm m0.dmem) program true m r'.data ∧
          mx.pc = Host.addrOf cd ∧ ∃ (C : Callees (EntryTypes RunTrace Block)) (P : Nat), y.1.pages ≤ P ∧
            AtExecutionWith (OwnBlocks σ0 (Hm m0.dmem)) C (runRepr Block) b.rt tb (tb + addrOf workerIdDtpoffLabel) off b.σ₀ b.m0 (Hm m0.dmem) σ0 m0 b.S (b.S - 1024) x program bl0 x.rho mx ∧
            ∃ σ1 ebl kbl T pool wp sc, ExecutionWhole (PoolStops b tb off) b.rt (execStack b + 8) (b.rt.budget + 8) cd tb off x ex.memory Rp.steps bl0 mx.data
              (FrontErr (warmHold σ1 tb T pool wp sc mx.data.dmem) C b.rt (execStack b) cd σ1 x program (withPages (serialExec program y es) P) ⟨y.2.2.toList⟩ ebl kbl x.rho mx.data) L
              (D ++ [r] ++ [q] ++ [⟨m, Kraken.label! executeOnceLabel⟩] ++ [⟨c.m0, Host.addrOf c.k⟩] ++ [u] ++ J ++ [r'] ++ [mx])) := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨h1, q, hq, h⟩ := h.resolve_left fun h ↦ hn r (last_mem hr) (.inl (.stop (hSp r h)))
  refine ⟨r, q, hq, h1, h.imp_right ?_⟩
  rintro ⟨m0, σ0, program, bl0, m1, y, es, rfl, hA, -, -, -, -, -, h⟩
  obtain ⟨m, c, u, J, hc, hu, h⟩ := h.whole_on hn
  obtain ⟨r', mx, h2, h3, -, h4, h5⟩ := h.whole_on hn
  exact ⟨program, y, es, bl0, σ0, m0, m, c, u, J, rfl, hA, hc, hu, r', mx, h2, h3, h4, h5⟩

/-- **`whole_on` for the C entry's program** (`shimRepr`). -/
theorem ProveInOrder.whole {Block : Type} {Sp : MachineState → Prop} {C₀ : Callees (EntryTypes RunTrace Block)} {H : BitVec 64 → Prop} {Hm : DataMem → BitVec 64 → Prop} {x : ProverAsm.Statement.Input}
    {ex : Execution x.prog} {Rp : ReplayFacts x.prog x.input ex} (h : ProveInOrder Sp C₀ b tb cell off cd S k ks ke H Hm x Rp L D) (hSp : ∀ st, Sp st → AtStop st) (hn : NoStop b tb off L) :
    ∃ r q, D ++ [r] ++ [q] <+ L ∧ StartReturned shimRepr b tb x r ∧ (ReturnK C₀ b tb x q ∨
      ∃ (program : ProverAsm.Model.Shim.Program) (y : WalkState GPow) (es : List Emit) (bl0 : List HeapBlock) (σ0 : RtState) (m0 m : MachineData) (c : SegRun.Top.Ctx) (u : MachineState) (J : List MachineState),
        q = ⟨m0, Kraken.label! cpuProveLabel⟩ ∧ AtProve b tb cell off Hm x σ0 program bl0 m0 ∧ RunCall b.rt tb off S ks x program m c ∧
        ((AtRet c u ∧ J = []) ∨ ∃ s t yp p n j c', AtLaunch c s t yp p n u ∧ GoesOn c off c' ∧ JoinedCut c' s t yp p n j ∧ J = [j]) ∧
        ∃ r' mx, D ++ [r] ++ [q] ++ [⟨m, Kraken.label! executeOnceLabel⟩] ++ [⟨c.m0, Host.addrOf c.k⟩] ++ [u] ++ J ++ [r'] ++ [mx] <+ L ∧ r'.pc = retOf m ∧
          ExecuteOncePost (publishVocab tb off σ0 m0 m0.dmem) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedRepr Block) b.rt (S + segRunFrame + frameSize) σ0 (Hm m0.dmem) program true m r'.data ∧
          mx.pc = Host.addrOf cd ∧ ∃ (C : Callees (EntryTypes RunTrace Block)) (P : Nat), y.1.pages ≤ P ∧
            AtExecutionWith (OwnBlocks σ0 (Hm m0.dmem)) C (runRepr Block) b.rt tb (tb + addrOf workerIdDtpoffLabel) off b.σ₀ b.m0 (Hm m0.dmem) σ0 m0 b.S (b.S - 1024) x program bl0 x.rho mx ∧
            ∃ σ1 ebl kbl T pool wp sc, ExecutionWhole (PoolStops b tb off) b.rt (execStack b + 8) (b.rt.budget + 8) cd tb off x ex.memory Rp.steps bl0 mx.data
              (FrontErr (warmHold σ1 tb T pool wp sc mx.data.dmem) C b.rt (execStack b) cd σ1 x program (withPages (serialExec program y es) P) ⟨y.2.2.toList⟩ ebl kbl x.rho mx.data) L
              (D ++ [r] ++ [q] ++ [⟨m, Kraken.label! executeOnceLabel⟩] ++ [⟨c.m0, Host.addrOf c.k⟩] ++ [u] ++ J ++ [r'] ++ [mx])) :=
  ProveInOrder.whole_on h hSp hn

end

end

#guard_axioms ProveInOrder.whole

end ProverX64V3Clmul.Execute.ExecOnce
