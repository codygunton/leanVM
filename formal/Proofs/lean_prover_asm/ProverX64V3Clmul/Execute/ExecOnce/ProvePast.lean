module

public import ProverX64V3Clmul.Execute.ExecOnce.StopFrom
public import ProverX64V3Clmul.Execute.ExecOnce.ProvePackets
public import ProverAsm.Contract.Prove.Handoff.PastDrop
import ProverAsm.Heavy

/-!
# The published run of `leanvm_prover_prove`, continued from the trace's drop (x86-64)

- `PastEnd`: the ends of `PublishedEnd`, with the build's run continued from 2658 to an end `N`;
- **`PublishedEnd.past`**: each state of `PublishedEnd` goes on to `PastEnd`, if `N` is reached from the state at 2658.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Trace (Emit)
open ProverX64V3Clmul.DispKit (Runs RunsBy SetupStopIn)
open ProverX64V3Clmul.Runtime (AllocAbort)

public section

/-- **The ends of the run** from Prove's entry `b`, for an end `N` of the run from 2658. `build` is `PublishedEnd.build` with `PastFrom` in the place of the cuts; the others are those of
`PublishedEnd`. -/
inductive PastEnd [Host] {Block : Type} (N : RtState → Nat → BitVec 64 → BitVec 64 → Scratches → ProverAsm.Model.Witness.Columns.StackWitness → MachineData → MachineState → Prop)
    (C₀ : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx) (tb cell : BitVec 64) (off cd S : Nat)
    (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input) {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (st : MachineState) : Prop
  | build {σ program bl m} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} {P : Nat} {C : Callees (EntryTypes RunTrace Block)}
      {σ1 ebl kbl cold T pool wp sc} {mx : MachineData}
      (at_ : AtProve b tb cell off Hm x σ program bl m) (loaded : ExecLoaded (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m tb off)
      (serial : SerialRun x program m1 y es) (pages : y.1.pages ≤ P)
      (gives : ∀ p w i, C.executeWith p w i = (.ok (withPages (serialExec program y es) P), ⟨y.2.2.toList⟩))
      (runs : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨mx, Host.addrOf cd⟩)
      (entry : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho ⟨mx, Host.addrOf cd⟩)
      (tables : TablesBuilt mx.dmem)
      (run : FromEntry cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program (withPages (serialExec program y es) P) ⟨y.2.2.toList⟩ bl ebl kbl x.rho ex.memory Rp.steps mx
        (PastFrom (PoolStops b tb off) N (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m b.rt (execStack b + 8) cd · tb off x (reg mx .r8) · · ·) st)
  | final (end_ : ReturnK C₀ b tb x st) (early : RunsBy Host.exe (AtCpuProve b tb cell off Hm x) ⟨b.m0, Host.addrOf b.k⟩ st)
      (before : RunsBy Host.exe (AtPublishedEntry Block b tb cell off Hm x) ⟨b.m0, Host.addrOf b.k⟩ st)
  | startup (stop : AllocAbort st) (early : RunsBy Host.exe (AtCpuProve b tb cell off Hm x) ⟨b.m0, Host.addrOf b.k⟩ st)
      (before : RunsBy Host.exe (AtPublishedEntry Block b tb cell off Hm x) ⟨b.m0, Host.addrOf b.k⟩ st)
  | claim {σ program bl m} {y : WalkState GPow} {es : List Emit} (in_ : InExecute Block b tb cell off S Hm x σ program bl m y es st)
      (stop : AllocAbort st ∨ SegStopOf (StopFrom b tb off) (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st)
  | setup {σ program bl m} {y : WalkState GPow} {es : List Emit} (in_ : InExecute Block b tb cell off S Hm x σ program bl m y es st)
      (stop : SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st)

/-- **From `PublishedEnd` to `PastEnd`.** `hN`: `N` is reached from each state at 2658 of a build's run from a start `m` at 118 with `Entry` and `BuildRest`. -/
theorem PublishedEnd.past [Host] {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {b : ProverX64V3Clmul.Shim.Ctx} {tb cell : BitVec 64} {off cd S : Nat}
    {Hm : DataMem → BitVec 64 → Prop} {x : ProverAsm.Statement.Input} {ex : Execution x.prog} {Rp : ReplayFacts x.prog x.input ex} {st : MachineState}
    {N : RtState → Nat → BitVec 64 → BitVec 64 → Scratches → ProverAsm.Model.Witness.Columns.StackWitness → MachineData → MachineState → Prop}
    (h : PublishedEnd C₀ b tb cell off cd S Hm x Rp st)
    (hN : ∀ {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {pi σ hold a m M cut σd T pool wp sc w d},
      ProverAsm.Contract.Prove.Handoff.Entry b.rt (execStack b + 8) σ tb off x pi img steps hold a m → BuildRest (execStack b + 8) σ tb off a m →
      DropAt b.rt (execStack b + 8) σ M tb off x pi hold a m cut σd T pool wp sc w d →
      Eventually (step1 Host.exe) (N σd T pool wp sc w d) ⟨d, Host.addrOf (cd + 2658)⟩) :
    Eventually (step1 Host.exe) (PastEnd N C₀ b tb cell off cd S Hm x Rp) st := by
  cases h with
  | build at_ loaded serial pages gives runs entry tables run =>
    exact (fromEntry_past run hN).mono fun _ hx ↦ .build at_ loaded serial pages gives runs entry tables hx
  | final end_ early before => exact .done _ (.final end_ early before)
  | startup stop early before => exact .done _ (.startup stop early before)
  | claim in_ stop => exact .done _ (.claim in_ stop)
  | setup in_ stop => exact .done _ (.setup in_ stop)

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.PublishedEnd.past
