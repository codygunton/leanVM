module

public import ProverAsm.Contract.Prove.PacketsAt118
public import ProverEnd.Published

/-!
# The build's packets in the published run

`packets_published_of_execute`: at `prove_execution`'s entry in the published run (the state of `PublishedEnd.build`), the run reaches the build's start at 118 with its run to the
cuts at 2656 and 2658 (`PacketStart`), or an end before 118. The run of the input's program comes from the statement's executor alone, with no premise on the replay.
-/

namespace ProverEnd

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (RunCode)
open ProverAsm.Model.End (HeapBlock EntryTypes)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Trace (Emit)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce

-- a witness in the imports has a concrete `Host`; this theorem is for every host
set_option linter.concreteInstances false

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {tb cell : BitVec 64} {off Sw So cd : Nat}
  {Hm : DataMem → BitVec 64 → Prop} {Block : Type} {C : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}

/-- **The published run from `prove_execution`'s entry `mx` to the build's start at 118 with its run to 2656 and 2658**, or to an end before 118. The memory and the steps are those of the statement's execution `ex` and its replay. `at_` to `tables` are the fields of
`PublishedEnd.build`. -/
theorem packets_published_of_execute_libDf (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (B : ProveLibraryDf b.rt b.S Sw So tb cell off)
    (hv : ProverAsm.Statement.ValidInput x) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m mx : MachineData}
    {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} {P : Nat}
    (at_ : AtProve b tb cell off Hm x σ program bl m) (serial : SerialRun x program m1 y es) (pages : y.1.pages ≤ P)
    (gives : ∀ p w i, C.executeWith p w i = (.ok (withPages (serialExec program y es) P), ⟨y.2.2.toList⟩))
    (entry : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho ⟨mx, Host.addrOf cd⟩)
    (tables : TablesBuilt mx.dmem) (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    ∃ (σ1 : RtState) (ebl kbl : List HeapBlock) (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      Eventually (step1 Host.exe) (FromEntry cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program (withPages (serialExec program y es) P) ⟨y.2.2.toList⟩
        bl ebl kbl x.rho ex.memory (replayFactsOf hex).steps mx
        (PacketStart (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m b.rt (execStack b + 8) cd · tb off x (reg mx .r8) ex.memory (replayFactsOf hex).steps · · ·)) ⟨mx, Host.addrOf cd⟩ := by
  obtain ⟨σ1, e, ks, ebl, kbl, cold, T, pool, wp, sc, hran, hrun⟩ := packets_at_execution K L E B hv
    (runsProg_of_serial hv at_.made serial hex (replayFactsOf hex) (replayParts_of_execute hex _) pages (gives _ _ _)) at_ entry tables
  obtain ⟨he, rfl⟩ := Prod.mk.inj ((gives _ _ _).symm.trans hran)
  obtain rfl := Except.ok.inj he
  exact ⟨σ1, ebl, kbl, cold, T, pool, wp, sc, hrun⟩

/-- `packets_published_of_execute_libDf`, on a host where every step keeps the direction flag. -/
theorem packets_published_of_execute (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (B : ProveLibrary b.rt b.S Sw So tb cell off)
    (hv : ProverAsm.Statement.ValidInput x) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m mx : MachineData}
    {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} {P : Nat}
    (at_ : AtProve b tb cell off Hm x σ program bl m) (serial : SerialRun x program m1 y es) (pages : y.1.pages ≤ P)
    (gives : ∀ p w i, C.executeWith p w i = (.ok (withPages (serialExec program y es) P), ⟨y.2.2.toList⟩))
    (entry : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho ⟨mx, Host.addrOf cd⟩)
    (tables : TablesBuilt mx.dmem) (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    ∃ (σ1 : RtState) (ebl kbl : List HeapBlock) (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      Eventually (step1 Host.exe) (FromEntry cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program (withPages (serialExec program y es) P) ⟨y.2.2.toList⟩
        bl ebl kbl x.rho ex.memory (replayFactsOf hex).steps mx
        (PacketStart (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m b.rt (execStack b + 8) cd · tb off x (reg mx .r8) ex.memory (replayFactsOf hex).steps · · ·)) ⟨mx, Host.addrOf cd⟩ :=
  packets_published_of_execute_libDf K L E B.toDf hv at_ serial pages gives entry tables hex

end

#guard_axioms packets_published_of_execute_libDf
#guard_axioms packets_published_of_execute

end ProverEnd
