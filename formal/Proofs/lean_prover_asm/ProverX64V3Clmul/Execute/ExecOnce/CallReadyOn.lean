module

public import ProverX64V3Clmul.Execute.ExecOnce.CommitReadyOn
public import ProverX64V3Clmul.Execute.ExecOnce.AnyCall
import ProverAsm.Heavy

/-!
# The build of a call of Prove, with its states on the path (x86-64)

**`CallEndClosed.readyOn`**: for an input that comes to the build, the end of `prove_call_closed` has the state at 2658 with `prove_execution`'s entry, 118, 1856 and 2656 before it on the path, in this order
(`CommitReadyOn`), after the states up to the call of `segments::run`. Else a state of the path is at Prove's return address, or at a named stop; `CallEndClosed` says more of the return. It is made from the field `steps` of `CallEndClosed.built`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape callRepr)
open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime
open ProverAsm.Model.End (HeapBlock ReplayFacts)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Trace (Emit)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Shim (cpuProveLabel)

public section

/-- **The build with its states on the path**, or a state of the path at Prove's return address, or at a named stop. -/
theorem CallEndClosed.readyOn [CallShape] [Host] {Block : Type} {b : ProverX64V3Clmul.Shim.Ctx} {tb : BitVec 64} {off cd S k ks ke : Nat} {M : BitVec 64 → Prop} {t : Option GPowHdr} {x : ProverAsm.Statement.Input}
    {L : List MachineState} (h : CallEndClosed Block b tb off cd S k ks ke M t x L) (hv : ProverAsm.Statement.ValidInput x) :
    (∃ (ex : Execution x.prog) (Rp : ReplayFacts x.prog x.input ex) (r : MachineState) (program : ProverAsm.Model.Shim.Program) (m1 : ProverAsm.Model.Execute.Mem GPow) (y : WalkState GPow)
        (es : List Emit) (bl0 : List HeapBlock) (σ0 : RtState) (m0 m : MachineData) (c : SegRun.Top.Ctx) (f : MachineState),
      x.execution = .ok ex ∧ StartReturned callRepr b tb x r ∧ AtProve b tb (tb + addrOf workerIdDtpoffLabel) off (callMem tb M t) x σ0 program bl0 m0 ∧
      ProverX64V3Clmul.Shim.StartProgram x program ∧ SerialRun x program m1 y es ∧ ¬ StackTooLarge Block program y es ∧ RunCall b.rt tb off S ks x program m c ∧
      CommitReadyOn Block b (sharedMem tb M t) tb off cd (callMem tb M t) x Rp program y es bl0 σ0 m0
        ([⟨b.m0, Host.addrOf b.k⟩] ++ [r] ++ [⟨m0, Kraken.label! cpuProveLabel⟩] ++ [⟨m, Kraken.label! executeOnceLabel⟩] ++ [⟨c.m0, Host.addrOf c.k⟩]) L f) ∨
    ∃ st ∈ L, st.pc = retOf b.m0 ∨ CallStop b tb off cd S st ∨ ∃ σ m, SegStopLanes AtStop (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st := by
  cases h with
  | returned mem back => exact .inr ⟨_, mem, .inl back.pc⟩
  | refused mem back _ => exact .inr ⟨_, mem, .inl back.ret.1⟩
  | stopped mem stop => exact .inr ⟨_, mem, .inr (.inl stop)⟩
  | segment mem _ stop => exact .inr ⟨_, mem, .inr (.inr ⟨_, _, stop⟩)⟩
  | built _ halts _ started at_ made serial fits call steps =>
    obtain ⟨f, h⟩ := readyOn_of_steps steps hv made serial
    exact .inl ⟨_, _, _, _, _, _, _, _, _, _, _, _, f, halts, started, at_, made, serial, fits, call, h⟩

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.CallEndClosed.readyOn
