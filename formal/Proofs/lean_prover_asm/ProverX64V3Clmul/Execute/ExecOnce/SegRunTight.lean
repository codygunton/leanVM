module

public import ProverX64V3Clmul.Execute.ExecOnce.OnceTotal
public import ProverX64V3Clmul.Execute.ExecOnce.TightKit
import ProverAsm.Heavy

/-!
# `segments::run`'s contract for calls with few shared reads (x86-64)

`SegRunAtTight`: `SegRunAtOnce`, but only for the calls where few of the shared reads are enough (`TightAt`). `execute_once` makes such calls only.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape)
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement (Input)

/-- **`SegRunAtOnce` for the calls with few shared reads.** -/
@[expose] public def SegRunAtTight [CallShape] [Host] (Stp : MachineState → Prop) (rt : Runtime) (tb : BitVec 64) (off S0 S : Nat) (x : Input) (program : ProverAsm.Model.Shim.Program) (σ0 : RtState)
    (H0 : BitVec 64 → Prop) (m0 : MachineData) : Prop :=
  SegRunIn Stp (publishVocab tb off σ0 m0 m0.dmem) rt S (HeapByte (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0) fun plan T s r t d R bl' ↦
    (plan = (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 ∧
      s = seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1 ∧ NoWrap (reg d .rsi) 48 ∧
      ∃ σ H bl seg m, ExecuteOncePre (publishVocab tb off σ0 m0 m0.dmem) (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 ProverAsm.Model.End.Repr.callRepr rt
          (S + segRunFrame + frameSize) σ H x program bl seg m ∧
        CallShare tb (tb + addrOf workerIdDtpoffLabel) off σ0 m0 (EntryWr tb (tb + addrOf workerIdDtpoffLabel) off σ0 m0 m0.dmem σ H m (· ∈ onceBuf m)) S T r t d R bl') ∧
      TightAt R plan x.prog s.2.1.streams d

end ProverX64V3Clmul.Execute.ExecOnce
