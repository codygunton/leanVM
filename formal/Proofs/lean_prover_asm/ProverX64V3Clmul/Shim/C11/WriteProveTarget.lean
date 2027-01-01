import ProverX64V3Clmul.Shim.ProveJoin.ProofReturns
import ProverAsm.Heavy

/-!
# C11.04: the statement and the theorem that proves it

`Deployment.C11.Target.WriteProveResult` is the statement that `write_prove_result` proves (`Shim/ProveJoin/ProofReturns.lean`, which has the wrong returns too); it is `ProveJoin.WriteProveResult` by definition (`WriteProveResult_eq`).
-/

namespace Deployment.C11.Target

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced)
open ProverAsm.Model.End (HeapBlock EntryTypes proveBytes)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverX64V3Clmul.DispKit (BackFrom)
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Shim (cpuProveLabel)
open ProverX64V3Clmul.Shim.StartK (startWrites)

/-- C11.04, with the short buffer of C11.05 · **Prove writes the proof that `cpu::prove` returned, or only its length, and returns.**

**From** the return `f` of `cpu::prove` with the proof `bytes`, in a legal call `b` of Prove on the input `x`, first or later. **To** Prove's return, and to no other end: this code calls only `free`, `memcpy` and the drop of the program.

- `hlib`: the library's contracts, at the stacks given. `hcall`: the call, with the process that it finds.
- `hknown`: the state `m` at `cpu::prove`'s call, with the program that `start` made, and with what `start` left of the process.
- `hbuf`: at that call the output's buffer is as at the entry.
- `hback`: `cpu::prove` came back, and its result is `bytes`, in a block of its own, for some model `C` of its callees; the process is as a call that dispatches leaves it.

**The bytes are any bytes.** That they are `x.proof`, the specification's proof, is C11.09 and no part of this. That `cpu::prove` comes back with `hback`, and that `hbuf` holds there, are premises: no theorem gives them yet.

**The end**: RSP and the return address, the caller's registers, the direction flag; the length in the output, `fault_pc` 0; if the buffer is too small, status 3 and the buffer as at the entry, else status 0 and the bytes; no other memory of the caller is changed; a later call is legal. -/
def WriteProveResult [Host] : Prop :=
  ∀ (b : ProverX64V3Clmul.Shim.Ctx) (x : Input) (R M : BitVec 64 → Prop) (tb : BitVec 64) (off Sw So : Nat) (t : Option GPowHdr) (σ : RtState) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m : MachineData)
    (bytes : List UInt8) (f : MachineState),
    ListPlaced → Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k → BuildRunLink →
    (hlib : ProveLibraryDf b.rt b.S Sw So tb (tb + addrOf workerIdDtpoffLabel) off) →
    (hcall : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) → ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0 →
    (hknown : CallKnown b tb off x R M t σ program bl ⟨m, Kraken.label! cpuProveLabel⟩) → (hbuf : ∀ q, InRange b.buf b.cap q → m.dmem.get? q = b.m0.dmem.get? q) →
    (hback : BackFrom m f ∧ ∃ C : Callees (EntryTypes RunTrace Unit), proveBytes C x.prog x.input program program.decoded.witness x.rho = .ok bytes ∧
      CpuSharedRet (publishVocab tb off σ m m.dmem) C b.rt b.S (callMine b.S m) x program x.rho σ (callMem tb M t m.dmem) m f.data) →
    Eventually (step1 Host.exe) (fun st ↦ BackFrom b.m0 st ∧ SavedOff (LateByte b tb M t) b.m0 st.data ∧ st.data.df = false ∧
      (OutputWritten st.data.dmem b.outp bytes.length 0 ∧
        if b.cap < bytes.length then status st.data = 3 ∧ ∀ q, InRange b.buf b.cap q → st.data.dmem.get? q = b.m0.dmem.get? q
        else status st.data = 0 ∧ BytesAt st.data.dmem b.buf bytes) ∧
      (SameOutside b.m0.dmem st.data.dmem fun a ↦ (OutRegion b.outp b.buf b.cap 1 a ∨ b.Stack a ∨ LateByte b tb M t a) ∨ InRegions (startWrites tb) a) ∧
      ∃ σ M' t', LateKept b tb off M t σ M' t' st.data ∧ LaterCalls b tb off σ M' t' st.data) f

theorem WriteProveResult_eq [Host] : WriteProveResult = ProverX64V3Clmul.Shim.ProveJoin.WriteProveResult := rfl

theorem WriteProveResult_holds [Host] : WriteProveResult := ProverX64V3Clmul.Shim.ProveJoin.write_prove_result

#guard_axioms WriteProveResult_eq
#guard_axioms WriteProveResult_holds

end Deployment.C11.Target
