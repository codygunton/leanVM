import ProverX64V3Clmul.Execute.ExecOnce.PublicationEnds
import ProverX64V3Clmul.Execute.ExecOnce.CallRet
import ProverX64V3Clmul.Shim.Drop.Prog.Spec
import ProverAsm.Contract.Prove.Handoff.FromProve
import ProverAsm.Heavy

/-!
# C11.04: Prove's own code after `cpu::prove` returned a proof, to its return (x86-64)

`leanvm_prover_prove` writes the proof's length, compares it with the buffer's capacity, copies the bytes with `memcpy`, and gives back the proof, the witness and the program. This is the part of
Prove's join that `SuccessReturns` (`Shim/ExecuteJoin/Texts.lean`) is of Execute's.

- **`WriteProveResult`**: the text, for each host with the pinned code, each legal call and each proof.
- **`write_prove_result`**: its proof.
- **`partial_copy_refused`**, **`wrong_length_refused`**, **`wrong_status_refused`**: three wrong returns that `ProofWritten` does not allow.

**The proof is any list of bytes.** That it is the statement's proof of the input is no part of this (C11.09). **No end but the return**: after `cpu::prove` the code calls only `free`, `memcpy` and the drop of the program.

**Not here**: that `cpu::prove` returns with a proof and with `ProofBack`; that the state at its call is `CallKnown` with the buffer as at the entry (`hbuf`), for which Prove's join has to follow `start`; and the returns with an error
(`prove_late_return`, `prove_fault_return`).
-/

namespace ProverX64V3Clmul.Shim.ProveJoin

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement LeanVM.Prover
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced)
open ProverAsm.Model.End (HeapBlock EntryTypes proveBytes)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverX64V3Clmul.DispKit (BackFrom)
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Shim.StartK (startWrites)

@[expose] public section

/-- **`cpu::prove`, called at `m`, has returned the proof `bytes`** in the state `f`: the slot at RDI has the bytes' `Vec`, in a block of its own, and the process is as a call that dispatches leaves it (`CpuSharedRet`).
`C`: a model of the callees whose proof the bytes are. -/
def ProofBack [Host] (b : Ctx) (tb : BitVec 64) (off : Nat) (M : BitVec 64 → Prop) (t : Option GPowHdr) (x : Input) (σ : RtState) (program : ProverAsm.Model.Shim.Program) (m : MachineData)
    (bytes : List UInt8) (f : MachineState) : Prop :=
  BackFrom m f ∧ ∃ C : Callees (EntryTypes RunTrace Unit), proveBytes C x.prog x.input program program.decoded.witness x.rho = .ok bytes ∧
    CpuSharedRet (publishVocab tb off σ m m.dmem) C b.rt b.S (callMine b.S m) x program x.rho σ (callMem tb M t m.dmem) m f.data

/-- **What Prove writes for the proof `bytes`**: its length, and status 0 and the bytes; or, if the buffer is too small, its length and status 3, and the buffer is as at the entry. -/
def ProofWritten (b : Ctx) (bytes : List UInt8) (d : MachineData) : Prop :=
  OutputWritten d.dmem b.outp bytes.length 0 ∧
    if b.cap < bytes.length then status d = 3 ∧ ∀ q, InRange b.buf b.cap q → d.dmem.get? q = b.m0.dmem.get? q
    else status d = 0 ∧ BytesAt d.dmem b.buf bytes

/-- **Prove's return with the proof `bytes`**, in the state `st`:

- `back`, `saved`, `df`: the return address, RSP, the caller's registers and the direction flag;
- `written`: the output and its buffer;
- `frame`: what else can have changed is the stack, the runtime's memory, memory that was not mapped, the memory that the calls share, and the statics that `start` writes;
- `kept`: the process is in the state that a later call needs, the caller's blocks are kept, and a later call is legal. -/
structure ProofReturned [Host] (b : Ctx) (tb : BitVec 64) (off : Nat) (M : BitVec 64 → Prop) (t : Option GPowHdr) (bytes : List UInt8) (st : MachineState) : Prop where
  back : BackFrom b.m0 st
  saved : SavedOff (LateByte b tb M t) b.m0 st.data
  df : st.data.df = false
  written : ProofWritten b bytes st.data
  frame : SameOutside b.m0.dmem st.data.dmem fun a ↦ (OutRegion b.outp b.buf b.cap 1 a ∨ b.Stack a ∨ LateByte b tb M t a) ∨ InRegions (startWrites tb) a
  kept : ∃ σ M' t', LateKept b tb off M t σ M' t' st.data ∧ LaterCalls b tb off σ M' t' st.data

/-- **C11.04: from `cpu::prove`'s return with a proof to Prove's return.**

`b` is a legal call of Prove on the input `x`, first or later (`hcall`), on a host with the pinned code and the linked file, whose library has its contracts at the stacks given (`hlib`). `hknown`: the state `m` at `cpu::prove`'s call. `hbuf`: nobody has written the output's buffer so far.
`hback`: `cpu::prove` has returned `bytes`, in the state `f`. -/
def WriteProveResult [Host] : Prop :=
  ∀ (b : Ctx) (x : Input) (R M : BitVec 64 → Prop) (tb : BitVec 64) (off Sw So : Nat) (t : Option GPowHdr) (σ : RtState) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m : MachineData)
    (bytes : List UInt8) (f : MachineState),
    ListPlaced → Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k → BuildRunLink →
    (hlib : ProveLibraryDf b.rt b.S Sw So tb (tb + addrOf workerIdDtpoffLabel) off) →
    (hcall : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) → ExecOnlyAt b.σ₀ tb (frameSize + b.S) 1 R b.buf b.cap b.m0 →
    (hknown : CallKnown b tb off x R M t σ program bl ⟨m, Kraken.label! cpuProveLabel⟩) → (hbuf : ∀ q, InRange b.buf b.cap q → m.dmem.get? q = b.m0.dmem.get? q) →
    (hback : ProofBack b tb off M t x σ program m bytes f) →
    Eventually (step1 Host.exe) (ProofReturned b tb off M t bytes) f

end

public section

/-! ## Wrong returns -/

section
variable {b : Ctx} {bytes : List UInt8} {d : MachineData}

/-- **A part of the proof in a buffer that is too small** is refused, as is any other write there. -/
theorem partial_copy_refused {q : BitVec 64} (h : b.cap < bytes.length) (hq : InRange b.buf b.cap q) (hw : d.dmem.get? q ≠ b.m0.dmem.get? q) : ¬ ProofWritten b bytes d := fun ⟨_, h2⟩ ↦ by
  rw [ite_eq_left h] at h2
  exact hw (h2.2 q hq)

/-- **Another length** is refused, also where the buffer is too small. -/
theorem wrong_length_refused {n F : Nat} (h : OutputWritten d.dmem b.outp n F) (hn : n ≠ bytes.length) : ¬ ProofWritten b bytes d := fun ⟨h1, _⟩ ↦ by
  have e := (ProverX64V3Clmul.KeccakGkr.Prove.wordAt_of_natAt h.1).2.symm.trans (ProverX64V3Clmul.KeccakGkr.Prove.wordAt_of_natAt h1.1).2
  exact hn e

/-- **Status 0 where the proof does not fit** is refused. -/
theorem wrong_status_refused (h : b.cap < bytes.length) (hs : status d = 0) : ¬ ProofWritten b bytes d := fun ⟨_, h2⟩ ↦ by
  rw [ite_eq_left h, hs] at h2
  cases h2.1

end

/-! ## The proof -/

/-- What the model writes for a proof is `ProofWritten`. -/
private theorem written_of [Host] {b : Ctx} {x : Input} {C : Callees (EntryTypes RunTrace Unit)} {r : Run} {bytes : List UInt8} {d : MachineData} (hrate : x.rho < 2 ^ 32) (hbuf : ¬ (b.cap ≠ 0 ∧ b.buf.toNat = 0))
    (hres : proveBytes C x.prog x.input r.program r.program.decoded.witness x.rho = .ok bytes) (hr : Reported (r.W C b x) b.outp d) (hp : ∀ bs, (r.W C b x).bytes = some bs → BytesAt d.dmem b.buf bs)
    (hs : b.cap < bytes.length → ∀ q, InRange b.buf b.cap q → d.dmem.get? q = b.m0.dmem.get? q) : ProofWritten b bytes d := by
  have hW : r.W C b x = if b.cap < bytes.length then ⟨ProverAsm.Model.Shim.statusBufferTooSmall, bytes.length, 0, none⟩ else ⟨ProverAsm.Model.Shim.statusOk, bytes.length, 0, some bytes⟩ := by
    rw [Run.W_eq hrate, show r.cpu C x = .ok bytes from hres]
    unfold ProverAsm.Model.Shim.proveWrites
    simp only [hbuf, ↓reduceIte]
  by_cases h : b.cap < bytes.length
  · rw [ite_eq_left h] at hW
    rw [hW] at hr
    exact ⟨hr.2, by rw [ite_eq_left h]; exact ⟨hr.1, hs h⟩⟩
  · rw [ite_eq_right h] at hW
    rw [hW] at hr
    exact ⟨hr.2, by rw [ite_eq_right h]; exact ⟨hr.1, hp bytes (by rw [hW])⟩⟩

/-- **`WriteProveResult`.** -/
theorem write_prove_result [Host] : WriteProveResult := by
  intro b x R M tb off Sw So t σ program bl m bytes f hl hp L B I hxo K hbuf ⟨⟨f1, f2⟩, C, hres, hf⟩
  have b1 := B.build
  have hlib' := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S by omega)
  have hlib0 := contracts_up B.contracts.1 (Nat.le_refl _)
  obtain ⟨kd, hkd⟩ := isa_placed hl 31 rfl
  obtain ⟨kh, hkh⟩ := isa_placed hl 19 rfl
  obtain ⟨A, a7, hld, a9, σ', m1', m0', L', d', Z, hM, hup, hnew, hfr⟩ := K
  refine (return_from_ret_kept (Q := fun _ ↦ True) I hxo L.path hp hlib'.2.2.2.2.2.2.2.2.1 hlib0.2.2.2.2.2.2.2.2.1
    (fun rt hf ↦ ProverX64V3Clmul.Shim.Drop.Prog.programDrop_spec (S := b.S) ProverAsm.Model.End.Repr.shimRepr hkd hkh hf (by omega)) hlib'.1
    Z hM hup hnew hfr A ⟨tabled_start (vocab_restart A.shared.shared.1), A.shared.shared.2⟩ hld a9 (fun h ↦ ⟨h, trivial⟩) ⟨f1, f2, hf⟩).mono ?_
  rintro st ⟨⟨h1, h2, h3, h4, -, h6⟩, ⟨hrate, hb, r, rfl, hr, hw⟩, ⟨_, _, _, k⟩, -, hs⟩
  exact ⟨⟨h1, h2⟩, h3, h4, written_of hrate hb hres hr hw (hs hbuf bytes hres), h6, _, _, _, k, k.kept.laterCalls I hxo k.rt.2.1 k.rt.2.2⟩

end

end ProverX64V3Clmul.Shim.ProveJoin

#guard_axioms ProverX64V3Clmul.Shim.ProveJoin.write_prove_result
