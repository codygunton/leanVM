module

public import ProverX64V3Clmul.Execute.ExecOnce.FaultProve
public import ProverX64V3Clmul.Execute.ExecOnce.WitnessBlocks
import ProverAsm.Contract.Prove.Handoff.LateUnwritten
import ProverAsm.Contract.Prove.StartedEnds
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverX64V3Clmul.Shim.Drop.Prog.Spec
import ProverAsm.Heavy

/-!
# More of `cpu::prove`'s call in a call of Prove (x86-64)

- `CallKnown.ret`: its return address is directive 75 of Prove;
- `call_of_started_built`: `call_of_started`, with `TABLES` built at the call;
- **`call_of_started_owned`**: and with Prove as an owner of the blocks that the witness's elements name (`CallerOwn`), as `start` made them (`startPost_owned`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced)
open ProverAsm.Model.End (EntryTypes HeapBlock)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Orch (Callees)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Runtime (AllocAbort)

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw : Nat}
  {M : BitVec 64 → Prop} {t : Option GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}

/-- **`cpu::prove`'s call returns to directive 75 of Prove.** -/
theorem CallKnown.ret {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List ProverAsm.Model.End.HeapBlock} {st : MachineState} (h : CallKnown b tb off x R M t σ program bl st) :
    retOf st.data = Host.addrOf (b.k + 75) := by
  obtain ⟨-, -, -, -, _, _, _, _, _, -, -, -, -, -, hfr⟩ := h
  obtain ⟨_, _, _, -, -, -, -, -, -, -, -, -, hs, -, -⟩ := hfr
  exact hs.2

omit [Host] in
/-- `start`'s postcondition for `owned L` is one for `shimRepr`. -/
theorem startPost_shim {outp res : BitVec 64} {σ1 σ' : RtState} {m1 : MachineData} {d : DataMem} {L : List HeapBlock} (h : ProverAsm.Model.End.StartPost (owned L) x outp res σ1 m1 σ' d) : ProverAsm.Model.End.StartPost shimRepr x outp res σ1 m1 σ' d := by
  obtain ⟨A, pI, pH, pA, pNB, pNL, pS, pE, pV, o, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, h7⟩ := h
  refine ⟨A, pI, pH, pA, pNB, pNL, pS, pE, pV, o, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, ?_⟩
  rcases hs : ProverAsm.Model.Shim.start (ProverAsm.Model.Shim.Header.ofInput x A pI pH pA pNB pNL pS pE pV) (ProverAsm.Model.Shim.Contents.ofAreas A) o with s | ⟨q, o'⟩
  · simp only [hs] at h7 ⊢
    exact h7
  · simp only [hs] at h7 ⊢
    obtain ⟨e1, p', bl, e2, e3, e4, e5⟩ := h7
    exact ⟨e1, p', bl, e2, e3, ⟨e4.1, e4.2.1, e4.2.2.1, fun i hi ↦ (e4.2.2.2 i hi).1⟩, e5⟩

/-- The restarted entry and Prove's frame for `owned L` are those for `shimRepr`. -/
theorem _root_.ProverAsm.Contract.Prove.CallRestart.shim {L : List HeapBlock} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {st : MachineState} (h : CallRestart (owned L) b tb cell off x R M t σ program bl st) :
    CallRestart shimRepr b tb cell off x R M t σ program bl st := by
  obtain ⟨σ', m1, m, L', d, Z, hM, hup, hnew, hws, r, g, s, h1, h2, ok, h⟩ := h
  exact ⟨σ', m1, m, L', d, { Z with post := fun σ1 m2 h ↦ startPost_shim (Z.post σ1 m2 h) }, hM, hup, hnew, hws, r, g, s, h1, h2,
    { ok with prog := ok.prog, witness := ⟨ok.witness.1, ok.witness.2.1, ok.witness.2.2.1, fun i hi ↦ (ok.witness.2.2.2 i hi).1⟩ }, h⟩

/-- **From `start`'s return `r` to `cpu::prove`'s call** (`CallKnown`), with `TABLES` built there, where Prove owns the blocks that the witness's elements name (`CallerOwn`); or to a return before it. The output's buffer is as at the entry (`SameBuf`). No premise is on `start`. -/
theorem call_of_started_kept {So : Nat} (hl : ListPlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hlk : ExecLink)
    (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (B : ProveLibraryDf b.rt b.S Sw So tb cell off)
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q)
    {r : MachineState} (hr : StartReturned shimRepr b tb x r) :
    Eventually (step1 Host.exe) (fun st ↦ (EarlyBack C₀ b tb off M x st ∨ AllocAbort st) ∨ st.pc = Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel ∧ ∃ σ program bl, CallKnown b tb off x R M t σ program bl st ∧ TablesBuilt st.data.dmem ∧ ∃ Lw, CallerOwn b.rt b.S σ (callMem tb M t st.data.dmem) x program bl x.rho st.data Lw ∧ b.SameBuf b.m0 st.data) r := by
  obtain ⟨-, -, c3⟩ := execCode_of_listPlaced hl
  have b1 := B.build
  have b2 := B.once
  have hlib' := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S by omega)
  have hlib0 := contracts_up B.contracts.1 (Nat.le_refl _)
  obtain ⟨kd, hkd⟩ := isa_placed hl 31 rfl
  obtain ⟨kh, hkh⟩ := isa_placed hl 19 rfl
  refine (started_to_ends (C := C₀) (G := fun PR' l ↦ ∃ Lw : List HeapBlock, PR' = owned Lw ∧ ∀ c ∈ Lw, c ∈ l) I.hyp (ObjectsAt.extra hxo) I.image I.hole I.ready I.safe I.mapped rfl I.inputHole I.apart hp I.keys I.inputMapped
    (fun _ _ _ _ h ha ↦ by
      obtain ⟨Lw, h1, h2⟩ := startPost_owned h ha
      exact ⟨owned Lw, fun rt hf ↦ ProverX64V3Clmul.Shim.Drop.Prog.programDrop_spec (S := b.S) _ hkd hkh hf (by omega), ⟨Lw, rfl, h1⟩, h2⟩) I.live hlib'.2.2.2.2.2.2.2.2.1
    hlib0.2.2.2.2.2.2.2.2.1 hr).mono fun st h ↦ ?_
  rcases h with ⟨hpc, _, σ, program, bl, ⟨Lw, rfl, hLw⟩, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, hsb⟩ | ⟨h1, σ, t', hk⟩
  · have a3' : SharedCall shimRepr tb (tb + addrOf workerIdDtpoffLabel) off b.σ₀ b.m0 (callMem tb M t st.data.dmem) b.S σ program bl st.data := { a3 with inputs := inputsOff_owned a3.inputs }
    exact .inr ⟨hpc, σ, program, bl, ⟨⟨a1, cpuPre_owned a2, a3', callerPlaces_of I.hyp.toEntryBase a6 a5⟩, a7, ExecLoaded.at_call_of hxo I.ready.table hMx a8 a3' hlk c3, a9, a10.shim⟩, a4.2, Lw, ⟨a2, a3.inputs, hLw⟩, hsb⟩
  · have hK := hk.state I hxo hMx
    exact .inl (.inl ⟨h1, σ, t', ⟨hk.inv, hk.live, hk.got⟩, hk.fresh, hK, hk.blocks, hK.laterCalls I hxo hk.live hk.got⟩)

/-- **`call_of_started_kept` without the output's buffer.** -/
theorem call_of_started_owned {So : Nat} (hl : ListPlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hlk : ExecLink)
    (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (B : ProveLibraryDf b.rt b.S Sw So tb cell off)
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q)
    {r : MachineState} (hr : StartReturned shimRepr b tb x r) :
    Eventually (step1 Host.exe) (fun st ↦ (EarlyBack C₀ b tb off M x st ∨ AllocAbort st) ∨ st.pc = Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel ∧ ∃ σ program bl, CallKnown b tb off x R M t σ program bl st ∧ TablesBuilt st.data.dmem ∧ ∃ Lw, CallerOwn b.rt b.S σ (callMem tb M t st.data.dmem) x program bl x.rho st.data Lw) r :=
  (call_of_started_kept hl hp hlk hxo B I hMx hr).mono fun _ h ↦ h.imp_right fun ⟨a1, σ, program, bl, a2, a3, Lw, a4, _⟩ ↦ ⟨a1, σ, program, bl, a2, a3, Lw, a4⟩

/-- **From `start`'s return `r` to `cpu::prove`'s call** (`CallKnown`), with `TABLES` built there; or to a return before it. No premise is on `start`. -/
theorem call_of_started_built {So : Nat} (hl : ListPlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hlk : ExecLink)
    (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (B : ProveLibraryDf b.rt b.S Sw So tb cell off)
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q)
    {r : MachineState} (hr : StartReturned shimRepr b tb x r) :
    Eventually (step1 Host.exe) (fun st ↦ (EarlyBack C₀ b tb off M x st ∨ AllocAbort st) ∨ st.pc = Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel ∧ ∃ σ program bl, CallKnown b tb off x R M t σ program bl st ∧ TablesBuilt st.data.dmem) r :=
  (call_of_started_owned hl hp hlk hxo B I hMx hr).mono fun _ h ↦ h.imp_right fun ⟨a1, σ, program, bl, a2, a3, _⟩ ↦ ⟨a1, σ, program, bl, a2, a3⟩

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.call_of_started_owned
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.call_of_started_built
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.CallKnown.ret
