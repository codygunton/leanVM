module

public import ProverX64V3Clmul.Execute.ExecOnce.FaultProve
import ProverAsm.Contract.Prove.Handoff.LateUnwritten
import ProverAsm.Contract.Prove.StartedEnds
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverX64V3Clmul.Shim.Drop.Prog.Spec
import ProverAsm.Heavy

/-!
# More of `cpu::prove`'s call in a call of Prove (x86-64)

- `CallKnown.ret`: its return address is directive 75 of Prove;
- `call_of_started_built`: `call_of_started`, with `TABLES` built at the call.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape)
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced)
open ProverAsm.Model.End (EntryTypes)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Orch (Callees)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Runtime (AllocAbort)

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw : Nat}
  {M : BitVec 64 → Prop} {t : Option GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}

/-- **`cpu::prove`'s call returns to directive 75 of Prove.** -/
theorem CallKnown.ret [CallShape] {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List ProverAsm.Model.End.HeapBlock} {st : MachineState} (h : CallKnown b tb off x R M t σ program bl st) :
    retOf st.data = Host.addrOf (b.k + 75) := by
  obtain ⟨-, -, -, -, _, _, _, _, _, -, -, -, -, hfr⟩ := h
  obtain ⟨_, _, _, -, -, -, -, -, -, -, -, -, hs, -, -⟩ := hfr
  exact hs.2

/-- **From `start`'s return `r` to `cpu::prove`'s call** (`CallKnown`), with `TABLES` built there; or to a return before it. No premise is on `start`. -/
theorem call_of_started_built {So : Nat} (hl : ListPlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hlk : ExecLink)
    (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (B : ProveLibrary b.rt b.S Sw So tb cell off)
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q)
    {r : MachineState} (hr : StartReturned shimRepr b tb x r) :
    Eventually (step1 Host.exe) (fun st ↦ (EarlyBack C₀ b tb off M x st ∨ AllocAbort st) ∨ st.pc = Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel ∧ ∃ σ program bl, CallKnown b tb off x R M t σ program bl st ∧ TablesBuilt st.data.dmem) r := by
  obtain ⟨-, -, c3⟩ := execCode_of_listPlaced hl
  have b1 := B.build
  have b2 := B.once
  have hlib' := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S by omega)
  have hlib0 := contracts_up B.contracts.1 (Nat.le_refl _)
  obtain ⟨kd, hkd⟩ := isa_placed hl 31 rfl
  obtain ⟨kh, hkh⟩ := isa_placed hl 19 rfl
  refine (started_to_ends (C := C₀) (G := fun PR' _ ↦ PR' = shimRepr) I.hyp (ObjectsAt.extra hxo) I.image I.hole I.ready I.safe I.mapped rfl I.inputHole I.apart hp I.keys I.inputMapped
    (fun _ _ _ _ _ _ ↦ ⟨shimRepr, fun rt hf ↦ ProverX64V3Clmul.Shim.Drop.Prog.programDrop_spec (S := b.S) _ hkd hkh B.df hf (by omega), rfl, fun _ _ h ↦ h⟩) I.live hlib'.2.2.2.2.2.2.2.2.1
    hlib0.2.2.2.2.2.2.2.2.1 hr).mono fun st h ↦ ?_
  rcases h with ⟨hpc, PR', σ, program, bl, rfl, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ | ⟨h1, σ, t', hk⟩
  · exact .inr ⟨hpc, σ, program, bl, ⟨⟨a1, a2, a3, callerPlaces_of I.hyp.toEntryBase a6 a5⟩, a7, ExecLoaded.at_call_of hxo I.ready.table hMx a8 a3 hlk c3, a9, a10⟩, a4.2⟩
  · have hK := hk.state I hxo hMx
    exact .inl (.inl ⟨h1, σ, t', ⟨hk.inv, hk.live, hk.got⟩, hk.fresh, hK, hk.blocks, hK.laterCalls I hxo hk.live hk.got⟩)

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.call_of_started_built
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.CallKnown.ret
