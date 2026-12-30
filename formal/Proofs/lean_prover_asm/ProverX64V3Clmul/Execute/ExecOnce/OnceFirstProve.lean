module

public import ProverX64V3Clmul.Execute.ExecOnce.OnceFirstArrival
public import ProverX64V3Clmul.Execute.ExecOnce.RowsTrace
import ProverAsm.Contract.Prove.StartedEnds
import ProverX64V3Clmul.Execute.ExecOnce.RestartOwned
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverX64V3Clmul.Shim.Drop.Prog.Spec
import ProverAsm.Heavy

/-!
# The first arrival at `execute_once` in one given execution of Prove (x86-64)

**`prove_first_once`**: `r` is one execution from Prove's entry, and at the place `i` it is at `start`'s return. Then it comes to Prove's return with an error of the input; or to `cpu::prove`'s call at a place `c`, and from there to `execute_with`'s call and to the first call of `execute_once`,
where `OwnOnce` holds. From `c` on each state before that call is at an instruction of `cpu::prove` or `execute_with`, and none is at `execute_once`'s first address (`FirstOnce`).

**Not said**: that no state before `c` is at that address; anything of the states after the arrival.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced)
open ProverAsm.Model.End (HeapBlock EntryTypes)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Orch (Callees)
open ProverX64V3Clmul.DispKit (Trace Trace.runs)
open ProverX64V3Clmul.Shim (cpuProveLabel)

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw So kp kw kn i : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {r : Nat → MachineState}

/-- **From `start`'s return to the first call of `execute_once`, in one given execution of Prove.** -/
theorem prove_first_once
    -- The placed code.
    (hl : ListPlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (hcw : Placed ExecuteExecuteWith.code kw) (hcn : Placed ExecuteExecuteOnce.code kn)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks.
    (B : ProveLibrary b.rt b.S Sw So tb cell off)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `r` is one execution from Prove's entry, and at `i` it is at `start`'s return.
    (hr : Trace r) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩) (hs : StartReturned shimRepr b tb x (r i)) :
    ∃ c, i ≤ c ∧ (ReturnK C₀ b tb x (r c) ∨ ∃ w n program bl σ0 m0, r c = ⟨m0, Kraken.label! cpuProveLabel⟩ ∧ FirstOnce r kp kw c w n ∧ (r n).pc = Kraken.label! executeOnceLabel ∧
      OwnOnce b tb off So (callMem tb M t) x program bl σ0 m0 bl true (r n).data) := by
  obtain ⟨-, -, c3⟩ := execCode_of_listPlaced hl
  have b1 := B.build
  have b2 := B.once
  have hlib' := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S by omega)
  have hlib0 := contracts_up B.contracts.1 (Nat.le_refl _)
  obtain ⟨kd, hkd⟩ := isa_placed hl 31 rfl
  obtain ⟨kh, hkh⟩ := isa_placed hl 19 rfl
  obtain rfl := I.cellEq
  -- `start` returns the witness in blocks that `owned` names
  obtain ⟨c, hic, h⟩ := (started_to_ends (C := C₀) (G := fun PR l ↦ ∃ Lw : List HeapBlock, PR = owned Lw ∧ ∀ c ∈ Lw, c ∈ l) I.hyp (ObjectsAt.extra hxo) I.image I.hole I.ready I.safe I.mapped rfl
    I.inputHole I.apart hp I.keys I.inputMapped (fun _ _ _ _ h ha ↦ by
      obtain ⟨Lw, h1, h2⟩ := startPost_owned h ha
      exact ⟨owned Lw, fun rt hf ↦ ProverX64V3Clmul.Shim.Drop.Prog.programDrop_spec (S := b.S) _ hkd hkh B.df hf (by omega), ⟨Lw, rfl, h1⟩, h2⟩) I.live hlib'.2.2.2.2.2.2.2.2.1 hlib0.2.2.2.2.2.2.2.2.1 hs).along_trace hr rfl
  refine ⟨c, hic, ?_⟩
  rcases h with ⟨hpc, _, σ0, program, bl, ⟨Lw, rfl, hLw⟩, a1, a2, a3, a4, -, -, a7, a8, -⟩ | h
  swap
  · exact .inl h.1
  obtain ⟨m0, hc⟩ : ∃ m0, r c = ⟨m0, Kraken.label! cpuProveLabel⟩ := ⟨(r c).data, by rw [← hpc]⟩
  rw [hc] at a2 a3 a4 a7 a8
  have a3' : SharedCall shimRepr tb (tb + addrOf workerIdDtpoffLabel) off b.σ₀ b.m0 (callMem tb M t m0.dmem) b.S σ0 program bl m0 := { a3 with inputs := inputsOff_owned a3.inputs }
  have hst : PublishStart b.rt tb off b.S x program bl x.rho σ0 (callMem tb M t m0.dmem) m0 := publish_start (cpuPre_owned a2) a3' a7 hρ L.path
  obtain ⟨w, n, hF, -, hO, hpre⟩ := first_once_of (V := publishVocab tb off σ0 m0 m0.dmem) (Z := callMine b.S m0) (Sc := b.S - 1024) (So := So) hcp hcw hcn hρ a2 ⟨tabled_start hst.shared.1, hst.shared.2⟩ a3.inputs a3.hole
    (fun q hq ↦ a3.live q (.inl hq)) (fun _ ↦ .inl) (fun _ ↦ .inr) (by omega) (by omega) hr hc
  obtain ⟨p1, p2⟩ := hpre.own hLw
  refine .inr ⟨w, n, program, bl, σ0, m0, hc, hF, hO.pc, a1, a3', ?_, hst, ExecLoaded.at_call_of hxo I.ready.table hMx a8 a3 hlk c3, a4.2, p1, p2, ?_⟩
  · rw [← h0, ← hc]
    exact hr.runs (Nat.zero_le c)
  · rw [← hc, ← hO.pc]
    exact hr.runs (Nat.le_of_lt (Nat.lt_trans hF.lt_with hF.lt_once))

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_first_once
