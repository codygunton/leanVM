module

public import ProverAsm.Contract.Prove.PublishCut
public import ProverAsm.Contract.Prove.RunPlaced
import ProverAsm.Heavy

/-!
# The published run at `prove_execution`'s entry

**`publish_to_execution`**: `cpu::prove`'s call on `start`'s program, where `execute_once`'s contract is for this call and one run `e` (`ExecuteOnceSharedIn`, `oneRun`), reaches
`prove_execution`'s entry (`AtExecution`) for that run in memory with `P` pages, at least the run's. It is `cpu_prove_shared_or`, as `cpu_prove_to_execution_of` uses it, with the
contract that `publish_run` takes. `publish_run` goes on to directives 23 and 69; it does not give the state at `prove_execution`'s entry.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowTablesLabel)
open ProverAsm.Model.End (HeapBlock EntryTypes)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverX64V3Clmul.Shim
open ProverAsm.Model.Orch (Execution Blocks Callees)

public section

section
variable [Host] {Block : Type} {rt : Runtime} {tb : BitVec 64} {off S Sc So : Nat} {σs σ0 : RtState} {ms m0 : MachineData} {H0 : BitVec 64 → Prop} {x : ProverAsm.Statement.Input}
  {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {ρ : Nat} {e : Execution (EntryTypes RunTrace Block)} {ks : Blocks}

/-- A `TABLES` that was built in `w` is built where it is kept. -/
theorem TablesKept.built {w d : DataMem} {σ : RtState} {H : BitVec 64 → Prop} (h : TablesKept w σ d H) (hb : TablesBuilt w) : TablesBuilt d :=
  (Moved.word fun i hi ↦ ((h hb).1 _ (.inl (by
    rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, ProverAsm.Runtime.add_ofNat_add]
    exact inRange_offset (by omega)))).2).trans hb

/-- **From `cpu::prove`'s call to `prove_execution`'s entry for the run `e`.** Else `cpu::prove` returns, or the run ends in `Stp`, where `execute_once`'s contract may end. -/
theorem publish_to_execution {k k' : Nat} {Stp : MachineState → Prop} (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code k)
    (hpw : Placed ProverX64V3Clmul.Execute.ExecuteExecuteWith.code k') (hpre : CpuProvePreGot shimRepr rt S σ0 x program bl ρ m0)
    (hsh : SharedCall shimRepr tb (tb + addrOf workerIdDtpoffLabel) off σs ms H0 S σ0 program bl m0) (hb : TablesBuilt m0.dmem)
    (hone : ExecuteOnceSharedIn Stp (publishVocab tb off σ0 m0 m0.dmem) (shimRepr.only (· = program)) (oneRun e ks) (pagedRepr Block) rt So x
      (fun p ↦ callMine S m0 p ∨ HeldMem σ0 H0 p) σ0 m0)
    (hmc : MemcpySpec Sc) (hfree : FreeSpec rt Sc) (hSo : So + 672 ≤ Sc) (hS : Sc + 1024 ≤ S) :
    Eventually (step1 Host.exe) (fun st ↦
      (∃ (C : Callees (EntryTypes RunTrace Block)) (P : Nat), e.mem.pages ≤ P ∧ (∀ p w i, C.executeWith p w i = (.ok (withPages e P), ks)) ∧
        AtExecution C (runRepr Block) rt tb (tb + addrOf workerIdDtpoffLabel) off σs ms H0 σ0 m0 S Sc x program bl ρ st ∧ TablesBuilt st.data.dmem) ∨
      (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ ∃ σ' H',
        CallPost rt S σ0 σ' (fun p ↦ InRange (reg m0 .rdi) 296 p ∨ HeldMem σ0 H0 p) (fun p ↦ False ∨ HeldMem σ0 H0 p) m0 st.data ∧ st.data.df = false ∧
        (readyVocab tb (tb + addrOf workerIdDtpoffLabel) off σs ms).Sh.At σ' st.data.dmem H') ∨ Stp st) ⟨m0, Kraken.label! cpuProveLabel⟩ := by
  obtain ⟨C0, hC0, hrun⟩ := callees_one e ks
  have hthr : ThreadsStep σs σ0 ms m0 := by
    obtain ⟨_, _, hv, -⟩ := vocab_iff.1 hsh.shared.1
    exact hv.thr
  have hat : (readyVocab tb (tb + addrOf workerIdDtpoffLabel) off σ0 m0).Sh.At σ0 m0.dmem H0 := by
    obtain ⟨M, t, hv, hH⟩ := vocab_iff.1 hsh.shared.1
    exact vocab_iff.2 ⟨M, t, { hv with thr := ThreadsStep.refl }, hH⟩
  have hV : ∀ {σ d H}, (publishVocab tb off σ0 m0 m0.dmem).Sh.At σ d H → (readyVocab tb (tb + addrOf workerIdDtpoffLabel) off σs ms).Sh.At σ d H :=
    fun h ↦ ready_since h.1 hthr
  have hpre' : CpuProvePreGot (shimRepr.only (· = program)) rt S σ0 x program bl ρ m0 := by
    obtain ⟨g1, g2, g3, g4⟩ := hpre
    exact ⟨g1, g2, ProverAsm.Model.End.programAt_only.2 ⟨g3, rfl⟩, g4⟩
  have hin : InputsOff (shimRepr.only (· = program)) H0 (fun _ ↦ False) S σ0 program bl m0 := by
    obtain ⟨g1, wbl, g2, g3⟩ := hsh.inputs
    exact ⟨g1, wbl, g2, g3⟩
  refine (cpu_prove_shared_or (Z := callMine S m0) (C := C0) (XR := pagedRepr Block) (V := publishVocab tb off σ0 m0 m0.dmem) (Stp := fun st ↦
      (∃ (C : Callees (EntryTypes RunTrace Block)) (P : Nat), e.mem.pages ≤ P ∧ (∀ p w i, C.executeWith p w i = (.ok (withPages e P), ks)) ∧
        AtExecution C (runRepr Block) rt tb (tb + addrOf workerIdDtpoffLabel) off σs ms H0 σ0 m0 S Sc x program bl ρ st ∧ TablesBuilt st.data.dmem) ∨ Stp st)
    hp hpre' ⟨tabled_start hat, hsh.shared.2⟩ hin hsh.hole (fun q hq ↦ hsh.live q (.inl hq)) (fun _ ↦ .inl) (fun _ ↦ .inr)
    (fun σ H p b m h ↦ (ProverX64V3Clmul.Shim.ExecuteWith.execute_with_spec hpw (hrun x) hone hSo σ H p b m h).mono fun _ h ↦ h.imp_right .inr)
    (fun hg σ e' ks' ebl kbl hr m h ↦ .done _ (.inr (.inl ?_))) hmc hfree hS).mono fun _ h ↦
      h.elim (fun ⟨a, b, σ', H', h1, h2, _, h4, _⟩ ↦ .inr (.inl ⟨a, b, σ', H', h1, h2, hV h4⟩)) (Or.imp_right .inr)
  obtain ⟨he, rfl⟩ := Prod.mk.inj ((hC0 _ _ _).symm.trans hr)
  obtain rfl := Except.ok.inj he
  obtain ⟨⟨⟨g1, g2, g3, g4⟩, g13⟩, h2, h3⟩ := h
  obtain ⟨r, H, ⟨⟨⟨f1, f2, f3, ⟨P, hP, f4⟩, f5⟩, f13⟩, f6⟩, hA⟩ := sharedEntry_of_seg (XR := pagedRepr Block) hV hsh.hole hg
    ⟨⟨g1, g2, (ProverAsm.Model.End.programAt_only.1 g3).1, g4⟩, g13⟩ h2
  obtain ⟨C, hC, -⟩ := callees_one (withPages e P) ks
  exact ⟨C, P, hP, hC, ⟨rfl, r, H, withPages e P, ks, ebl, kbl, hC _ _ _, ⟨⟨⟨f1, f2, f3, f4, f5⟩, f13⟩, f6⟩, h3⟩, hA.2.built hb⟩

end

end

#guard_axioms publish_to_execution

end ProverAsm.Contract.Prove.EntryImage
