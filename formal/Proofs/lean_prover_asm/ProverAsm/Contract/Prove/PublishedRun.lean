module

public import ProverAsm.Contract.Prove.PublishCut
public import ProverAsm.Contract.Prove.PublishToExecution
import ProverAsm.Contract.Prove.ReadyVocab
import ProverAsm.Heavy

/-!
# From `cpu::prove`'s entry through directive 23 to `prove_execution`'s entry

**`publish_to_call`**: `publish_run` and `publish_to_execution_of` as one run. At 23 `execute_with` has returned the run in `P` pages (`AtPublished`); from that state the same call comes to
`prove_execution`'s entry with the same run, the same `P` and the same blocks. A `TABLES` that was built at `cpu::prove`'s entry is in the shared memory at both places as it was (`TablesKept`).
-/

namespace ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Model.End.Repr (CallShape callRepr)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End (HeapBlock EntryTypes)
open ProverAsm.Model.Orch (Callees Execution Blocks)
open ProverX64V3Clmul.Shim (CpuProvePreGot cpuProveLabel)

public section

variable [Host] {Block : Type} {rt : Runtime} {tb : BitVec 64} {off S Sc So : Nat} {σs σ0 : RtState} {ms m0 : MachineData} {H0 : BitVec 64 → Prop} {x : ProverAsm.Statement.Input}
  {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {ρ : Nat} {e : Execution (EntryTypes RunTrace Block)} {ks : Blocks}

/-- **From `cpu::prove`'s entry to 23, and from there to `prove_execution`'s entry**, for the page counts that `N` allows. `hone` is `execute_once`'s contract in this call. -/
theorem publish_to_call [CallShape] {k k' : Nat} {N : Execution (EntryTypes RunTrace Block) → Nat → Prop} {Stp : MachineState → Prop} (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code k)
    (hpw : Placed ProverX64V3Clmul.Execute.ExecuteExecuteWith.code k') (h : PublishStart rt tb off S x program bl ρ σ0 H0 m0)
    (hsh : SharedCall callRepr tb (tb + addrOf workerIdDtpoffLabel) off σs ms H0 S σ0 program bl m0)
    (hone : ExecuteOnceSharedIn Stp (publishVocab tb off σ0 m0 m0.dmem) (callRepr.only (· = program)) (oneRun e ks) (pagedReprOf Block N) rt So x
      (fun p ↦ callMine S m0 p ∨ HeldMem σ0 H0 p) σ0 m0)
    (hmc : MemcpySpec Sc) (hSo : So + 672 ≤ Sc) (hS : Sc + 1024 ≤ S) :
    Eventually (step1 Host.exe) (fun st ↦ (∃ P ebl kbl σ H, N e P ∧ AtPublished k rt (publishVocab tb off σ0 m0 m0.dmem) bl (withPages e P) ks ebl kbl m0 σ H st ∧
        Eventually (step1 Host.exe) (fun st' ↦ ∃ mx σ1 H1, st' = ⟨mx, Kraken.label! proveExecutionLabel⟩ ∧ ExecutionArgs m0 mx ∧
          SharedEntry (runRepr Block) rt tb (tb + addrOf workerIdDtpoffLabel) off σs ms (fun p ↦ callMine S m0 p ∨ HeldMem σ0 H0 p) σ0 m0 Sc σ1 H1 x program bl (withPages e P) ks ebl kbl ρ mx ∧
          ProverX64V3Clmul.Shim.CpuProve.AtCall (fun d ↦ ∃ T, TopologyAt T d) m0 bl (ebl ++ kbl) mx ∧ BlocksAt (OwnBlocks σ0 H0) m0 Sc σ1 H1 (ebl ++ kbl) mx ∧
          TablesKept m0.dmem σ1 mx.dmem H1) st) ∨ Stp st)
      ⟨m0, Kraken.label! cpuProveLabel⟩ := by
  obtain ⟨C0, hC0, hrun⟩ := callees_one e ks
  have hthr : ThreadsStep σs σ0 ms m0 := by
    obtain ⟨_, _, hv, -⟩ := vocab_iff.1 hsh.shared.1
    exact hv.thr
  have hpre : CpuProvePreGot (callRepr.only (· = program)) rt S σ0 x program bl ρ m0 := by
    obtain ⟨g1, g2, g3, g4⟩ := h.pre
    exact ⟨g1, g2, ProverAsm.Model.End.programAt_only.2 ⟨g3, rfl⟩, g4⟩
  have hin : InputsOff (callRepr.only (· = program)) H0 (fun _ ↦ False) S σ0 program bl m0 := by
    obtain ⟨g1, wbl, g2, g3⟩ := h.inputs
    exact ⟨g1, wbl, g2, g3⟩
  refine (cpu_prove_shared_mid (Z := callMine S m0) (Stp := Stp) (XR := pagedReprOf Block N) (XR' := pageReprOf Block N) (V := publishVocab tb off σ0 m0 m0.dmem)
    (Stp' := fun P ebl kbl st' ↦ (∀ b ∈ bl, b ∉ ebl ++ kbl) → ∃ mx σ1 H1, st' = ⟨mx, Kraken.label! proveExecutionLabel⟩ ∧ ExecutionArgs m0 mx ∧
          SharedEntry (runRepr Block) rt tb (tb + addrOf workerIdDtpoffLabel) off σs ms (fun p ↦ callMine S m0 p ∨ HeldMem σ0 H0 p) σ0 m0 Sc σ1 H1 x program bl (withPages e P) ks ebl kbl ρ mx ∧
          ProverX64V3Clmul.Shim.CpuProve.AtCall (fun d ↦ ∃ T, TopologyAt T d) m0 bl (ebl ++ kbl) mx ∧ BlocksAt (OwnBlocks σ0 H0) m0 Sc σ1 H1 (ebl ++ kbl) mx ∧
          TablesKept m0.dmem σ1 mx.dmem H1)
    hp h.rate hpre ⟨tabled_start h.shared.1, h.shared.2⟩ hin hsh.hole (fun q hq ↦ hsh.live q (.inl hq)) (fun _ ↦ .inl) (fun _ ↦ .inr) (fun p ↦ hC0 p _ _)
    (fun ⟨P, hP⟩ ↦ ⟨P, hP⟩) (fun _ _ _ _ _ hl ↦ hl) (ProverX64V3Clmul.Shim.ExecuteWith.execute_with_spec hpw (hrun x) hone hSo)
    (fun P σ1 H1 ebl kbl mx g1 g2 g3 g4 g5 g6 g7 ↦ .done _ fun hnew ↦ ?_) hmc hS).mono fun st hst ↦ ?_
  · obtain ⟨⟨f1, f2, f3, ⟨-, f4⟩, f5⟩, f6⟩ := g1
    have hfr : ProverX64V3Clmul.Shim.CpuProve.frameSize = 1024 := rfl
    have hbyte : ∀ {q}, callMine S m0 q → HeapByte (fun p ↦ callMine S m0 p ∨ HeldMem σ0 H0 p) σ0 m0 q := fun hq ↦ .inr (.inr (.inr (.inl hq)))
    refine ⟨mx, σ1, H1, rfl, g6, ⟨⟨⟨f1, f2, (ProverAsm.Model.End.programAt_only.1 f3).1, f4, f5⟩, f6⟩,
      ⟨ready_since g2.1.1.1 hthr, g2.2⟩, g3, ⟨g4, fun q hq ↦ hbyte ?_⟩, fun q ⟨o, ho, hq⟩ ↦ .inl (hbyte ?_), g5⟩,
      ⟨g2.1.2, hnew, g6.rsp, g6.rdi, g6.rsi, g6.r8, g6.rdx, g6.rcx⟩, g7, g2.1.1.2⟩
    · rcases hq with hq | ⟨o, ho, hq⟩
      · exact .inl (ProverX64V3Clmul.Shim.CpuProve.scratchRet_callee h.pre.1 (by omega) g6.rsp hq)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl
        · exact .inr ⟨(reg m0 .rdi, 296), by simp, by rwa [g6.rdi] at hq⟩
        · exact .inl ((h.slot (by omega) (o := 88) (n := 296) (by decide)).2 q (by rwa [g6.rdx] at hq))
        · exact .inl ((h.slot (by omega) (o := 384) (n := 24) (by decide)).2 q (by rwa [g6.rcx] at hq))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · exact .inr ⟨(reg m0 .rsi, 216), by simp, by rwa [g6.rsi] at hq⟩
      · exact .inr ⟨(reg m0 .r8, 48), by simp, by rwa [g6.r8] at hq⟩
  · rcases hst with hst | ⟨P, ebl, kbl, g1, g2, g3⟩
    · exact .inr hst
    · obtain ⟨⟨σ1, H1, g4⟩, hP, hnew⟩ := h.published_of hS g1 g2
      exact .inl ⟨P, ebl, kbl, σ1, H1, hP, g4, g3.mono fun _ hx ↦ hx hnew⟩

end

#guard_axioms publish_to_call

end ProverAsm.Contract.Prove.EntryImage
