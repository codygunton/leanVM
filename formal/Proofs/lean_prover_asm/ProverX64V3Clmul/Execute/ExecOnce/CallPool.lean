module

public import ProverX64V3Clmul.Execute.ExecOnce.FaultProve
public import ProverAsm.Contract.Prove.Handoff.StartOnLeg
import ProverAsm.Contract.Prove.ReadyNames
import ProverAsm.Heavy

/-!
# The count of the threads and the pool from Prove's entry to the end of the build (x86-64)

- **`CallKnown.start_words`**: from Prove's entry to the build's start (118) a count that `TOPOLOGY` has and a pool that is set up stay, with the threads. `start` leaves them alone (`Restarted.words`); `execute_with`, the publication and `layout_of` keep them in the shared memory (`PoolStays`);
- **`CallKnown.pool`**: so a pool at the end of the build that is the one of the build's start (`PoolFrom`) is the one of Prove's entry.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Prover
open ProverAsm.Runtime ProverAsm.Model.End ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Model.Orch (Execution Blocks)
open ProverAsm.Model.End.Repr (CallShape)

public section

variable [CallShape] [Host] {Block : Type} {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R M M' : BitVec 64 → Prop} {tb cell : BitVec 64} {off ρ : Nat} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {σ0 σL σB σ' : RtState}
  {program program' : ProverAsm.Model.Shim.Program} {bl bl' ebl kbl : List HeapBlock} {m d m1 : MachineData} {e : Execution (EntryTypes RunTrace Block)} {ks : Blocks} {HL : BitVec 64 → Prop} {a : BuildArgs} {T : Nat} {pl wp : BitVec 64}

/-- **From Prove's entry to the build's start.** -/
theorem CallKnown.start_words (h : CallKnown b tb off x R M t σ0 program bl ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩)
    (S : EntryImage.AtBuildStart b.rt tb off (execStack b) program' bl' e ks ebl kbl ρ σ0 m σL d σB HL a m1) : WordsStay b.m0.dmem m1.dmem ∧ ThreadsStep b.σ₀ σB b.m0 { b.m0 with dmem := m1.dmem } := by
  obtain ⟨A, -, -, -, _, _, _, _, _, -, -, -, -, hw, -⟩ := h
  have hs : ((readyVocab tb (tb + addrOf workerIdDtpoffLabel) off σ0 m).tabled m.dmem).Sh.At σB m1.dmem HL := S.state.1
  obtain ⟨_, _, hv, -⟩ := vocab_iff.1 A.shared.shared.1
  obtain ⟨_, _, hv', -⟩ := vocab_iff.1 hs.1
  exact ⟨hw.trans hs.2.2.words, ThreadsStep.trans (m1 := { b.m0 with dmem := m.dmem }) hv.thr hv'.thr⟩

/-- **From Prove's entry**, for a pool that is the one of the build's start. -/
theorem CallKnown.pool (h : CallKnown b tb off x R M t σ0 program bl ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩)
    (S : EntryImage.AtBuildStart b.rt tb off (execStack b) program' bl' e ks ebl kbl ρ σ0 m σL d σB HL a m1) (hr : ReadyState b.σ₀ tb cell off M' b.m0.dmem) (hp : PoolFrom σB m1.dmem σ' T pl wp) : PoolFrom b.σ₀ b.m0.dmem σ' T pl wp :=
  have ⟨h1, h2⟩ := h.start_words S
  hp.before h1 h2 rfl hr

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.CallKnown.start_words
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.CallKnown.pool
