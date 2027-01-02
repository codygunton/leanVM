import ProverX64V3Clmul.Runtime.Witness.Joint.CommitPost
import ProverX64V3Clmul.Runtime.Witness.Joint.MlePar
import ProverAsm.Commit.X64.Ood.Entry.Producer
import ProverAsm.Transcript.X64Tier.AddRoot.Placed

/-!
# C1.07 on the joint host: from the commitment's end to `ood_sample`'s

`ood_entry` and `entry_ood` start at 3673, where `commit_keeping` has returned. Their premises speak of two states: the
one at the commitment's start (`CommitPre`, `OodEntry`) and the one at its end (`CommitPost`, the direction flag clear).
On `hostS`, with two threads, 65536 bytes of stack and 64 bytes for the runtime:

- the start is `TwoState.mC`, the end is `TwoState.mPost` (`commit_post_two`);
- `add_root`'s contract holds for 144 bytes of stack (`add_root_spec_placed`);
- the premises for `ood_sample`'s callees are those of `MlePremises`.

Both states are built. `mPost` is not shown to be the state in which a run from `mC` ends: that run calls `transform`,
which can stop at an allocation in a claim, by the contract of `drain`.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Witness
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.PlaceCells
open ProverAsm.Witness.Place.All ProverAsm.Witness.Place.Stand
open ProverAsm.Statement.Commit.X64 ProverAsm.Commit.X64.Ood.Entry
open ProverAsm.Statement.TranscriptTier (AddRootSpec addRootStack)
open ProverAsm.Witness.TwoState (sT mC mPost spongeZ)

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

/-- `add_root`'s contract on the host. -/
theorem addRoot_joint : AddRootSpec (wrt 64) 144 := by
  obtain ⟨_, ha⟩ := placedS_Transcript_ProverStateAddRoot
  obtain ⟨_, hx⟩ := placedS_Transcript_FiatShamirStateDuplex
  obtain ⟨_, hg⟩ := placedS_Runtime_ReserveFiatShamir
  obtain ⟨_, hh⟩ := placedS_Runtime_FinishGrowFiatShamir
  obtain ⟨_, _, _, _, _, _, _, _, _, h⟩ := mle_premises
  exact ProverAsm.Transcript.X64Tier.AddRoot.add_root_spec_placed ha hx hg hh h.malloc h.realloc (by decide)

/-- `add_root`'s contract on the host, whose stop for a short proof is a failed allocation. -/
theorem addRootStop_joint : ∀ σ sponge proof openings h root, SpecOrAllocIf (proof.length < 2 ^ 61)
    (Kraken.label! ProverAsm.Statement.TranscriptTier.addRootSym)
    (ProverAsm.Statement.TranscriptTier.AddRootPre (wrt 64) 144 σ sponge proof openings h root)
    (ProverAsm.Statement.TranscriptTier.AddRootPost (wrt 64) 144 σ sponge proof openings h root) := by
  obtain ⟨_, ha⟩ := placedS_Transcript_ProverStateAddRoot
  obtain ⟨_, hx⟩ := placedS_Transcript_FiatShamirStateDuplex
  obtain ⟨_, hg⟩ := placedS_Runtime_ReserveFiatShamir
  obtain ⟨_, hh⟩ := placedS_Runtime_FinishGrowFiatShamir
  obtain ⟨_, _, _, _, _, _, _, _, _, h⟩ := mle_premises
  exact ProverAsm.Transcript.X64Tier.AddRoot.add_root_stop_placed ha hx hg hh h.malloc h.realloc (by decide)

/-- **The premises on the two states.** -/
structure EntryPremises (S : Nat) (m0 m1 : MachineData) : Prop where
  pre : CommitPre (wrt 64) S sT 2 LibcWitness.Two.pE LibcWitness.Two.wE WarmProve.cellW scJ proveCommitLoc (Commit.zs 1024) m0
  entry : OodEntry S sT 2 LibcWitness.Two.pE LibcWitness.Two.wE WarmProve.cellW scJ (Commit.zs 1024) spongeZ [] ⟨0, 0⟩ 0 m0
  post : CommitPost (wrt 64) S sT 2 LibcWitness.Two.pE LibcWitness.Two.wE WarmProve.cellW scJ proveCommitLoc (Commit.zs 1024) m0 m1
  df : m1.df = false

theorem entry_premises : ∃ m0 m1, EntryPremises 65536 m0 m1 := by
  obtain ⟨_⟩ := WarmProve.end_exists
  exact ⟨mC slotOf (startOf cellsAt), mPost slotOf (startOf cellsAt), TwoState.commit_pre_two factsS threadsS (Nat.le_refl _),
    TwoState.ood_entry_two factsS threadsS (Nat.le_refl _), TwoState.commit_post_two factsS threadsS (Nat.le_refl _), rfl⟩

/-- **C1.07 (entry) on the joint host** (`ood_entry`): from the end of the commitment, `add_root` leads to `ood_sample`'s
start with `OodPre`, or the run stops. -/
theorem c107_entry_joint : ∃ (k : Nat) (m0 m1 : MachineData), Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k ∧
    AddRootSpec (wrt 64) 144 ∧ addRootStack 144 + 8 ≤ 65536 ∧ EntryPremises 65536 m0 m1 ∧
    Eventually (step1 Host.exe) (fun s => (s.pc = Host.addrOf (k + 3677) ∧
      AtOod (wrt 64) 65536 2 LibcWitness.Two.pE LibcWitness.Two.wE WarmProve.cellW scJ (Commit.zs 1024) spongeZ [] m0 s.data) ∨ AtStop s)
      ⟨m1, Host.addrOf (k + 3673)⟩ := by
  obtain ⟨k, hk⟩ := placedS_Prove_CpuProveExecution
  obtain ⟨m0, m1, P⟩ := entry_premises
  exact ⟨k, m0, m1, hk, addRoot_joint, by decide, P, ood_entry hk addRoot_joint (by decide) P.pre P.entry P.post P.df⟩

/-- **C1.07 on the joint host** (`entry_ood`): from the end of the commitment to `ood_sample`'s end, or a stop. -/
theorem c107_joint : ∃ (km kt kr ke kp kl kf kd kj k kv kx kg kh : Nat) (m0 m1 : MachineData), MlePremises km kt kr ke kp kl kf kd kj ∧
    Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k ∧ Placed ProverX64V3Clmul.Transcript.ProverStateSampleVec.code kv ∧
    Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code kx ∧ Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kg ∧
    Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kh ∧ EntryPremises 65536 m0 m1 ∧
    Eventually (step1 Host.exe) (fun s => (s.pc = Host.addrOf (k + 3748) ∧ ∃ σ' lines buf cap m,
      OodPre (wrt 64) 65536 σ' 2 LibcWitness.Two.pE LibcWitness.Two.wE WarmProve.cellW { scJ with lines := lines } proveOodLoc
        (ProverAsm.Statement.TranscriptTier.rootObserved spongeZ (commitRoot m0 (Commit.zs 1024)))
        ([] ++ LeanVM.Protocol.KeccakHash.digestBytes (commitRoot m0 (Commit.zs 1024))) buf cap (Commit.zs 1024) m ∧
      proveOodLoc.logN m = proveCommitLoc.logN m0 ∧
      OodPost (wrt 64) 65536 σ' 2 LibcWitness.Two.pE LibcWitness.Two.wE WarmProve.cellW { scJ with lines := lines } proveOodLoc
        (ProverAsm.Statement.TranscriptTier.rootObserved spongeZ (commitRoot m0 (Commit.zs 1024)))
        ([] ++ LeanVM.Protocol.KeccakHash.digestBytes (commitRoot m0 (Commit.zs 1024))) buf cap (Commit.zs 1024) m s.data) ∨
      StopIf (ProverAsm.Commit.X64.Ood.rootStage (failStage (ProverX64V3Clmul.Mle.EvalPar.evalParCalls km ke kp kf)))
        (([] : List UInt8).length + 32 < 2 ^ 61 ∧ FewThreads 2 ∧
          ProverAsm.Contract.Commit.MleEvalPar.ParFits (Commit.zs 1024).length (proveCommitLoc.logN m0))
        ⟨m1, Host.addrOf (k + 3673)⟩ s) ⟨m1, Host.addrOf (k + 3673)⟩ := by
  obtain ⟨km, kt, kr, ke, kp, kl, kf, kd, kj, h⟩ := mle_premises
  obtain ⟨k, hk⟩ := placedS_Prove_CpuProveExecution
  obtain ⟨kv, hv⟩ := placedS_Transcript_ProverStateSampleVec
  obtain ⟨kx, hx⟩ := placedS_Transcript_FiatShamirStateDuplex
  obtain ⟨kg, hg⟩ := placedS_Runtime_ReserveFiatShamir
  obtain ⟨kh, hh⟩ := placedS_Runtime_FinishGrowFiatShamir
  obtain ⟨m0, m1, P⟩ := entry_premises
  exact ⟨km, kt, kr, ke, kp, kl, kf, kd, kj, k, kv, kx, kg, kh, m0, m1, h, hk, hv, hx, hg, hh, P,
    entry_ood (Sr := 65528) hk hv hx hg hh h.evalPar h.rows h.row h.eval h.packed h.ladder h.fill h.doubling h.job h.fits h.malloc h.realloc
      h.memalign h.free h.tls h.plt h.drain (by rw [(ProverX64V3Clmul.Mle.EvalPar.closed_budget 64).2.2.2.2.2.2.2]; decide) (by decide) (by decide)
      WarmProve.tb_eq.symm rfl (fun σ => addRootStop_joint σ _ _ _ _ _) (by decide) P.pre P.entry P.post P.df⟩

#guard_axioms c107_entry_joint
#guard_axioms c107_joint

end ProverX64V3Clmul.Runtime.Witness.Joint
