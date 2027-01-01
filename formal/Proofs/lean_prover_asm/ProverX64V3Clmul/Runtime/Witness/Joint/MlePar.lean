import ProverX64V3Clmul.Runtime.Witness.Joint.Host
import ProverX64V3Clmul.Runtime.Witness.Joint.MlePre
import ProverX64V3Clmul.Runtime.Witness.Joint.OodPre
import ProverAsm.Commit.X64.Ood.Named

/-!
# C1.04, C1.05, C1.06 and C1.07's sample on the joint host

These theorems take the placed code of the evaluators and their callees, contracts of the C library, `__tls_get_addr`
with its PLT entry, and `drain`'s at a claim's stack. On `hostS` all of them hold at the runtime `wrt 64` and 64 bytes
for its functions, so each contract holds there:

- C1.04 (`fillTab_named_libc`, `packedEq_named_libc`): `fill_eq_table` and `packed_eq`, for a dispatch of the pool of two
  threads (`mleDisp` with the scratches `scW`);
- C1.05 (`mleEval_named_libc`): `mle_eval`; C1.06 (`mleEvalPar_named_libc`): `mle_eval_par`;
- C1.07, the sample (`ood_named_libc`): `ood_sample` in `prove_execution`, with 65536 bytes of stack.

The contracts are the theorems' conclusions. Each example also has a state on `hostS` that meets the contract's
precondition with the same stack (`MlePre.lean`, `OodPre.lean`). None of them is shown to be a state of a run.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Witness
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.PlaceCells
open ProverAsm.Witness.Place.All ProverAsm.Witness.Place.Stand
open ProverX64V3Clmul.Mle.EvalPar
open ProverAsm.Witness.TwoState (sT mPar mEq mFill mOod pt3 spongeZ qT)


attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

/-- **The premises that the rows share**: the contracts at 64 bytes, and the placements. -/
structure MlePremises (km kt kr ke kp kl kf kd kj : Nat) : Prop where
  evalPar : Placed ProverX64V3Clmul.Field.MultilinearMleEvalPar.code km
  rows : Placed ProverX64V3Clmul.Pool.Closure0Closure1.code kt
  row : Placed ProverX64V3Clmul.Field.MleEvalParClosure0.code kr
  eval : Placed ProverX64V3Clmul.Field.MultilinearMleEval.code ke
  packed : Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code kp
  ladder : Placed ProverX64V3Clmul.Field.MultilinearFoldLadder.code kl
  fill : Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf
  doubling : Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kd
  job : Placed ProverX64V3Clmul.Pool.Closure0Closure02.code kj
  fits : (wrt 64).budget ≤ 64
  malloc : MallocSpec (wrt 64) 64
  realloc : ReallocSpec (wrt 64) 64
  memalign : PosixMemalignSpec (wrt 64) 64
  free : FreeSpec (wrt 64) 64
  tls : TlsGetAddrSpec (wrt 64) 64 EntryProve.tbP
  plt : PltJmp "__tls_get_addr"
  drain : DrainSpec (wrt 64) (claimStack 64) WarmProve.cellW (startOf cellsAt scratchDtpoffLabel)

theorem mle_premises : ∃ km kt kr ke kp kl kf kd kj, MlePremises km kt kr ke kp kl kf kd kj := by
  obtain ⟨km, hm⟩ := placedS_Field_MultilinearMleEvalPar
  obtain ⟨kt, ht⟩ := placedS_Pool_Closure0Closure1
  obtain ⟨kr, hr⟩ := placedS_Field_MleEvalParClosure0
  obtain ⟨ke, he⟩ := placedS_Field_MultilinearMleEval
  obtain ⟨kp, hp⟩ := placedS_Field_MultilinearPackedEq
  obtain ⟨kl, hl⟩ := placedS_Field_MultilinearFoldLadder
  obtain ⟨kf, hf⟩ := placedS_Field_MultilinearFillEqTable
  obtain ⟨kd, hd⟩ := placedS_Field_MultilinearFillEqDoubling
  obtain ⟨kj, hj⟩ := placedS_Pool_Closure0Closure02
  have hC := stand_contracts (Nat.le_refl 64) (claimStack 64)
  obtain ⟨hfit, -, -, -, -, -, hmal, -, hrea, hpma, hfree, -, htls, hplt, -⟩ := hC.1
  exact ⟨km, kt, kr, ke, kp, kl, kf, kd, kj, hm, ht, hr, he, hp, hl, hf, hd, hj, hfit.1, hmal, hrea, hpma, hfree, htls, hplt,
    hC.2.1 _ (closed_budget 64).2.2.1 (Nat.le_refl _)⟩

/-- The dispatch of the pool of two threads. -/
abbrev dispJ : ProverX64V3Clmul.Mle.FillTab.Disp := ProverX64V3Clmul.Mle.FillTab.mleDisp 2 LibcWitness.Two.pE LibcWitness.Two.wE WarmProve.cellW
  (WarmProve.scW (startOf cellsAt)) sT.thr

/-- The scratches of its workers. -/
abbrev scJ : ProverAsm.Statement.Commit.X64.Scratches := WarmProve.scW (startOf cellsAt)

/-- **C1.04 (fill) on the joint host**, with a call of one scalar. -/
theorem c104_fill_joint : ∃ (km kt kr ke kp kl kf kd kj : Nat) (m : MachineData), MlePremises km kt kr ke kp kl kf kd kj ∧
    (∀ S σ lines r, SpecNamed (failStage (ProverX64V3Clmul.Mle.fillCalls kf)) (FewThreads dispJ.T)
      (Kraken.label! ProverX64V3Clmul.Field.MultilinearFillEqTable.entryLabel)
      (ProverX64V3Clmul.Mle.FillTab.FillTabPre (wrt 64) S (calleeStack 64) σ dispJ lines r)
      (ProverX64V3Clmul.Mle.FillTab.FillTabPost (wrt 64) S σ dispJ lines r)) ∧
    ProverX64V3Clmul.Mle.FillTab.FillTabPre (wrt 64) 65536 (calleeStack 64) sT dispJ scJ.lines [0] m := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨km, kt, kr, ke, kp, kl, kf, kd, kj, h⟩ := mle_premises
  exact ⟨km, kt, kr, ke, kp, kl, kf, kd, kj, _, h, fillTab_named_libc h.fill h.doubling h.job h.fits h.malloc h.free h.tls h.plt h.drain
    WarmProve.tb_eq.symm rfl rfl,
    TwoState.fillTab_pre_two factsS threadsS (Nat.le_refl _) (by decide) (by decide)⟩

/-- **C1.04 on the joint host**, with a call of three scalars. -/
theorem c104_joint : ∃ (km kt kr ke kp kl kf kd kj : Nat) (m : MachineData), MlePremises km kt kr ke kp kl kf kd kj ∧
    (∀ S σ lines D r, SpecNamed (failStage (ProverX64V3Clmul.Mle.packedCalls kp ++ ProverX64V3Clmul.Mle.fillCalls kf)) (FewThreads dispJ.T)
      (Kraken.label! ProverX64V3Clmul.Field.MultilinearPackedEq.entryLabel)
      (ProverX64V3Clmul.Mle.PackedEq.PackedEqPre (wrt 64) S (calleeStack 64) σ dispJ lines D r)
      (ProverX64V3Clmul.Mle.PackedEq.PackedEqPost (wrt 64) S σ dispJ lines D r)) ∧
    ProverX64V3Clmul.Mle.PackedEq.PackedEqPre (wrt 64) 65536 (calleeStack 64) sT dispJ scJ.lines (dispJ.W scJ.lines m.dmem) pt3 m := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨km, kt, kr, ke, kp, kl, kf, kd, kj, h⟩ := mle_premises
  exact ⟨km, kt, kr, ke, kp, kl, kf, kd, kj, _, h, packedEq_named_libc h.packed h.fill h.doubling h.job h.fits h.malloc h.memalign h.free h.tls
    h.plt h.drain WarmProve.tb_eq.symm rfl rfl,
    TwoState.packedEq_pre_two factsS threadsS (Nat.le_refl _) (by decide) (by decide)⟩

/-- **C1.05 on the joint host**, with a call: a table of eight words, a point of three scalars. -/
theorem c105_joint : ∃ (km kt kr ke kp kl kf kd kj : Nat) (m : MachineData), MlePremises km kt kr ke kp kl kf kd kj ∧
    ProverAsm.Contract.Commit.MleEvalPar.MleEvalSpecNamed (failStage (evalCalls ke kp kf)) (wrt 64) (ProverX64V3Clmul.Mle.MleEval.evalStack (calleeStack 64)) WarmProve.cellW
      EntryProve.tbP (startOf cellsAt scratchDtpoffLabel) ∧
    ProverAsm.Contract.Commit.MleEvalPar.MleEvalPre (wrt 64) (ProverX64V3Clmul.Mle.MleEval.evalStack (calleeStack 64)) sT 2 LibcWitness.Two.pE
      LibcWitness.Two.wE WarmProve.cellW scJ (Commit.zs 8) pt3 m := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨km, kt, kr, ke, kp, kl, kf, kd, kj, h⟩ := mle_premises
  exact ⟨km, kt, kr, ke, kp, kl, kf, kd, kj, _, h, mleEval_named_libc h.eval h.packed h.ladder h.fill h.doubling h.job h.fits h.malloc
    h.memalign h.free h.tls h.plt h.drain (Nat.le_refl _),
    TwoState.mleEval_pre_two factsS threadsS (by decide)⟩

/-- **C1.06 on the joint host**, with the same call. -/
theorem c106_joint : ∃ (km kt kr ke kp kl kf kd kj : Nat) (m : MachineData), MlePremises km kt kr ke kp kl kf kd kj ∧
    ProverAsm.Contract.Commit.MleEvalPar.MleEvalParSpecNamed (failStage (evalParCalls km ke kp kf)) (wrt 64) (closedStack 64) WarmProve.cellW EntryProve.tbP (startOf cellsAt scratchDtpoffLabel) ∧
    ProverAsm.Contract.Commit.MleEvalPar.MleEvalParPre (wrt 64) (closedStack 64) sT 2 LibcWitness.Two.pE LibcWitness.Two.wE
      WarmProve.cellW scJ (Commit.zs 8) pt3 m := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨km, kt, kr, ke, kp, kl, kf, kd, kj, h⟩ := mle_premises
  exact ⟨km, kt, kr, ke, kp, kl, kf, kd, kj, _, h, mleEvalPar_named_libc h.evalPar h.rows h.row h.eval h.packed h.ladder h.fill h.doubling h.job
    h.fits h.malloc h.memalign h.free h.tls h.plt h.drain (Nat.le_refl _),
    TwoState.mleEvalPar_pre_two factsS threadsS (by decide)⟩

/-- **C1.07 (sample) on the joint host**, with a state at its start. -/
theorem c107_sample_joint : ∃ (km kt kr ke kp kl kf kd kj k kv kx kg kh : Nat) (m : MachineData), MlePremises km kt kr ke kp kl kf kd kj ∧
    Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k ∧ Placed ProverX64V3Clmul.Transcript.ProverStateSampleVec.code kv ∧
    Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code kx ∧ Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kg ∧
    Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kh ∧
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 3748) ∨
      StopIf (ProverAsm.Commit.X64.Ood.oodStage (failStage (evalParCalls km ke kp kf))) (([] : List UInt8).length < 2 ^ 61 ∧ FewThreads 2 ∧
        ProverAsm.Contract.Commit.MleEvalPar.ParFits (Commit.zs 8).length (ProverAsm.Statement.Commit.X64.proveOodLoc.logN m))
        ⟨m, Host.addrOf (k + 3677)⟩ st) ⟨m, Host.addrOf (k + 3677)⟩ ∧
    ProverAsm.Statement.Commit.X64.OodPre (wrt 64) 65536 sT 2 LibcWitness.Two.pE LibcWitness.Two.wE WarmProve.cellW scJ
      ProverAsm.Statement.Commit.X64.proveOodLoc spongeZ [] qT 64 (Commit.zs 8) m := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨km, kt, kr, ke, kp, kl, kf, kd, kj, h⟩ := mle_premises
  obtain ⟨k, hk⟩ := placedS_Prove_CpuProveExecution
  obtain ⟨kv, hv⟩ := placedS_Transcript_ProverStateSampleVec
  obtain ⟨kx, hx⟩ := placedS_Transcript_FiatShamirStateDuplex
  obtain ⟨kg, hg⟩ := placedS_Runtime_ReserveFiatShamir
  obtain ⟨kh, hh⟩ := placedS_Runtime_FinishGrowFiatShamir
  have hpre := TwoState.ood_pre_two factsS threadsS (S := 65536) (Nat.le_refl _)
  exact ⟨km, kt, kr, ke, kp, kl, kf, kd, kj, k, kv, kx, kg, kh, _, h, hk, hv, hx, hg, hh,
    (ProverAsm.Commit.X64.Ood.ood_named_libc (Sr := 65528) hk hv hx hg hh h.evalPar h.rows h.row h.eval h.packed h.ladder h.fill h.doubling h.job
      h.fits h.malloc h.realloc h.memalign h.free h.tls h.plt h.drain (by rw [(closed_budget 64).2.2.2.2.2.2.2]; decide) (by decide) (by decide)
      _ _ _ _ _ _ _ _ _ _ WarmProve.tb_eq.symm rfl _ hpre).mono fun _ h ↦ h.imp_left And.left, hpre⟩

#guard_axioms c104_fill_joint
#guard_axioms c104_joint
#guard_axioms c105_joint
#guard_axioms c106_joint
#guard_axioms c107_sample_joint

end ProverX64V3Clmul.Runtime.Witness.Joint
