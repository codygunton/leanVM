import ProverX64V3Clmul.Runtime.Witness.Joint.StateC2
import ProverX64V3Clmul.Runtime.OnRun
import ProverX64V3Clmul.Runtime.TraceBack
import ProverAsm.Keccak.X64.FirstNonce.Reach
import ProverAsm.Keccak.X64.FirstNonce.ProjectionTarget

/-!
# The rows of C2 at one state on `hostS`

Each theorem gives one state `m` on `hostS` (`Joint/Host.lean`), a call of the row's function in `StateC2.lean`'s memory
(`TwoState.dT` with the data `esC2`), and applies the row's theorem there: the placements (`Place.Stand`), the callees'
contracts (`stand_contracts` for the runtime `wrt 64`), and the precondition of the function's contract, all at once. The
pool of the state has two threads (`PoolReady sT 2`), and the library's state `sT` holds the live block `qT` of 64 bytes
and owns the heap bytes (`RtPre`), so the contracts that take the runtime's premises take them of this state.

`keccak_f`, `first_nonce` and `positions::linear` have no runtime or thread in their contract's text (`KeccakFPre`,
`FirstNoncePre`, `LinearPre`): their states are the same, and the premises of the runtime hold there too.

- C2.01 `keccakF_correct`; C2.02 `nonceProjection` at a state after the 23 rounds of the first batch; C2.03
  `hash_many_spec_placed` and `hash_many_specIn`; C2.04 `leaf_hash_specIn_placed` and `leaf_hash_correct`; C2.05
  `firstNonce_correct`; C2.06 `linear_spec`.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
  ProverAsm.Witness
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.PlaceCells ProverAsm.Witness.Place.Stand
open ProverAsm.Witness.Place.All ProverAsm.Witness.TwoState ProverAsm.Witness.WarmProve
open ProverAsm.Statement.Commit.X64 (PoolReady)
open ProverAsm.Statement

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

/-- The state's library and its pool: the runtime's precondition at `sT`, its two threads ready for a dispatch, and the
live block. -/
def LibAt (m : MachineData) (S : Nat) : Prop :=
  RtPre (wrt 64) S sT m ∧ PoolReady sT 2 pE wE cellW (scW (startOf cellsAt)) m.dmem ∧ (qT, 64) ∈ sT.live

section
variable [End]

theorem libAt_c2 {m : MachineData} {S : Nat} (hm : m.dmem = dC2 slotOf (startOf cellsAt)) (hr : rspOf m = 0x20100008#64)
    (hS : S ≤ 65536) : LibAt m S := by
  have hp := pool_readyT factsS threadsS data_c2
  rw [dC2_eq] at hm
  refine ⟨(stack_c2 hr hS).rtPre factsS data_c2 hm, ?_, block_live⟩
  rw [hm]
  exact hp

end

/-- **C2.01 on the joint host**: `keccak_f` is placed and, from a state that meets its precondition, returns the lanes of
`keccakF1600`. -/
theorem c201_joint : ∃ (k : Nat) (m : MachineData), Placed ProverX64V3Clmul.Keccak.Keccak256KeccakF.code k ∧
    LibAt m Keccak.keccakFStack ∧ Keccak.KeccakFPre m ∧
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      Keccak.KeccakFPost m st.data) ⟨m, Kraken.label! Keccak.keccakFSym⟩ := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨k, hk⟩ := placedS_Keccak_Keccak256KeccakF
  exact ⟨k, mKF slotOf (startOf cellsAt), hk, libAt_c2 rfl rfl (by decide), keccakF_pre_T factsS,
    ProverAsm.Keccak.X64.Scalar.keccakF_correct hk _ (keccakF_pre_T factsS)⟩

/-- **C2.02 on the joint host**: at a state of `first_nonce` after the 23 rounds of its first batch (`post`, with
`fact m 23`), reached from the entry `mFN`, the test follows with the four tested words. -/
theorem c202_joint : ∃ (k : Nat) (g : _) (st : MachineState) (m : MachineData),
    Placed ProverX64V3Clmul.Keccak.LanesFirstNonce.code k ∧ LibAt m Keccak.firstNonceStack ∧
    StackOk m Keccak.firstNonceStack ∧ Keccak.FirstNoncePre m ∧
    At2 k m 24 ProverAsm.Keccak.X64.FirstNonce.Out0 ProverAsm.Keccak.X64.FirstNonce.H0
      ProverAsm.Keccak.X64.FirstNonce.post (ProverAsm.Keccak.X64.FirstNonce.fact m 23) g st ∧
    Eventually (step1 Host.exe) (fun s => ∃ g',
      At2 k m 24 ProverAsm.Keccak.X64.FirstNonce.Out0 ProverAsm.Keccak.X64.FirstNonce.H0
        (ProverAsm.Keccak.X64.FirstNonce.test 0) (ProverAsm.Keccak.X64.FirstNonce.fact m 24) g' s ∧
      ProverAsm.Keccak.X64.FirstNonce.firstOf g' = ProverAsm.Keccak.X64.FirstNonce.firstOf g ∧
      ∀ lane : Fin 4, g' (ProverAsm.Keccak.X64.FirstNonce.testG lane.val) =
        (ProverAsm.Keccak.X64.FirstNonce.tested m (ProverAsm.Keccak.X64.FirstNonce.firstOf g) lane.val).toBitVec) st := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨k, hk⟩ := placedS_Keccak_LanesFirstNonce
  have hpre := firstNonce_pre_T (G := slotOf) (C := startOf cellsAt) factsS
  have hrange : ProverAsm.Keccak.X64.FirstNonce.startOf (mFN slotOf (startOf cellsAt)) <
      ProverAsm.Keccak.X64.FirstNonce.stopOf (mFN slotOf (startOf cellsAt)) := by
    simp only [ProverAsm.Keccak.X64.FirstNonce.startOf, ProverAsm.Keccak.X64.FirstNonce.stopOf, NativeRustcX64.reg, mFN]
    decide
  obtain ⟨t, ht, h0⟩ := ProverX64V3Clmul.DispKit.trace_exists (fun _ h ↦ False.elim h)
    (⟨mFN slotOf (startOf cellsAt), Host.addrOf k⟩ : MachineState)
  obtain ⟨j, -, g, hA⟩ := NativeRustcX64.Eventually.along_trace
    (ProverAsm.Keccak.X64.FirstNonce.post_of_entry (tr := step1 Host.exe) (fun _ _ h ↦ h.step1) hk hpre hrange) ht
    (by rw [h0]; rfl) h0
  have hs : StackOk (mFN slotOf (startOf cellsAt)) Keccak.firstNonceStack := hpre.2.1
  exact ⟨k, g, t j, mFN slotOf (startOf cellsAt), hk, libAt_c2 rfl rfl (by decide), hs, hpre, hA,
    Deployment.C2.Target.nonceProjection k _ g _ hk hs hA⟩

/-- **C2.03 on the joint host**: `hash_many_from_state_uninit` and `keccak_f` are placed, `memcpy` meets its contract, and
from a state that meets the precondition the digests of two inputs are written. -/
theorem c203_joint : ∃ (k kf : Nat) (m : MachineData),
    Placed ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit.code k ∧
    Placed ProverX64V3Clmul.Keccak.Keccak256KeccakF.code kf ∧ MemcpySpec (wrt 64) 64 ∧
    LibAt m (Keccak.hashManyStack 64) ∧ Keccak.HashManyPre (wrt 64) 64 m ∧
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      Keccak.HashManyPost 64 m st.data) ⟨m, Kraken.label! Keccak.hashManySym⟩ := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨k, hk⟩ := placedS_Keccak_LanesHashManyFromStateUninit
  obtain ⟨kf, hf⟩ := placedS_Keccak_Keccak256KeccakF
  obtain ⟨⟨-, -, hmc, -⟩, -⟩ := stand_contracts (Nat.le_refl 64) 0
  exact ⟨k, kf, mHM slotOf (startOf cellsAt), hk, hf, hmc, libAt_c2 rfl rfl (by decide), hashMany_pre_T factsS,
    ProverAsm.Keccak.X64.HashMany.hash_many_spec_placed hk hf hmc _ (hashMany_pre_T factsS)⟩

/-- **C2.03 (confined) on the joint host**: the same call, every step within what the contract names. -/
theorem c203_confined_joint : ∃ (k kf : Nat) (m : MachineData),
    Placed ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit.code k ∧
    Placed ProverX64V3Clmul.Keccak.Keccak256KeccakF.code kf ∧
    LibAt m (Keccak.hashManyStack 64) ∧ Keccak.HashManyPre (wrt 64) 64 m ∧
    Eventually (step0In Host.exe (wrt 64) (ProverAsm.Keccak.X64.hashManyRd 64 m) (ProverAsm.Keccak.X64.hashManyWr 64 m))
      (RetOf (Keccak.HashManyPost 64) m) ⟨m, Kraken.label! Keccak.hashManySym⟩ := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨k, hk⟩ := placedS_Keccak_LanesHashManyFromStateUninit
  obtain ⟨kf, hf⟩ := placedS_Keccak_Keccak256KeccakF
  exact ⟨k, kf, mHM slotOf (startOf cellsAt), hk, hf, libAt_c2 rfl rfl (by decide), hashMany_pre_T factsS,
    ProverAsm.Keccak.X64.HashMany.hash_many_specIn hk hf (wrt 64) (Nat.le_refl 64) _ (hashMany_pre_T factsS)⟩

/-- **C2.04 on the joint host**: `LeafHasher::hash`, `hash_many_from_state_uninit` and `keccak_f` are placed, `memset` and
`memcpy` meet their contracts, and from a state that meets the precondition the leaf digests of two rows are written, every
step within what the confined contract names. -/
theorem c204_joint : ∃ (k km kf : Nat) (m : MachineData), Placed ProverX64V3Clmul.Commit.LeafHasherHash.code k ∧
    Placed ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit.code km ∧
    Placed ProverX64V3Clmul.Keccak.Keccak256KeccakF.code kf ∧ Keccak.LeafHashCallees (wrt 64) 64 ∧
    LibAt m (Keccak.leafHashStack 64) ∧ Keccak.LeafHashPre (wrt 64) 64 m ∧
    Eventually (step0In Host.exe (wrt 64) (ProverAsm.Commit.X64.LeafHash.leafHashRd 64 m)
      (ProverAsm.Commit.X64.LeafHash.leafHashWr 64 m)) (RetOf (Keccak.LeafHashPost 64) m)
      ⟨m, Kraken.label! Keccak.leafHashSym⟩ := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨k, hk⟩ := placedS_Commit_LeafHasherHash
  obtain ⟨km, hm⟩ := placedS_Keccak_LanesHashManyFromStateUninit
  obtain ⟨kf, hf⟩ := placedS_Keccak_Keccak256KeccakF
  obtain ⟨⟨-, -, hmc, -, hms, -⟩, -⟩ := stand_contracts (Nat.le_refl 64) 0
  have hc : Keccak.LeafHashCallees (wrt 64) 64 :=
    ⟨ProverAsm.Keccak.X64.HashMany.hash_many_spec_placed hm hf hmc, hms, hmc⟩
  exact ⟨k, km, kf, mLH slotOf (startOf cellsAt), hk, hm, hf, hc, libAt_c2 rfl rfl (by decide),
    leafHash_pre_T factsS, ProverAsm.Commit.X64.LeafHash.leaf_hash_specIn_placed hk hm hf (wrt 64) (Nat.le_refl 64) _
      (leafHash_pre_T factsS)⟩

/-- **C2.04 (normal) on the joint host**: the same call, its contract from the callees' contracts. -/
theorem c204_normal_joint : ∃ (k km kf : Nat) (m : MachineData), Placed ProverX64V3Clmul.Commit.LeafHasherHash.code k ∧
    Placed ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit.code km ∧
    Placed ProverX64V3Clmul.Keccak.Keccak256KeccakF.code kf ∧ Keccak.LeafHashCallees (wrt 64) 64 ∧
    LibAt m (Keccak.leafHashStack 64) ∧ Keccak.LeafHashPre (wrt 64) 64 m ∧
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      Keccak.LeafHashPost 64 m st.data) ⟨m, Kraken.label! Keccak.leafHashSym⟩ := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨k, hk⟩ := placedS_Commit_LeafHasherHash
  obtain ⟨km, hm⟩ := placedS_Keccak_LanesHashManyFromStateUninit
  obtain ⟨kf, hf⟩ := placedS_Keccak_Keccak256KeccakF
  obtain ⟨⟨-, -, hmc, -, hms, -⟩, -⟩ := stand_contracts (Nat.le_refl 64) 0
  have hc : Keccak.LeafHashCallees (wrt 64) 64 :=
    ⟨ProverAsm.Keccak.X64.HashMany.hash_many_spec_placed hm hf hmc, hms, hmc⟩
  exact ⟨k, km, kf, mLH slotOf (startOf cellsAt), hk, hm, hf, hc, libAt_c2 rfl rfl (by decide),
    leafHash_pre_T factsS, ProverAsm.Commit.X64.LeafHash.leaf_hash_correct hk hc _ (leafHash_pre_T factsS)⟩

/-- **C2.05 on the joint host**: `first_nonce` is placed and, from a state that meets its precondition, returns the least
passing nonce of its range. -/
theorem c205_joint : ∃ (k : Nat) (m : MachineData), Placed ProverX64V3Clmul.Keccak.LanesFirstNonce.code k ∧
    LibAt m Keccak.firstNonceStack ∧ Keccak.FirstNoncePre m ∧
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      Keccak.FirstNoncePost m st.data) ⟨m, Kraken.label! Keccak.firstNonceSym⟩ := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨k, hk⟩ := placedS_Keccak_LanesFirstNonce
  exact ⟨k, mFN slotOf (startOf cellsAt), hk, libAt_c2 rfl rfl (by decide), firstNonce_pre_T factsS,
    ProverAsm.Keccak.X64.FirstNonce.firstNonce_correct hk _ (firstNonce_pre_T factsS)⟩

/-- **C2.06 on the joint host**: `positions::linear` is placed and, from a state that meets its precondition, writes
`linearSliced` of its input. -/
theorem c206_joint : ∃ (k : Nat) (m : MachineData), Placed ProverX64V3Clmul.Keccak.WitnessXor.code k ∧
    LibAt m Keccak.linearStack ∧ Keccak.LinearPre m ∧
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      Keccak.LinearPost m st.data) ⟨m, Kraken.label! Keccak.linearSym⟩ := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨k, hk⟩ := placed_witnessXor
  exact ⟨k, mLin slotOf (startOf cellsAt), hk, libAt_c2 rfl rfl (by decide), linear_pre_T factsS,
    ProverAsm.Witness.X64.Linear.linear_spec hk _ (linear_pre_T factsS)⟩

end ProverX64V3Clmul.Runtime.Witness.Joint
