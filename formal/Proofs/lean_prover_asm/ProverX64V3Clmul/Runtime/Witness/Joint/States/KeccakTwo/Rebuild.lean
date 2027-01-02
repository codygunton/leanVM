import ProverX64V3Clmul.Runtime.Witness.Joint.States.KeccakTwo.FromCommitted
import ProverX64V3Clmul.Runtime.Witness.Joint.States.KeccakTwo.Rows
import ProverAsm.Witness.X64.FromCommitted.Placed
import ProverX64V3Clmul.Runtime.Witness.Joint.FixedTogether
import ProverAsm.Model.Orch.Model
import ProverAsm.Heavy

/-!
# C9.11: the premises of the rebuild hold together, with two threads

`rebuild_met`: on the model host `ColdLib.host2` with the one model library `holeLib`, which is code, one call of `Witness::from_committed` meets all premises of its contract on the placed code (`fromCommitted_spec_placed`): the six
functions, the library, the stack, and the whole precondition `FromCommittedPre`. The pool is ready and has a second worker (`T = 2`): the second thread is in the runtime's state.

The facts of `prove_execution` at the call, as the row C9.11 states them: the column is the window of `q_keccak` in the stack that the caller holds, R8 points to this window, and the result goes to the caller's frame at 480.

**Not shown**: that a run of `prove_execution` comes to this state, so nothing is said of the step of the call and of the return address. Nothing here uses where the library's code stands.
-/

namespace ProverAsm.Witness.KeccakTwo

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.KeccakGkr
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Witness.EntryProve (tbP)
open ProverAsm.Witness.Place.All ProverAsm.Witness.PlaceCells ProverAsm.Witness.CallLabels ProverAsm.Witness.ColdLib ProverAsm.Witness.SeqHost
open ProverAsm.Witness.States (holeLib workerStack busCalls_two)
open ProverAsm.Model.KeccakGkr.Stage (toGkrShape)
open LeanVM.Protocol.Verifier (qkeccak)

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- **All premises of the rebuild hold together**, with two threads, for the column of one step. -/
theorem rebuild_met {T : ProverAsm.Model.Orch.Types} : ∃ (k kT kL kB kBL kLin : Nat) (rt : Runtime) (S B : Nat) (cell tb : BitVec 64) (off : Nat) (σ : RtState) (pool wp : BitVec 64) (sc : Scratches) (l : ProverAsm.Model.Orch.Layout T) (stack : Array K)
    (stackAddr : BitVec 64) (m : MachineData),
    (Placed ProverX64V3Clmul.KeccakGkr.WitnessFromCommitted.code k ∧ Kraken.label! fromCommittedLabel = Host.addrOf k ∧ Placed ProverX64V3Clmul.KeccakGkr.WitnessWitnessClosure0.code kT ∧ Placed ProverX64V3Clmul.KeccakGkr.Closure0Closure12.code kL ∧
      Placed ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto.code kB ∧ Placed ProverX64V3Clmul.KeccakGkr.Closure0Closure1.code kBL ∧ Placed ProverX64V3Clmul.Keccak.WitnessXor.code kLin) ∧
    (LoneLib rt tb ∧ HoleOff rt ∧ rt.budget ≤ B ∧ Keccak.linearStack ≤ B ∧ B + 2484 ≤ S ∧ DrainSpecMachine rt (B + 1500) cell off) ∧
    (sc.tbs 0 = tb ∧ sc.off = off ∧
      FromCommittedPre rt S σ 2 pool wp cell sc (toGkrShape (ProverAsm.Model.Orch.shape 1)) 1 (stack.extract (l.window qkeccak).1 ((l.window qkeccak).1 + 2 ^ (l.window qkeccak).2)) m) ∧
    (l.window qkeccak).1 + 2 ^ (l.window qkeccak).2 ≤ stack.size ∧ SliceAt 8 8 (KAt fun _ ↦ True) m.dmem stackAddr.toNat stack.toList ∧ reg m .r8 = stackAddr + BitVec.ofNat 64 (8 * (l.window qkeccak).1) ∧
    reg m .rdi = rspOf m + 8#64 + 480#64 := by
  obtain ⟨_⟩ := WarmProve.end_exists
  have hb := busCalls_two (startOf cellsAt scratchDtpoffLabel)
  obtain ⟨k, hk⟩ := gkr_placed hb.list 56 rfl
  obtain ⟨kT, hkT⟩ := gkr_placed hb.list 59 rfl
  obtain ⟨kL, hL⟩ := gkr_placed hb.list 2 rfl
  obtain ⟨kB, hB⟩ := gkr_placed hb.list 54 rfl
  obtain ⟨kBL, hBL⟩ := gkr_placed hb.list 1 rfl
  obtain ⟨kLin, hLin⟩ := placed_at hb.list 5 (b := 3) rfl rfl
  have hp := from_committed_two (B := States.libBudget) (S := 0x40000) hostFacts2 ColdFill.threads2 (by decide)
  have hc : colV.extract 0 (0 + 2 ^ 15) = colV := by
    rw [Nat.zero_add, ← colV_size, Array.extract_size]
  refine ⟨k, kT, kL, kB, kBL, kLin, holeLib, 0x40000, 68548, WarmProve.cellW, tbP, startOf cellsAt scratchDtpoffLabel, sK, LibcWitness.Two.pE, LibcWitness.Two.wE, WarmProve.scW (startOf cellsAt), ⟨[], [], [], List.replicate (qkeccak + 1) (some ⟨15, 0⟩), ⟨15, 1⟩, [], []⟩, colV, BitVec.ofNat 64 0x20040000, mFc slotOf (startOf cellsAt),
    ⟨hk, hk.label (j := 0) rfl, hkT, hL, hB, hBL, hLin⟩, ⟨loneLib_of_contracts hb.contracts.1 hb.df.bcmp, States.holeOff_lib, by decide, by decide, by decide, hb.contracts.2.1 _ (by decide) (by decide)⟩, ⟨WarmProve.tb_eq.symm, rfl, ?_⟩,
    ?_, column_at fun _ _ _ ↦ trivial, rfl, ?_⟩
  · show FromCommittedPre _ _ _ _ _ _ _ _ _ _ (colV.extract 0 (0 + 2 ^ 15)) _
    rw [hc, shapeV]
    exact hp
  · show 0 + 2 ^ 15 ≤ colV.size
    rw [colV_size]
    decide
  · show (0x220001F0 : BitVec 64) = 0x22000008 + 8#64 + 480#64
    decide

end ProverAsm.Witness.KeccakTwo

#guard_axioms ProverAsm.Witness.KeccakTwo.rebuild_met
