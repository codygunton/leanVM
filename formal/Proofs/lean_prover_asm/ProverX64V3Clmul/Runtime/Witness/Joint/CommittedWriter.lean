import ProverX64V3Clmul.Runtime.Witness.Joint.JointC2
import ProverX64V3Clmul.Runtime.Witness.Joint.WriterClaim
import ProverX64V3Clmul.Runtime.HoleLib
import ProverAsm.Witness.X64.Tramp.Run.PublicationTarget
import ProverAsm.Layout.X64.Build.D3.CommittedWriterTarget

/-!
# C9.03 and C9.04: the premises on the joint host

On `hostS` (`Joint/Host.lean`), with the runtime `wrt 64`, the writer's code and the build's are placed together, the library's contracts hold alone on a thread (`LoneLib`) and the pool's for every number of threads (`DrainSpecMachine`), and the stacks of C9.04 fit.

- `claim_two`: all premises of the second part of C9.03 hold at one state, a claim of two tasks, one with an input and one of the padding block, in a process with a pool of two threads (`WriterClaim.lean`).
- The state that meets all premises of C9.04 with two threads is in `WriterTwo.lean`, on the host that has the pinned `drain`.

**What it does not show**: that a run of the prover comes to the claim's state.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Witness
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.SeqHost ProverAsm.Witness.PlaceCells ProverAsm.Witness.Place.Stand
open ProverAsm.Witness.Place.All (cellsAt)

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

private theorem placed_run : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code k :=
  placedS (f := Place.KeccakGkr4.fRunClosure1Closure0) (Place.Lists.in_KeccakGkr4 (List.mem_of_getElem? (show Place.KeccakGkr4.fns[8]? = some Place.KeccakGkr4.fRunClosure1Closure0 from rfl))) (by decide +kernel)
private theorem placed_runLanes : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code k :=
  placedS (f := Place.KeccakGkr1.fClosure1Closure1) (Place.Lists.in_KeccakGkr1 (List.mem_of_getElem? (show Place.KeccakGkr1.fns[3]? = some Place.KeccakGkr1.fClosure1Closure1 from rfl))) (by decide +kernel)
private theorem placed_blockLanes : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto.code k :=
  placedS (f := Place.KeccakGkr4.fWitnessBlockLanesInto) (Place.Lists.in_KeccakGkr4 (List.mem_of_getElem? (show Place.KeccakGkr4.fns[19]? = some Place.KeccakGkr4.fWitnessBlockLanesInto from rfl))) (by decide +kernel)
private theorem placed_intoLanes : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.Closure0Closure1.code k :=
  placedS (f := Place.KeccakGkr1.fClosure0Closure1) (Place.Lists.in_KeccakGkr1 (List.mem_of_getElem? (show Place.KeccakGkr1.fns[1]? = some Place.KeccakGkr1.fClosure0Closure1 from rfl))) (by decide +kernel)

private theorem lone_lib : LoneLib (wrt 64) EntryProve.tbP :=
  loneLib_of_contracts (stand_bcmp 64) (stand_contracts (Nat.le_refl 64) 0).1

/-- **C9.03 on the joint host**: all code is placed and the library's contracts hold, so `block_lanes_into` returns or stops after one of its allocations failed, and the second part has its premises on the host, `LoneLib`, `LanesSpec` and `LinearSpecIn`. -/
example : (∀ σ depth slot m, ProverAsm.Contract.KeccakGkr.BlockLanesPre (wrt 64) 42384 σ depth slot m →
      Eventually (step1 Host.exe) (fun e ↦ (e.pc = retOf m ∧ rspOf e.data = rspOf m + 8#64 ∧
        ProverAsm.Contract.KeccakGkr.BlockLanesPost (wrt 64) 42384 σ depth slot m e.data) ∨
          ∃ r, StageStop (blStage r) ⟨m, Kraken.label! ProverAsm.Contract.Layout.blockLanesIntoLabel⟩ e)
        ⟨m, Kraken.label! ProverAsm.Contract.Layout.blockLanesIntoLabel⟩) ∧
    (∃ k, Placed ProverAsm.Witness.X64.Tramp.runCode k) ∧ LoneLib (wrt 64) EntryProve.tbP ∧
    ProverAsm.Witness.X64.Lanes.LanesSpec (wrt 64) 40984 ∧ ProverAsm.Witness.X64.Linear.LinearSpecIn := by
  obtain ⟨k, hk⟩ := placed_blockLanes
  obtain ⟨kL, hL⟩ := placed_intoLanes
  obtain ⟨kR, hR⟩ := placed_runLanes
  obtain ⟨kx, hx⟩ := placed_witnessXor
  obtain ⟨⟨-, -, hmc, -, -, -, hmal, hcal, -, -, hfr, -⟩, -⟩ := stand_contracts (B := 64) (S := 40984) (by decide) 0
  exact ⟨(Deployment.C9.Target.BlockLanesBeforePublication_holds (rt := wrt 64) (S := 42384)).1 k kL kx 40984 hk hL hx hmal hcal hfr hmc (by decide) (by decide) (by decide),
    placed_run, lone_lib, ProverAsm.Witness.X64.Lanes.lanes_spec hR (by decide), ProverAsm.Witness.X64.Linear.linear_in hx⟩

/-- **The premises of the second part of C9.03 hold together** at one state on the joint host, with a pool of two threads (`WriterClaim.mC`): a claim of two tasks, the first with an input, the second of the padding block. -/
theorem claim_two : ∃ k kLin tb x σ0 cs K, x.rt = wrt 64 ∧ x.S = 42384 ∧ Placed ProverAsm.Witness.X64.Tramp.runCode k ∧ Placed ProverX64V3Clmul.Keccak.WitnessXor.code kLin ∧
    ProverAsm.Witness.X64.Tramp.Run.Ok x ∧ ProverAsm.Witness.X64.Lanes.LanesSpec x.rt x.S' ∧ ProverAsm.Witness.X64.Linear.LinearSpecIn ∧ LoneLib (wrt 64) tb ∧
    LonePre (wrt 64) 42384 σ0 x.R x.W cs K x.m0 ∧ TopologyAt 2 x.m0.dmem ∧ x.start < x.written ∧ x.written < x.stop ∧ x.depth < 24 := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨k, hk⟩ := placed_run
  obtain ⟨kR, hR⟩ := placed_runLanes
  obtain ⟨kx, hx⟩ := placed_witnessXor
  exact ⟨k, kx, _, WriterClaim.ctxC Place.All.slotOf (startOf cellsAt) 0, _, _, _, rfl, rfl, hk, hx, WriterClaim.okC factsS threadsS, ProverAsm.Witness.X64.Lanes.lanes_spec hR (by exact (by decide : 64 ≤ 39656)),
    ProverAsm.Witness.X64.Linear.linear_in hx, lone_lib, WriterClaim.loneC factsS threadsS, (WriterClaim.readyC factsS threadsS).1.1, (by decide : 0 < 1), (by decide : 1 < 2), (by decide : 12 < 24)⟩

/-- **C9.03 applies there**: the claim returns to its caller, or stops after a `calloc` of its own failed. -/
example : ∃ k x, TopologyAt 2 x.m0.dmem ∧ Eventually (step1 Host.exe) (fun s ↦ ClaimNull (ProverAsm.Witness.X64.Tramp.Run.runCalls k) s ∨ Eventually (step1 Host.exe) (fun e ↦ ClaimNull (ProverAsm.Witness.X64.Tramp.Run.runCalls k) e ∨ e.pc = retOf x.m0 ∧ rspOf e.data = rspOf x.m0 + 8#64 ∧
    ProverAsm.Witness.X64.Tramp.Run.RunPost x e.data) s) ⟨x.m0, Host.addrOf k⟩ := by
  obtain ⟨k, kLin, tb, x, σ0, cs, K, h1, h2, h3, h4, h5, h6, h7, h8, h9, hT, h10, h11, -⟩ := claim_two
  refine ⟨k, x, hT, ?_⟩
  exact (((Deployment.C9.Target.BlockLanesBeforePublication_holds (rt := wrt 64) (S := 42384)).2 k kLin tb x σ0 cs K h1 h2 h3 h4 h5 h6 h7 h8 h9).2 x.start (Nat.le_refl _) (by omega)).1.mono
    fun _ h ↦ h.imp_right (·.2)

/-- **C9.04 on the joint host**: the four functions are placed, `drain` has its contract at a claim's stack (for every number of threads `T`, so for a pool of two), the library's contracts hold, and the stacks fit. -/
example : ∃ S'' Sd S, (∃ k, Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) ∧ (∃ k, Placed ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code k) ∧
    (∃ k, Placed ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code k) ∧ (∃ k, Placed ProverX64V3Clmul.Keccak.WitnessXor.code k) ∧
    (wrt 64).budget ≤ S'' ∧ S'' + 2728 ≤ Sd ∧ Sd + 768 ≤ S ∧ ProverAsm.Statement.Keccak.linearStack ≤ S'' + 1328 ∧
    DrainSpecMachine (wrt 64) Sd WarmProve.cellW (startOf cellsAt scratchDtpoffLabel) ∧ LoneLib (wrt 64) EntryProve.tbP ∧
    Deployment.C9.Target.CommittedWriterReturn :=
  ⟨39656, 42384, 43152, placedS_Prove_CpuProveExecution, placed_run, placed_runLanes, placed_witnessXor, by decide, by decide, by decide, by decide,
    (stand_contracts (B := 64) (S := 64) (Nat.le_refl 64) 42384).2.1 42384 (by decide) (Nat.le_refl _), lone_lib,
    Deployment.C9.Target.CommittedWriterReturn_holds⟩

#guard_axioms claim_two

end ProverX64V3Clmul.Runtime.Witness.Joint
