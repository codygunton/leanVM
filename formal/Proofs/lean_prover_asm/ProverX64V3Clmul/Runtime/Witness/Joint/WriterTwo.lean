import ProverX64V3Clmul.Runtime.Witness.Joint.WriterCut
import ProverAsm.Layout.X64.Build.D3.CommittedWriterTarget
import ProverX64V3Clmul.Runtime.Witness.Joint.FixedTogether
import ProverAsm.Witness.ColdLibHolds
import ProverAsm.Heavy

/-!
# C9.04: all premises hold together with a pool of two threads

**`writer_two`**: on `ColdLib.host2`, which has all pinned functions, `drain` and the pool's setup included, with the model allocator, all premises of C9.04 (`CommittedWriterReturn`) hold at one state: the cut at S3's end, directive 1856 of `prove_execution` (`WriterCut.sU`), from a start at 118 (`WriterStart.mK`). `TOPOLOGY` has two threads and the pool is set up. The stack is the one that a claim needs above the library's `B` bytes. **`writer_two_runs`**: so C9.04 says something there.

**What they do not show**: that a run of the prover comes to this state. The trace has no `KECCAK` block. With 512 blocks or fewer the code calls the trampoline itself (`cmp $513, %r12` at 1886), so the run from this state takes the inline call and not the dispatch.
-/

namespace ProverAsm.Witness.WriterCut

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.EntryProve ProverAsm.Witness.PlaceCells
open ProverAsm.Statement.Commit.X64
open ProverAsm.Witness.ColdLib ProverAsm.Witness.Place ProverAsm.Witness.Place.All
open ProverAsm.Witness.ColdFill (threads2)
open ProverAsm.Layout.X64.Build.S3 (c1856)

/-- **C9.04's premises**: the placements of the four functions, the build's start, the stacks, `drain`'s contract, the library alone on a thread, and the state at the cut, with `T` threads. -/
def WriterMet [Host] (rt : Runtime) (T k S S'' Sd : Nat) (a : BuildArgs) (st : MachineState) : Prop :=
  ∃ (σ : RtState) (pool wp cell tb : BitVec 64) (sc : Scratches) (m0 : MachineData) (g : Nat → BitVec 64) (kR kL kLin : Nat),
    Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k ∧ BuildPre rt S σ T pool wp cell tb sc proveBuildLoc a m0 ∧
    Placed ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code kR ∧ Placed ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code kL ∧
    Placed ProverX64V3Clmul.Keccak.WitnessXor.code kLin ∧ rt.budget ≤ S'' ∧ S'' + 2728 ≤ Sd ∧ Sd + 768 ≤ S ∧
    ProverAsm.Statement.Keccak.linearStack ≤ S'' + 1328 ∧ DrainSpecMachine rt Sd cell sc.off ∧ LoneLib rt (sc.tbs 0) ∧
    ProverAsm.Layout.X64.Build.T.AtT k m0 c1856 (ProverAsm.Layout.X64.Build.S3.PD none rt S σ T pool wp cell sc a k tb m0) g st

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- **C9.04's premises hold together with two threads.** -/
theorem writer_two : ∃ B k a st, WriterMet (wrt B) 2 k (B + 43152) (B + 39656) (B + 42384) a st ∧ TopologyAt 2 st.data.dmem ∧ a.blocks.size = 0 := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨B, Sw, h1, h2, -, ⟨k, hk⟩, hdk, -, hrc⟩ := ColdFill.library_together
  obtain ⟨kR, hR⟩ : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code k :=
    placed2 (f := KeccakGkr4.fRunClosure1Closure0) (Lists.in_KeccakGkr4 (List.mem_of_getElem? (show KeccakGkr4.fns[8]? = some KeccakGkr4.fRunClosure1Closure0 from rfl)))
  obtain ⟨kL, hL⟩ : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code k :=
    placed2 (f := KeccakGkr1.fClosure1Closure1) (Lists.in_KeccakGkr1 (List.mem_of_getElem? (show KeccakGkr1.fns[3]? = some KeccakGkr1.fClosure1Closure1 from rfl)))
  obtain ⟨kx, hx⟩ : ∃ k, Placed ProverX64V3Clmul.Keccak.WitnessXor.code k :=
    placed2 (f := Keccak1.fWitnessXor) (Lists.in_Keccak1 (List.mem_of_getElem? (show Keccak1.fns[3]? = some Keccak1.fWitnessXor from rfl)))
  have hb : (wrt B).budget = B := rfl
  have hl : ProverAsm.Statement.Keccak.linearStack ≤ 39656 + 1328 := by decide
  have hlone : LoneLib (wrt B) ((WarmProve.scW (startOf cellsAt)).tbs 0) := by
    have h := loneLib_of_contracts hrc.1 hdk.bcmp
    rw [WarmProve.tb_eq] at h
    exact h
  exact ⟨B, k, WriterStart.argsK, sU slotOf (startOf cellsAt) k, ⟨_, _, _, _, _, _, _, _, kR, kL, kx, hk, WriterStart.build_pre_two (B := B) (S := B + 43152) hostFacts2 threads2 (by omega) (by omega), hR, hL, hx, by omega, by omega, by omega,
    by omega, hrc.2.1 _ (by omega) (by omega), hlone, atU hostFacts2 threads2⟩, (readyU hostFacts2 threads2).1.1, rfl⟩

/-- **C9.04 applies there**: the run comes to the inline call (2008) or to the opening of the dispatch (1921), and from there to the return of the writer, or stops. -/
theorem writer_two_runs : ∃ k st, TopologyAt 2 st.data.dmem ∧ Eventually (step1 Host.exe) (fun e ↦ e.pc = Host.addrOf (k + 2008) ∨ e.pc = Host.addrOf (k + 1921)) st := by
  obtain ⟨B, k, a, st, ⟨σ, pool, wp, cell, tb, sc, m0, g, kR, kL, kLin, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩, hT, -⟩ := writer_two
  exact ⟨k, st, hT, (Deployment.C9.Target.CommittedWriterReturn_holds k (wrt B) _ σ 2 pool wp cell tb sc a m0 g st kR kL kLin _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12).2.mono
    fun _ h ↦ h.imp (·.1) (·.1)⟩

#guard_axioms writer_two
#guard_axioms writer_two_runs

end ProverAsm.Witness.WriterCut
