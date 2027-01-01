import ProverAsm.Commit.X64.Ood.Entry.Producer
import ProverAsm.Commit.X64.Ood.Named
import ProverAsm.Heavy

/-!
# C5.07: the packet that the commitment leaves at 3748

`OodPacketAt3748`: `ood_sample`, inlined in `cpu::prove_execution` from directive 3677 to 3748, with what the opening reads later: the `ProverData`, the
claim, the transcript and the committed message.
-/

namespace Deployment.C5.Target

open NativeRustcX64 LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Compile
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Ood ProverAsm.Commit.X64.Ood.Entry
open ProverAsm.Contract.Commit.MleEvalPar
open ProverAsm.Statement.TranscriptTier (VecHdr)

/-- **C5.07, from the rooted state to the packet.** `m0` is the state at the commitment's start (3267), `m` the state at 3677, after the root was added
to the transcript (`AtOodHeld`). The run reaches 3748, or stops as `StopIf` says: for a short proof, few threads and sizes that `mle_eval_par`'s assertions take
(`ParFits`), at a failed allocation, a stop of `oodStage G`. `G` is the stage of `mle_eval_par`'s contract: for the placed code it is the list of
its allocations that may fail (`evalParCalls`). Inside `sample_vec` and the transcript's reserve the stage names the callee, not the call.

**Who gives the condition** at the real call: `ParFits` follows from `parFits_of` with `CommitSizes.logGe` (the layout's stack has at least `2 ^ 16`
words; `commitSizes_of_build` gives `CommitSizes` from the build). `FewThreads` is a fact about the machine: the system reports fewer than
`2 ^ 56` processors (`ProcessorsFew`, a premise), and `POOL`'s setup takes `T` from `TOPOLOGY`. The length of the proof is a premise here: no
theorem gives it.

At 3748 `OodStop` holds: the claim at offset zero with its point in a new block, the proof with one more scalar, and the `ProverData` with its live
blocks. The committed message has its words at its address, and the 168 bytes of the `ProverData` at 2720 are copied to 2192. The premises are the placed
code, the contracts of the callees, and the facts at 3267 and at 3677. -/
def OodPacketAt3748 [Host] : Prop :=
  ∀ (rt : Runtime) (S Sr : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
      (msg : List K) (sponge : Sponge) (proof : List UInt8) (pv : ProverAsm.Statement.TranscriptTier.VecHdr)
      (p : BitVec 64) (m0 m : MachineData) (k : Nat) (G : Stage),
    Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k →
    Sr + 8 ≤ S → ProverAsm.Statement.TranscriptTier.duplexStack + 8 ≤ S →
    ProverAsm.Transcript.X64Tier.SampleVec.CallSpec rt Sr →
    MleEvalParSpecNamed G rt Sr cell (sc.tbs 0) sc.off →
    ProverAsm.Statement.TranscriptTier.DuplexSpec → ProverAsm.Runtime.X64.ReserveFs.ReserveGrowSpec rt Sr →
    CommitPre rt S σ T pool wp cell sc proveCommitLoc msg m0 →
    OodEntry S σ T pool wp cell sc msg sponge proof pv p m0 →
    ProverAsm.Commit.X64.Ood.Entry.AtOodHeld rt S σ T pool wp cell sc msg sponge proof pv m0 m →
    Eventually (step1 Host.exe) (fun st => StopIf (oodStage G)
        (proof.length + 32 < 2 ^ 61 ∧ FewThreads T ∧ ParFits msg.length (proveCommitLoc.logN m0)) ⟨m, Host.addrOf (k + 3677)⟩ st ∨
      st.pc = Host.addrOf (k + 3748) ∧
      OodStop rt S σ T pool wp cell sc msg sponge proof m0 st.data ∧
      KsAt st.data.dmem (proveCommitLoc.msg m0) msg ∧
      ∀ i < 168, st.data.dmem.get? (frameAt m 2192 + BitVec.ofNat 64 i) =
        m.dmem.get? (frameAt m 2720 + BitVec.ofNat 64 i)) ⟨m, Host.addrOf (k + 3677)⟩

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 σ' σe : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {msg : List K}
  {sponge sponge' : Sponge} {proof proof' : List UInt8} {pv : VecHdr} {p : BitVec 64} {m0 m d : MachineData} {lines : Nat → BitVec 64 × Nat}
  {buf : BitVec 64} {cap : Nat}

/-- **A held byte off the stack, the pool's memory and the frame keeps its value to `ood_sample`'s end**, from the commitment's start `m0` through the
state `m` at 3677 to `d` at 3748. -/
theorem held_to_end (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0)
    (a : After rt S σ0 T pool wp cell sc pv m0 σ' lines (buf, cap) m)
    (hpost : OodPostAt rt S σ' σe T pool wp cell { sc with lines := lines } proveOodLoc sponge' proof' buf cap msg m d) {q : BitVec 64}
    (hq : Held σ0 T sc pv m0 q) (hoff : ¬ scratchRet m0 S q ∧ ¬ (PoolMem pool wp T m0.dmem q ∨ 2 ≤ T ∧ LateMem σ0 T sc.tbs q) ∧
      ¬ Fragment.InFrag m0 2888 q) : d.dmem.get? q = m0.dmem.get? q := by
  obtain ⟨_, _, _, _, -, -, -, -, hs, -⟩ := hpost
  have hsome := a.some hq
  have hnone : ¬ (m.dmem.get? q).isNone := not_none_of_some hsome
  have hfa : ∀ o, frameAt m o = frameAt m0 o := fun o => by unfold frameAt; rw [a.rsp]
  have hslot : ∀ {o n : Nat}, o + n ≤ 2888 → ¬ InRange (frameAt m o) n q := fun {o n} hon hx =>
    hoff.2.2 (e.frame.inFrag_slot hon (by rwa [hfa] at hx))
  refine (hs q ?_).trans (a.get hq hoff)
  rintro ((hx | hx | hx | hx | ⟨i, hi, hx⟩ | hx | hx) | ⟨r, hr, hx⟩ | ⟨r, hr, hx⟩)
  · unfold scratch at hx
    rw [a.rsp] at hx
    exact hoff.1 (ProverAsm.Transcript.X64Tier.InRange.mono hx (Nat.le_add_right _ _))
  · exact a.own hq hx
  · exact hnone hx
  · exact hoff.2.1 (pool_back a.rt hx)
  · exact a.regions hq (inScratch_regions hi hx)
  · exact a.own hq hx
  · exact hnone hx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact hslot (o := 960) (n := 288) (by decide) hx
    · exact a.new hq hx
    · exact hslot (o := 2360) (n := 56) (by decide) hx
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    exact hslot ((by decide : ∀ s ∈ [(320, 24), (480, 40), (1344, 24), (2192, 168), (2416, 16)], s.1 + s.2 ≤ 2888) s hs) hx

/-- **The committed message at `ood_sample`'s end** has its words, at the address that the commitment read them from. -/
theorem message_to_end (hS : 8 ≤ S) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) (a : After rt S σ0 T pool wp cell sc pv m0 σ' lines (buf, cap) m)
    (hpost : OodPostAt rt S σ' σe T pool wp cell { sc with lines := lines } proveOodLoc sponge' proof' buf cap msg m d) :
    KsAt d.dmem (proveCommitLoc.msg m0) msg := by
  have hmem : msgR m0 msg ∈ heldR sc m0 msg := List.mem_cons_self
  obtain ⟨-, -, -, hRt, -, -, -, -, -, -, hks, -⟩ := id h
  refine ⟨hks.1, fun i hi => (held_to_end e a hpost ?_ ?_).trans (hks.2 i hi)⟩ <;> rw [ks_length] at hi
  · exact held_reg h e hmem (ProverAsm.Transcript.X64Tier.inRange_add _ hi)
  · exact reg_off hRt.1 hS e hmem (ProverAsm.Transcript.X64Tier.inRange_add _ hi)

end

theorem OodPacketAt3748_holds [Host] : OodPacketAt3748 := by
  rintro rt S Sr σ T pool wp cell sc msg sponge proof pv p m0 m k G hp hSr hDS hsv hmle hDup hRS h e ⟨σ', lines, buf, cap, hpre, ha, hho, hw, hdat⟩
  have hS : 8 ≤ S := by omega
  refine (ood_runNamed (sc := { sc with lines := lines }) hp hS hSr hDS hsv hmle hDup hRS hpre).mono fun _ hs => ?_
  rcases hs with ⟨hpc, hend⟩ | hs
  · obtain ⟨_, hpost, hmore, -⟩ := id hend
    exact .inr ⟨hpc, ood_stop hS h e hpre ha hho hw hdat hend, message_to_end hS h e ha hpost, hmore.data⟩
  · refine .inl (hs.weaken fun ⟨h1, h2, h3⟩ => ⟨?_, h2, ?_⟩)
    · rw [List.length_append, ProverAsm.Commit.X64.Finish.length_digestBytes]
      exact h1
    · rw [show proveOodLoc.logN m = proveCommitLoc.logN m0 from hw.1]
      exact h3

#guard_axioms held_to_end
#guard_axioms message_to_end
#guard_axioms OodPacketAt3748_holds

end Deployment.C5.Target
