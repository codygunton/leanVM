module

public import ProverAsm.Commit.X64.Keep.RunFields
public import ProverAsm.Commit.X64.Keep.RunLater
public import ProverAsm.Commit.X64.Keep.PubAssemble
public import ProverAsm.Commit.X64.Keep.PoolOff
import ProverAsm.Heavy

/-!
# The Merkle sink's code meets the contract with the split initializer

`lateRun`: the runs from the claim on under the machine's steps (`sinkAt2_segR`, `sinkAtX_segR`).
`sinkStepsRealizedOnce_read`: `sinkCodeStepsOnce_read` with these runs. `lateStable`: the boundaries from the claim on
hold after another claim's segment (`pubCall_stable`). `sinkWrites_read`: the sink writes no byte that only the code of
a dispatch reads (`SinkWrites`).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Keccak
open ProverAsm.Keccak.X64 (HashManySpecIn)
open ProverAsm.Contract.Commit (SinkStepsRealizedOnceTo SinkWrites dispatchRo)
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle

@[expose] public section

section
variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Ss Sc Sx S0 : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData} {pin : JPins} {cx : Ctx} {a : BitVec 64} {kc ka ki kk kq w : Nat}

/-- **The boundaries from the claim on hold after another claim's segment.** -/
theorem lateStable (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 4 pin cx a) (hF : Absorb.fsz ≤ Ss) :
    LateStable rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w := by
  obtain ⟨σp, dp, hps⟩ := hs.pins
  intro c i m b st s s' M' _ hH hstep hM hkept hk hrt
  exact pubCall_stable hs.pre hs.stack hps hs.ctx hs.place hF c i σ0 m b st s s' M' hH hstep hM hkept hk hrt

/-- **The runs from the claim on, under the machine's steps.** -/
theorem lateRun (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 4 pin cx a)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (hSx : Sx + Absorb.fsz ≤ Ss) {Sl : Nat} (hbl : rt.budget ≤ Sl) (hleaf : LeafHash.LeafHashSpecIn Sl)
    (hSl : leafHashStack Sl + Absorb.fsz ≤ Ss) (hb0 : rt.budget ≤ S0) (hHM : HashManySpecIn S0)
    (hS0 : Complete.fsz + hashManyStack S0 ≤ Sx) :
    LateRun Stp rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w := by
  obtain ⟨σp, dp, hps⟩ := hs.pins
  intro c i m b st s σ₀ hb _ hA hsees
  rcases two_or_three hb with rfl | ⟨k, rfl⟩
  · exact sinkAt2_segR (σ := σ0) hpa hpq hs.pre hs.stack hs.image hps hs.ctx hs.place hs.frame hA hsees hbl hleaf hSl
      hSx hb0 hHM hS0 fun _ _ h ↦ h
  · exact sinkAtX_segR (σ := σ0) (b := k + 3) (by omega) hpa hpq hs.pre hs.stack hs.image hps hs.ctx hs.place hA hsees
      hSx hb0 hHM hS0 fun _ _ h ↦ h

/-- **What the sink writes of the job's bytes is off the read-only bytes of a dispatch**: it writes only the builder's
bytes, and the flags, which are in the arena. -/
theorem sinkWrites_read {Base : BitVec 64 × Nat → Prop} {H0 : List (BitVec 64 × Nat)}
    (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 4 pin cx a) :
    SinkWrites Ss (readJ m0 4 pin) (dispatchRo T) (sinkL m0 (ctrWords m0 pin)) (· = lockWord m0)
      (RunKnown Base H0 rt cx σ0 T sc m0 pin a w) (runWr Ss σ0 m0 msg pin cx w) := by
  obtain ⟨σp, dp, hps⟩ := hs.pins
  have off : ∀ q, keepJ m0 4 pin q → ¬ dispatchRo T q := fun q hq ↦
    src_ro hs.pre (keepJ_src hs.pre hs.stack hps hq)
  refine ⟨fun c i m b s q hq ↦ (runWr_keep hq).imp_left fun h ↦ ⟨readJ_of_keepJ h, off q h⟩, fun M γ s q h hq _ ↦ ?_,
    fun x q e hq ↦ ?_⟩
  · rcases sinkL_cases hq with ⟨y, hy, hin⟩ | hq
    · exact src_ro hs.pre (.inr ((runRep_flags hs h.1 hy).2 q hin).1)
    · exact off q hq
  · have e : x = lockWord m0 := e
    subst e
    have hk : keepJ m0 4 pin q := merkleJ_hdr (hdr_of_sub (o := mbOnce) (n := 4) (by decide) hq)
    exact ⟨readJ_of_keepJ hk, off q hk⟩

/-- **The sink's code realizes the published claims' steps on the window `w`, the initializer's call split.** Its only stop
is that of `calloc`'s call (`hnull`). -/
theorem sinkStepsRealizedOnce_read (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 4 pin cx a)
    (ha : ∀ q, InRange a cx.G0 q → InHole q) (hK : RunCode rt Ss Sc kc ka ki kk)
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (hSx : Sx + Absorb.fsz ≤ Ss) {Sl : Nat} (hbl : rt.budget ≤ Sl) (hleaf : LeafHash.LeafHashSpecIn Sl)
    (hSl : leafHashStack Sl + Absorb.fsz ≤ Ss) (hb0 : rt.budget ≤ S0) (hHM : HashManySpecIn S0)
    (hS0 : Complete.fsz + hashManyStack S0 ≤ Sx) (hnull : ∀ st, ClaimNull (Once.boxCalls kk) st → Stp st) :
    SinkStepsRealizedOnceTo Stp InHole (dispatchRo T) Host.exe rt Ss (keepSink m0) (readJobP cx σ0 T sc 4 m0 msg pin a)
      (readJ m0 4 pin) (readHeap 4 m0 pin) T (2 ^ (cx.sh.h - cx.sh.b - pin.b))
      (keepArgs m0 msg pin.b w pin.buf).firstRow cx.sh.b
      (blockRows (codeLogOf m0) (proveCommitLoc.rate m0) (rwOf m0) cx.sh.b (keepArgs m0 msg pin.b w pin.buf).lane)
      (sinkL m0 (ctrWords m0 pin)) (· = lockWord m0) (runLab cx σ0 T sc 4 m0 pin a w) runL0
      (readPReady cx σ0 T sc 4 m0 msg pin a w)
      (MerkleSame (frameAt m0 1344) (keepArena σ0 T sc 4 m0 pin) (keepFree T sc)) := by
  intro Base H0
  refine ⟨_, _, _, _, _, _, _, _, _, ?_, sinkWrites_read (Base := Base) (H0 := H0) hs, sinkCodeStepsOnce_read hs ha hK
    (lateRun hs hK.pa hpq hSx hbl hleaf hSl hb0 hHM hS0)
    (lateStable hs (Nat.le_trans (Nat.le_add_left _ _) hSl)) hnull⟩
  intro c i
  rw [runSegs_length]
  decide

end

end

#guard_axioms lateStable
#guard_axioms lateRun
#guard_axioms sinkWrites_read
#guard_axioms sinkStepsRealizedOnce_read

end ProverAsm.Commit.X64.Keep
