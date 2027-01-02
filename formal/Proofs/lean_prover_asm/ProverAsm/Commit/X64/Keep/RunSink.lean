module

public import ProverAsm.Commit.X64.Keep.RunFields
public import ProverAsm.Commit.X64.Keep.RunLater
public import ProverAsm.Commit.X64.Keep.PubAssemble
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
open ProverAsm.Contract.Commit (SinkStepsRealizedAt SinkWrites dispatchRo)
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle

@[expose] public section

section
variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Ss Sc Sx S0 : Nat} {P : Place} {cx : Ctx} {a : BitVec 64} {kc ka ki kk kq w : Nat}

/-- **The boundaries from the claim on hold after another claim's segment.** -/
theorem lateStable (hs : RunSite Ss P 4 cx a) (hF : Absorb.fsz ≤ Ss) :
    LateStable rt Ss Sc Sx S0 P cx a ka ki kq w := by
  intro c i m b st s s' M' _ hH hstep hM hkept hk hrt
  exact pubCall_stable hs.pre hs.ctx hs.place hF c i anyRt m b st s s' M' hH hstep hM hkept hk hrt

/-- **The runs from the claim on, under the machine's steps.** -/
theorem lateRun (hs : RunSite Ss P 4 cx a)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (hSx : Sx + Absorb.fsz ≤ Ss) {Sl : Nat} (hbl : rt.budget ≤ Sl) (hleaf : LeafHash.LeafHashSpecIn Sl)
    (hSl : leafHashStack Sl + Absorb.fsz ≤ Ss) (hb0 : rt.budget ≤ S0) (hHM : HashManySpecIn S0)
    (hS0 : Complete.fsz + hashManyStack S0 ≤ Sx) :
    LateRun Stp rt Ss Sc Sx S0 P cx a ka ki kq w := by
  intro c i m b st s σ₀ hb _ hA hsees
  rcases two_or_three hb with rfl | ⟨k, rfl⟩
  · exact sinkAt2_segR (σ := anyRt) hpa hpq hs.pre hs.image hs.ctx hs.place hs.frame hA hsees hbl hleaf hSl
      hSx hb0 hHM hS0 fun _ _ h ↦ h
  · exact sinkAtX_segR (σ := anyRt) (b := k + 3) (by omega) hpa hpq hs.pre hs.image hs.ctx hs.place hA hsees
      hSx hb0 hHM hS0 fun _ _ h ↦ h

/-- **What the sink writes of the job's bytes is off the read-only bytes of a dispatch**: it writes only the builder's
bytes, and the flags, which are in the arena. -/
theorem sinkWrites_read {Base : BitVec 64 × Nat → Prop} {H0 : List (BitVec 64 × Nat)}
    (hs : RunSite Ss P 4 cx a) :
    SinkWrites Ss P.readJ (dispatchRo P.T) (sinkL P (ctrWords P)) (· = lockWord P)
      (RunKnown Base H0 rt cx P a w) (runWr Ss P cx w) := by
  have off : ∀ q, P.keepJ q → ¬ dispatchRo P.T q := fun q hq ↦
    hs.pre.ro q (.inl hq)
  refine ⟨fun c i m b s q hq ↦ (runWr_keep hq).imp_left fun h ↦ ⟨readJ_of_keepJ h, off q h⟩, fun M γ s q h hq _ ↦ ?_,
    fun x q e hq ↦ ?_⟩
  · rcases sinkL_cases hq with ⟨y, hy, hin⟩ | hq
    · exact hs.pre.ro q (.inr ((runRep_flags hs h.1 hy).2 q hin))
    · exact off q hq
  · have e : x = lockWord P := e
    subst e
    have hk : P.keepJ q := merkleJ_hdr (hdr_of_sub (o := mbOnce) (n := 4) (by decide) hq)
    exact ⟨readJ_of_keepJ hk, off q hk⟩

/-- **The sink's code realizes the published claims' steps on the window `w`, the initializer's call split.** Its only stop
is that of `calloc`'s call (`hnull`). -/
theorem sinkStepsRealizedOnce_read (hs : RunSite Ss P 4 cx a)
    (ha : ∀ q, InRange a cx.G0 q → InHole q) (hK : RunCode rt Ss Sc kc ka ki kk)
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (hSx : Sx + Absorb.fsz ≤ Ss) {Sl : Nat} (hbl : rt.budget ≤ Sl) (hleaf : LeafHash.LeafHashSpecIn Sl)
    (hSl : leafHashStack Sl + Absorb.fsz ≤ Ss) (hb0 : rt.budget ≤ S0) (hHM : HashManySpecIn S0)
    (hS0 : Complete.fsz + hashManyStack S0 ≤ Sx) (hnull : ∀ st, ClaimNull (Once.boxCalls kk) st → Stp st) :
    SinkStepsRealizedAt Stp InHole (dispatchRo P.T) Host.exe rt Ss P.sink (P.readJobP cx a)
      P.readJ P.readHeap P.T (2 ^ (cx.sh.h - cx.sh.b - P.b))
      (P.firstRow w) cx.sh.b
      (blockRows P.N P.rate P.rw cx.sh.b P.lane)
      (sinkL P (ctrWords P)) (· = lockWord P) (runLab cx P a w) runL0
      (P.readPReady cx a w)
      (MerkleSame P.hdr P.Arena P.Free) := by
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
