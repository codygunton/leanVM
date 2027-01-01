module

public import ProverAsm.Commit.X64.HoleHeld
public import ProverAsm.Transcript.X64Tier.AddScalar
public import ProverX64V3Clmul.Runtime.AllocAbortOf
import ProverAsm.Heavy

/-!
# `add_scalar` and the growth of the proof, with a refused allocation as their only stop

- `reserve_abort`: `do_reserve_and_handle` for the proof's bytes (`ReserveFull AllocAbort`), from the allocator's contracts.
- `AddScalarAbort`, `add_scalar_abort`: `add_scalar` for a proof shorter than `2 ^ 61` bytes. It leaves the hole alone: its contract holds for each runtime, so also for the one that holds the hole's unmapped bytes.
-/

namespace ProverAsm.Bus.X64.Products.Kit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Runtime ProverAsm.Commit.X64
open ProverAsm.Runtime.X64.ReserveFs (ReserveFull ReserveStop)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile

@[expose] public section

/-- **`add_scalar` returns with the hole left alone, or an allocation was refused.** -/
def AddScalarAbort [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ sponge proof openings h x, proof.length < 2 ^ 61 → SpecOrAbort (Kraken.label! addScalarSym) (AddScalarPre rt S σ sponge proof openings h x)
    fun m m' ↦ AddScalarPost rt S σ sponge proof openings h x m m' ∧ HoleKept m m'

end

public section

variable [Host] {rt : Runtime} {S Sr : Nat} {k kr kf : Nat}

/-- **The proof's growth.** -/
theorem reserve_abort (hr : Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kr) (hf : Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf)
    (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 80 ≤ S) : ReserveFull AllocAbort rt S := fun σ h m hm h1 h2 ↦
  ((ProverAsm.Runtime.X64.ReserveFs.reserve_grow_spec hr hf hmal hre hS).full σ h m hm h1 h2).mono fun _ hs ↦ hs.imp_right .of_stop

/-- **`add_scalar`** from the allocator's contracts and `duplex`'s. -/
theorem add_scalar_abort (hp : Placed ProverX64V3Clmul.Transcript.ProverStateAddScalar.code k) (hD : DuplexSpec)
    (hr : Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kr) (hf : Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf)
    (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 80 ≤ S) : AddScalarAbort rt S := by
  intro σ sponge proof openings h x hlen m ⟨⟨p1, p2, p3, p4, p5, p6, p7⟩, p8, p9, p10⟩
  have hF := holeSet_at p3
  have hA := ProverAsm.Transcript.X64Tier.AddScalar.add_scalar_allocIf hp hD
    (ProverAsm.Runtime.X64.ReserveFs.reserve_grow_spec hr hf (hmal.hold (H := holeSet σ m)) hre.hold hS True) (σ.hold (holeSet σ m)) sponge proof openings h x (fun _ ↦ hlen) m
    ⟨⟨p1, p2, p3.hold hF, proverStateAt_live holeSet_live p4, p5, fun q hq ho ↦ ho.elim (p6 q hq) (holeSet_some ?_), p7⟩, p8, p9, p10⟩
  · refine hA.mono fun s hs ↦ hs.imp (fun ⟨a, b, σ', pv, q1, q2, q3, q4, q5, q6, q7⟩ ↦ ?_) fun hs ↦ .of_stop (hs.2 trivial)
    obtain ⟨r, rfl, hr, hH⟩ := RtPostRel.unhold q1 hF
    refine ⟨a, b, ⟨r, pv, hr, proverStateAt_live holeSet_live.symm q2, fun b ↦ ?_, q4.imp_right fun hq b hb ↦ handed_unhold (hq b hb), fun q hq ho ↦ q5 q hq (.inl ho), q6, q7⟩, holeKept_of_held hH⟩
    have := q3 b
    rwa [holeSet_live, holeSet_live] at this
  · obtain ⟨r, hr, hin⟩ := hq
    obtain ⟨i, hi, rfl⟩ := range_offset hin
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact proverStateAt_mapped p4 i hi
    · exact ProverAsm.Transcript.X64Tier.BytesAt.mapped p8 i hi
    · refine ProverAsm.Transcript.X64Tier.BytesAt.mapped p10 i ?_
      rw [NativeProver.Transcript.length_toBytes]
      exact hi

end

#guard_axioms reserve_abort
#guard_axioms add_scalar_abort

end ProverAsm.Bus.X64.Products.Kit

