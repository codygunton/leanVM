module

public import ProverAsm.Bus.X64.BalanceCallees.SendHole
public import ProverAsm.Transcript.X64Tier.AddScalar
import ProverX64V3Clmul.Runtime.AllocAbortOf
import ProverAsm.Heavy

/-!
# `ProverState::add_scalar` leaves the hole alone, and ends only at a refused allocation

As `SendHole.lean` for `send`: the contract holds for the runtime that keeps the hole's unmapped bytes (`Runtime.fence`).
-/

namespace ProverAsm.Bus.X64.BalanceCallees.Scalar

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Runtime (SpecOrAbort AllocAbort)

public section

/-- **`add_scalar` returns, with the hole left alone, or ends at a refused allocation**, for a proof shorter than `2 ^ 61` bytes. -/
theorem add_scalar_ends [Host] {k kr kf Sr : Nat} (hp : Placed ProverX64V3Clmul.Transcript.ProverStateAddScalar.code k) (hD : DuplexSpec)
    (hpr : Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kr) (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf) {rt : Runtime} (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr)
    (σ : RtState) (sponge : LeanVM.Protocol.Compile.Sponge) (proof : List UInt8) (openings : List (List UInt8)) (h : PsHeap) (x : LeanVM.Parameters.E) (hl : proof.length < 2 ^ 61) :
    SpecOrAbort (Kraken.label! addScalarSym) (AddScalarPre rt (Sr + 80) σ sponge proof openings h x) fun m m' ↦ AddScalarPost rt (Sr + 80) σ sponge proof openings h x m m' ∧ HoleKept m m' := by
  intro m hpre
  let H : BitVec 64 → Prop := fun p ↦ InHole p ∧ (m.dmem.get? p).isNone
  have hH : ∀ p, H p → InHole p := fun _ h ↦ h.1
  have hn : ∀ p, H p → (m.dmem.get? p).isNone := fun _ h ↦ h.2
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h8, h9, h10⟩ := hpre
  have hmap : ∀ p, InRegions [(reg m .rdi, psSize), (ProverAsm.Statement.TranscriptTier.rcAddr, rcSize), (reg m .rsi, scalarSize)] p → ¬ (σ.guard H).own p := fun p hq ↦ by
    refine RtState.not_guard hn ?_ (h6 p hq)
    obtain ⟨r, hr, hq⟩ := hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (ProverAsm.Transcript.X64Tier.ProverStateAt.mapped h4 _ List.mem_cons_self).isSome_of_inRange hq
    · have hx : Mapped m.dmem ProverAsm.Statement.TranscriptTier.rcAddr rcSize := ProverAsm.Transcript.X64Tier.BytesAt.mapped h8
      exact hx.isSome_of_inRange hq
    · have hx : Mapped m.dmem (reg m .rsi) scalarSize := fun i hi ↦ ProverAsm.Transcript.X64Tier.BytesAt.mapped h10 i (by rw [NativeProver.Transcript.length_toBytes]; exact hi)
      exact hx.isSome_of_inRange hq
  have hrun := ProverAsm.Transcript.X64Tier.AddScalar.add_scalar_allocIf (q := True) hp hD (ProverAsm.Runtime.X64.ReserveFs.reserve_grow_spec (S := Sr + 80) hpr hpf (hmal.fence hH) (hre.fence hH) (Nat.le_refl _) True)
    (σ.guard H) sponge proof openings h x (fun _ ↦ hl) m ⟨⟨h1, h2, h3.fence hn, h4, h5, hmap, h7⟩, h8, h9, h10⟩
  refine hrun.mono fun st' hs ↦ hs.imp (fun ⟨hpc, hsp, hq⟩ ↦ ⟨hpc, hsp, ?_⟩) fun hs ↦ .of_stop (hs.2 trivial)
  obtain ⟨τ, pv, k1, k2, k3, k4, k5, k6, k7⟩ := hq
  obtain ⟨σ', rfl, k1, hn'⟩ := k1.of_fence hn
  refine ⟨⟨σ', pv, k1, k2, k3, k4.imp_right fun k4 b hb ↦ ?_, fun p hq ho ↦ k5 p hq (.inl ho), k6, k7⟩, fun p hq hu ↦ hn' p ⟨hq, hu⟩⟩
  obtain ⟨q1, q2, q3⟩ := k4 b hb
  refine ⟨q1, q2, fun i hi ↦ ?_⟩
  obtain ⟨r1, r2, r3⟩ := q3 i hi
  exact ⟨r1.elim (fun h ↦ h.elim .inl fun h ↦ .inr (.inl (hn _ h))) .inr, fun ho ↦ r2 (.inl ho), r3⟩

#guard_axioms add_scalar_ends

end

end ProverAsm.Bus.X64.BalanceCallees.Scalar
