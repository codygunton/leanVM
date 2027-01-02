module

public import ProverAsm.Bus.X64.BalanceCallees.Send
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Fence
public import ProverX64V3Clmul.Runtime.AllocAbort
import ProverX64V3Clmul.Runtime.AllocAbortOf
import ProverAsm.Heavy

/-!
# `ProverState::send` leaves the hole alone, and ends only at a refused allocation

`SendPost` does not say that the call keeps the hole. Its contract holds for every runtime, so it does: `send_ends` takes it at the runtime that keeps the hole's unmapped bytes (`Runtime.fence`). `ReallocSpec.fence` is the
contract of `realloc` there.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ τ : RtState} {H G Rel : BitVec 64 → Prop} {m m' : MachineData}

/-- `RtPost.of_fence` for a call that takes blocks back. -/
theorem RtPostRel.of_fence (hn : ∀ p, H p → (m.dmem.get? p).isNone) (h : RtPostRel (rt.fence H) S (σ.guard H) τ G Rel m m') :
    ∃ σ', τ = σ'.guard H ∧ RtPostRel rt S σ σ' G Rel m m' ∧ ∀ p, H p → (m'.dmem.get? p).isNone := by
  obtain ⟨hsv, ⟨⟨σ', rfl, hi⟩, hn'⟩, hl, hso, hown, hg, hth⟩ := h
  obtain ⟨h1, h2⟩ := apart_guard hl hg
  refine ⟨σ', rfl, ⟨⟨hsv.1, fun p hp hs ↦ hsv.2 p (fun h ↦ ?_) hs⟩, hi, h1, fun p hp ↦ hso p fun h ↦ hp ?_, fun p h ↦ ?_, h2, hth⟩, hn'⟩
  · rcases h with (h | h) | h
    · exact hp (.inl h)
    · rw [Option.isNone_iff_eq_none.mp (hn p h)] at hs
      cases hs
    · exact hp (.inr h)
  · rcases h with (h | h) | h
    · exact .inl h
    · exact .inr (.inr (.inr (hn p h)))
    · exact .inr h
  · rcases hown p (.inl h) with (h | h) | h
    · exact .inl h
    · exact .inr (.inl (hn p h))
    · exact .inr h

end

theorem ReallocSpec.fence [Host] {rt : Runtime} {S : Nat} {H : BitVec 64 → Prop} (h : ReallocSpec rt S) (hH : ∀ p, H p → InHole p) : ReallocSpec (rt.fence H) S := by
  intro τ n0 m ⟨hpre, h1⟩
  obtain ⟨σ, rfl, hpre, hn⟩ := hpre.of_fence
  refine (h σ n0 m ⟨hpre, h1⟩).mono fun st ⟨e1, e2, ⟨σ', ha, hk⟩, e3⟩ ↦ ⟨e1, e2, ⟨σ'.guard H, ?_, hk⟩, e3⟩
  refine ha.imp (fun ⟨h0, h3, h4⟩ ↦ ⟨h0, h3.fence hH hn hk, h4⟩) fun ⟨h0, h3, ⟨h5, h6, h7⟩, h8, h9, h10⟩ ↦ ⟨h0, h3.fence hH hn hk, ⟨h5, h6, fun i hi ↦ ?_⟩, h8, h9, h10⟩
  obtain ⟨q1, q2, q3⟩ := h7 i hi
  exact ⟨q1.imp_left .inl, RtState.not_guard (fun p hp ↦ hk p (hH p hp) (hn p hp)) (h5 i hi) q2, q3⟩

end

end ProverAsm.Runtime

namespace ProverAsm.Bus.X64.BalanceCallees.Send

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier ProverAsm.Contract.Bus.BalanceCallees
open ProverX64V3Clmul.Runtime (SpecOrAbort AllocAbort)

public section

/-- **`send` returns, with the hole left alone, or ends at a refused allocation**, for a proof shorter than `2 ^ 61` bytes. -/
theorem send_ends [Host] {k kr kf S Sr : Nat} (hp : Placed ProverX64V3Clmul.Transcript.ProverStateSend.code k) (hpr : Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kr)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf) {rt : Runtime} (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 128 ≤ S)
    (σ : RtState) (sponge : LeanVM.Protocol.Compile.Sponge) (proof : List UInt8) (openings : List (List UInt8)) (h : PsHeap) (bs : List UInt8) (hl : proof.length < 2 ^ 61) :
    SpecOrAbort (Kraken.label! sendLabel) (SendPre rt S σ sponge proof openings h bs) fun m m' ↦ SendPost rt S σ sponge proof openings h bs m m' ∧ HoleKept m m' := by
  intro m hpre
  let H : BitVec 64 → Prop := fun p ↦ InHole p ∧ (m.dmem.get? p).isNone
  have hH : ∀ p, H p → InHole p := fun _ h ↦ h.1
  have hn : ∀ p, H p → (m.dmem.get? p).isNone := fun _ h ↦ h.2
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h8, h9⟩ := hpre
  have hmap : ∀ p, InRegions [(reg m .rdi, psSize), (reg m .rsi, 24)] p → ¬ (σ.guard H).own p := fun p hq ↦ by
    refine RtState.not_guard hn ?_ (h6 p hq)
    obtain ⟨r, hr, hq⟩ := hq
    rcases List.mem_cons.mp hr with rfl | hr
    · exact (ProverAsm.Transcript.X64Tier.ProverStateAt.mapped h4 _ List.mem_cons_self).isSome_of_inRange hq
    · obtain rfl := List.mem_singleton.mp hr
      have hx : Mapped m.dmem (reg m .rsi) 24 := fun i hi ↦ by rw [h9 i (by rw [h8]; exact hi)]; rfl
      exact hx.isSome_of_inRange hq
  have hrun := send_allocIf (q := True) (S := S) (rt := rt.fence H) hp (ProverAsm.Runtime.X64.ReserveFs.reserve_grow_spec (S := Sr + 80) hpr hpf (hmal.fence hH) (hre.fence hH) (Nat.le_refl _) True) (by omega)
    (σ.guard H) sponge proof openings h bs (fun _ ↦ hl) m ⟨⟨h1, h2, h3.fence hn, h4, h5, hmap, h7⟩, h8, h9⟩
  refine hrun.mono fun st' hs ↦ hs.imp (fun ⟨hpc, hsp, hq⟩ ↦ ⟨hpc, hsp, ?_⟩) fun hs ↦ .of_stop (hs.2 trivial)
  obtain ⟨τ, pv, k1, k2, k3, k4, k5, k6, k7⟩ := hq
  obtain ⟨σ', rfl, k1, hn'⟩ := k1.of_fence hn
  refine ⟨⟨σ', pv, k1, k2, k3, k4.imp_right fun k4 b hb ↦ ?_, fun p hq ho ↦ k5 p hq (.inl ho), k6, k7⟩, fun p hq hu ↦ hn' p ⟨hq, hu⟩⟩
  obtain ⟨q1, q2, q3⟩ := k4 b hb
  refine ⟨q1, q2, fun i hi ↦ ?_⟩
  obtain ⟨r1, r2, r3⟩ := q3 i hi
  exact ⟨r1.elim (fun h ↦ h.elim .inl fun h ↦ .inr (.inl (hn _ h))) .inr, fun ho ↦ r2 (.inl ho), r3⟩

#guard_axioms send_ends

end

end ProverAsm.Bus.X64.BalanceCallees.Send
