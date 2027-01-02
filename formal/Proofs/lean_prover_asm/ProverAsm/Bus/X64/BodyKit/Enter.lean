module

public import ProverAsm.Bus.X64.BodyKit.Frame
public import ProverAsm.Witness.X64.FromCommitted.Past
import ProverAsm.Heavy

/-!
# A body's first cut

`Home.enter`: after the prologue, which writes only the call's stack and pushes the six registers, the body keeps what each later cut does (`KeptAt`). It holds the caller's blocks `blocks`, which it may take.
-/

namespace ProverAsm.Bus.X64.BodyKit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut
open ProverAsm.Witness.X64.FromCommitted (QuietStep.refl)

public section

variable [LocalArea] [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 m : MachineData} {f : Nat}

/-- **After the prologue.** -/
theorem Home.enter (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (hsp : rspOf m = rspOf m0 - BitVec.ofNat 64 f) (hdf : m.df = false) (hsv : Saved (rbpSlots m0) m0 m.dmem)
    (hk : Kept m0.dmem m.dmem) (hs : SameOutside m0.dmem m.dmem (scratch m0 S)) (hn : blocks.Nodup) : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ sc.lines blocks m := by
  have h1 := H.rsp
  have sub : ∀ {q}, scratch m0 S q → scratchRet m0 S q := fun h ↦ H.stkR.mpr (by have := H.stk.mp h; omega)
  have hrt : RtAt rt σ m0.dmem := ⟨H.rt.2.1, H.rt.2.2.1, H.rt.2.2.2.2.1⟩
  have pb : ∀ {q}, scratch m0 S q → ¬ PoolByte σ T pool wp cell sc m0 q := fun h hx ↦ (H.poolByte hx).1 (sub h)
  have hD : DispatchRt rt σ σ pool wp cell T sc blocks sc.lines m0 m0 := by
    have h0 := (QuietStep.refl (T := T) (p := pool) (wp := wp) (cell := cell) (sc := sc) hrt).dispatchRt (m := m0) (m' := m0) H.ready
    exact ⟨h0.1, fun b hb h1 _ ↦ h0.2.1 b hb h1 List.not_mem_nil, h0.2.2.1, h0.2.2.2.1, fun i hi p hp ↦ .inl (.inr (.inr ⟨i, hi, hp⟩)), fun b hb hn ↦ absurd hb hn, fun p hp ↦ .inl hp, rfl, rfl⟩
  have hD' := hD.keep hk hs (fun q hq ↦ ⟨fun ho ↦ (H.stk_rt (sub hq)).2 (.inl ho), fun hx ↦ pb hq (hx.imp_right .inr |>.elim .inl .inr)⟩) (fun l hl i hi hx ↦ H.rt.2.2.2.2.2 l hl i hi (sub hx))
    fun q ⟨i, _, hi, hq⟩ hx ↦ pb hx (.inr (.inl (.inl ⟨i, hi, .inr hq⟩)))
  refine ⟨hsp, hdf, hsv, ?_, hD', H.task0.of_agree fun i hi ↦ hs _ fun hx ↦ ?_, HoleKept.of_sameOutside hs fun q hq ↦ (H.stk_rt (sub hq)).1, fun q hq ↦ hs q fun hx ↦ hq (.inl (.inl hx)),
    fun q _ hm ↦ hk q hm, fun b hb _ ↦ .inl hb, fun b hb hx ↦ ?_, ownOk_of H (own := blocks) hD'.1.2.1 H.live hn fun b hb q hq ↦ .inr ⟨b, hb, hq⟩⟩
  · unfold retOf
    show Int64.ofBitVec (BitVec.ofInt 64 ((Mem.loadInt m.dmem (rspOf m0) 8).getD 0)) = Int64.ofBitVec (BitVec.ofInt 64 ((Mem.loadInt m0.dmem (rspOf m0) 8).getD 0))
    rw [loadInt_congr fun i hi ↦ hs _ fun hx ↦ by have := H.stk.mp hx; rw [toNat_add_ofNat _ _ (by omega)] at this; omega]
  · obtain rfl : i = 0 := by omega
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hx
    exact H.taskOff.1 (sub hx)
  · obtain ⟨i, hi, e⟩ := List.mem_map.mp hx
    have hl := (H.rt.2.2.1.2.2 b (H.live b hb)).2.2.2.2.1
    have h0 : InRange b.1 b.2 b.1 := by unfold InRange; rw [BitVec.sub_self]; exact hl
    exact H.scr b.1 (line_region (List.mem_range.mp hi) (e ▸ h0)) ⟨b, List.mem_append_right _ hb, h0⟩

end

#guard_axioms Home.enter

end ProverAsm.Bus.X64.BodyKit
