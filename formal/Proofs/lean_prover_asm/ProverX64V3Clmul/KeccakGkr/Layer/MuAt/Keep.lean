module

public import ProverX64V3Clmul.KeccakGkr.Layer.MuAt.Entry

/-!
# `mu_at`: what the steps after `powers` keep

After `powers`' return, each step writes only `Safe` bytes: the sums' 384 bytes in the frame
(from 32), the frame's return slot of its calls (its first 8 bytes), `out`, and the stack below the
frame (a callee's). `Mid.keep`: `Mid` holds after such a step.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.MuAt

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.FieldE
open ProverX64V3Clmul.Field.Powers ProverX64V3Clmul.KeccakGkr

@[expose] public section

/-- The bytes a step after `powers` may write. -/
def Safe [Kraken.Labels] (S : Nat) (m0 : MachineData) (p : BitVec 64) : Prop :=
  InRange (fa m0 32) 384 p ∨ InRange (fa m0 0) 8 p ∨ InRange (reg m0 .rdi) 384 p ∨
    (scratch m0 (Tt S) p ∧ p.toNat < (base m0).toNat)

end

public section

variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {s : F192} {m0 d d' : MachineData}

/-- A frame byte off the sums and the return slot is not `Safe`. -/
theorem fa_not_safe (P : MuAtPre rt S σ s m0) {o : Nat}
    (ho : 8 ≤ o ∧ o < 32 ∨ 416 ≤ o ∧ o < 440) : ¬ Safe S m0 (fa m0 o) := by
  have hT := P.T
  have htop := P.top
  have hb := base_toNat P
  have hfa := fa_toNat P (o := o) (by omega)
  simp only [Tt, muFrame, powersFrame] at hT
  rintro (h | h | h | ⟨-, h⟩)
  · rw [inRange_iff (by rw [fa_toNat P (by omega)]; omega), fa_toNat P (by omega), hfa] at h
    omega
  · rw [inRange_iff (by rw [fa_toNat P (by omega)]; omega), fa_toNat P (by omega), hfa] at h
    omega
  · exact area_not_stack P P.out h (fa_scratchRet P (by omega))
  · rw [hfa, hb] at h
    omega

/-- An area's byte, apart from `out`, is not `Safe`. -/
theorem area_not_safe (P : MuAtPre rt S σ s m0) {a q : BitVec 64} {n : Nat}
    (h : Area (S + muFrame) σ m0 a n) (hap : Apart (reg m0 .rdi) 384 a n) (hq : InRange a n q) :
    ¬ Safe S m0 q := by
  rintro (h' | h' | h' | ⟨h', -⟩)
  · exact area_not_fa P h hq (by decide) h'
  · exact area_not_fa P h hq (by decide) h'
  · have hn1 := P.out.2.1
    have hn2 := h.2.1
    unfold NoWrap at hn1 hn2
    unfold Apart at hap
    rw [inRange_iff hn1] at h'
    rw [inRange_iff hn2] at hq
    omega
  · exact area_not_stack P h hq (scr h')

/-- A GOT slot's byte is not `Safe`. -/
theorem got_not_safe (P : MuAtPre rt S σ s m0) {l : Label} (hl : l ∈ runtimeSyms) {i : Nat}
    (hi : i < 8) : ¬ Safe S m0 (gotAddr l + BitVec.ofNat 64 i) := by
  have hg := P.rt.2.2.2.2.2 l hl i hi
  rintro (h | h | h | ⟨h, -⟩)
  · exact hg (fa_range_scratchRet P (by decide) h)
  · exact hg (fa_range_scratchRet P (by decide) h)
  · exact P.outGot l hl i hi h
  · exact hg (scr h)

/-- A `Safe` byte was not the runtime's at the entry, and was mapped. -/
theorem safe_solid (P : MuAtPre rt S σ s m0) {p : BitVec 64} (h : Safe S m0 p) :
    ¬ σ.own p ∧ (m0.dmem.get? p).isSome = true := by
  rcases h with h | h | h | ⟨h, -⟩
  · have := fa_range_scratchRet P (by decide) h
    exact ⟨P.rt.2.2.2.1 _ this, stack_mapped P this⟩
  · have := fa_range_scratchRet P (by decide) h
    exact ⟨P.rt.2.2.2.1 _ this, stack_mapped P this⟩
  · rw [inRange_eq h]
    exact ⟨P.out.2.2.2 _ h, P.out.1 _ h⟩
  · exact ⟨P.rt.2.2.2.1 _ (scr h), stack_mapped P (scr h)⟩

/-- **A step that writes only `Safe` bytes** extends the run's `Frame`. -/
theorem frame_ext (P : MuAtPre rt S σ s m0) {σc : RtState}
    (fr : Frame rt σ σc (Wr S σ m0) (fun _ ↦ False) m0 d) (hk : Kept d.dmem d'.dmem)
    {W : BitVec 64 → Prop} (hw : SameOutside d.dmem d'.dmem W) (hW : ∀ p, W p → Safe S m0 p) :
    Frame rt σ σc (Wr S σ m0) (fun _ ↦ False) m0 d' := by
  refine (fr.trans (Frame.of_same ⟨fr.2.1, fr.2.2.1, fr.2.2.2.2.2.1⟩ hk hw (fun p hp ho ↦ ?_)
    fun l hl i hi hp ↦ got_not_safe P hl hi (hW _ hp))).mono (fun p hp ↦ ?_) fun _ h ↦ h.elim id id
  · obtain ⟨h1, h2⟩ := safe_solid P (hW p hp)
    rcases own_fresh' fr ho with h | h
    · exact h1 h
    · exact not_isNone_of_isSome h2 h
  · rcases hp with hp | hp
    · exact hp
    · rcases hW p hp with h | h | h | ⟨h, -⟩
      · exact .inl (.inl (fa_range_scratch P (by decide) h))
      · exact .inl (.inl (fa_range_scratch P (by decide) h))
      · exact .inl (.inr h)
      · exact .inl (.inl h)

/-- The bytes of a frame word off the sums and the return slot, kept. -/
theorem keep_fa (P : MuAtPre rt S σ s m0) {W : BitVec 64 → Prop} (hw : SameOutside d.dmem d'.dmem W)
    (hW : ∀ p, W p → Safe S m0 p) {o : Nat} {v : BitVec 64}
    (ho : 8 ≤ o ∧ o + 8 ≤ 32 ∨ 416 ≤ o ∧ o + 8 ≤ 440) (h : KeccakF.WordAt d.dmem (fa m0 o) v) :
    KeccakF.WordAt d'.dmem (fa m0 o) v :=
  bytes_same h fun i hi ↦ hw _ fun h' ↦ by
    simp only [List.length_map, List.length_range] at hi
    rw [fa_add] at h'
    exact fa_not_safe P (o := o + i) (by omega) (hW _ h')

/-- **`Mid` after a step that writes only `Safe` bytes.** -/
theorem Mid.keep (P : MuAtPre rt S σ s m0) {buf : BitVec 64} {σc : RtState}
    (M : Mid rt S σ m0 buf σc d) (hk : Kept d.dmem d'.dmem) {W : BitVec 64 → Prop}
    (hw : SameOutside d.dmem d'.dmem W) (hW : ∀ p, W p → Safe S m0 p) : Mid rt S σ m0 buf σc d' where
  fr := frame_ext P M.fr hk hw hW
  live := M.live
  fresh := M.fresh
  w8 := keep_fa P hw hW (by omega) M.w8
  w16 := keep_fa P hw hW (by omega) M.w16
  w24 := keep_fa P hw hW (by omega) M.w24
  w416 := keep_fa P hw hW (by omega) M.w416
  w424 := keep_fa P hw hW (by omega) M.w424
  ret := fun j hj ↦ (hw _ fun h ↦ fa_not_safe P (o := 432 + j) (by omega) (by
    rw [← fa_add, show fa m0 432 = rspOf m0 by
      rw [fa, base, show muFrame = 432 from rfl, BitVec.sub_add_cancel]]; exact hW _ h)).trans (M.ret j hj)
  emb := bytes_same M.emb fun i hi ↦ hw _ fun h ↦ by
    rw [show (2048#64 : BitVec 64) = BitVec.ofNat 64 2048 from rfl, PolyEval.add_ofNat_add'] at h
    exact area_not_safe P P.rmfe P.outRmfe (inRange_of_lt (by
      simp [embBytes, LeanVM.Protocol.Verifier.rmfeEmbed] at hi; unfold rmfeBytes; omega)) (hW _ h)
  got := fun l hl i hi ↦ (hw _ fun h ↦ got_not_safe P (by
      simp only [gotSyms, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> decide) hi (hW _ h)).trans (M.got l hl i hi)

end

end ProverX64V3Clmul.KeccakGkr.Layer.MuAt
