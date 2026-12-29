module

public import ProverAsm.Contract.Whir.GrindPoly
public import ProverAsm.Transcript.X64Tier.ObserveSite.GrindPre
public import ProverAsm.Transcript.X64Tier.ObserveSite.Calls
import ProverAsm.Heavy

/-!
# Calls of the `ProverState`'s methods, one after the other

What a fragment needs around a call of `add_scalar`, `add_root` or `into_proof`, for any frame:

- `ps_call_pre`: the call's precondition (`PsCallPre`) in a state that differs from the fragment's by the return slot;
- `trStep_of_grown`: the call's postcondition (`ProofGrown`) as a step of the transcript (`TrStep`);
- `siteAt_step`, `grindReady_step`, `region_step`: after a step the fragment's entry facts, `GrindReady` and a region of
  data hold again, for the `ProverState` that the step leaves; `apart_step` gives the new block's apartness;
- `TrStep.kept`, `PsKept.trans`: what steps keep.
-/

namespace ProverAsm.Transcript.X64Tier.ObserveSite

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Contract.AddScalarSite ProverAsm.Contract.GrindSite
open ProverAsm.Contract.Whir.GrindPoly ProverAsm.Contract.Bus.BalanceCallees
open ProverAsm.Statement.Commit.X64 (frameAt Scratches)
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile

public section

section
variable [Kraken.Labels] {s : Site} {rt : Runtime} {S n : Nat} {σ σ' : RtState} {sponge sponge' : Sponge}
  {proof proof' : List UInt8} {openings : List (List UInt8)} {h : PsHeap} {pv pv' : VecHdr} {ps : BitVec 64}
  {m d d' : MachineData}

/-! ## The call -/

omit [Kraken.Labels] in
/-- The return slot is on the stack below RSP. -/
theorem slot_num (h8 : 8 ≤ (rspOf m).toNat) {q : BitVec 64} (hq : InRange (Fragment.fragBase m) 8 q) :
    (rspOf m).toNat ≤ q.toNat + 8 ∧ q.toNat < (rspOf m).toNat := by
  have hfb := Fragment.fragBase_toNat (m := m) h8
  have := (rspOf m).isLt
  rw [inRange_iff (by omega)] at hq
  omega

omit [Kraken.Labels] in
/-- The stack below RSP, by address. -/
theorem scratch_num (hS : S ≤ (rspOf m).toNat) {q : BitVec 64} :
    scratch m S q ↔ (rspOf m).toNat ≤ q.toNat + S ∧ q.toNat < (rspOf m).toNat := by
  have hN := Fragment.sub_toNat hS
  have := (rspOf m).isLt
  unfold scratch
  rw [inRange_iff (by rw [hN]; omega), hN]
  omega

/-- **The precondition of a call on the `ProverState`**, with `n` bytes of stack and the regions `E` that it reads, in a
state `d` that differs from `m` by the return slot. -/
theorem ps_call_pre {E : List Region} (hrt : RtPre rt S σ m) (hal : (rspOf m).toNat % 16 = 0) (hn : n + 8 ≤ S)
    (hps : ProverStateAt σ m.dmem ps sponge proof openings h)
    (hdisj : Disjoint ((rspOf m - BitVec.ofNat 64 S, S) :: E ++ (ps, psSize) :: h.blocks))
    (hown : NotOwned σ ((ps, psSize) :: E)) (hgp : GotApart ps psSize) (hdf : d.df = false)
    (hrsp : rspOf d = Fragment.fragBase m) (hk : Kept m.dmem d.dmem)
    (hs : SameOutside m.dmem d.dmem (InRange (Fragment.fragBase m) 8)) :
    PsCallPre rt n σ ps sponge proof openings h E d := by
  obtain ⟨⟨hS, hr2, hmap⟩, hinv, hla, hso, hgot, hoff⟩ := hrt
  have hr3 := (rspOf m).isLt
  have hN := Fragment.sub_toNat hS
  have hfb := Fragment.fragBase_toNat (m := m) (by omega)
  have hdN : (rspOf d - BitVec.ofNat 64 n).toNat = (rspOf m).toNat - 8 - n := by
    rw [hrsp, Fragment.sub_toNat (by omega), hfb]
  -- a byte of the stack below RSP
  have hstk : ∀ q : BitVec 64, (rspOf m).toNat ≤ q.toNat + S → q.toNat < (rspOf m).toNat → scratchRet m S q :=
    fun q h1 h2 => InRange.mono ((scratch_num hS).mpr ⟨h1, h2⟩) (by omega)
  have hpw := hdisj.2
  rw [List.cons_append] at hpw
  have hap := (List.pairwise_cons.mp hpw).1
  have hnw := hdisj.1
  have hslot : ∀ q, InRange (Fragment.fragBase m) 8 q → scratchRet m S q ∧ ∀ r ∈ (ps, psSize) :: h.blocks,
      ¬ InRange r.1 r.2 q := fun q hq => by
    have h1 := slot_num (by omega) hq
    refine ⟨hstk q (by omega) h1.2, fun r hr hin => ?_⟩
    exact apart_not (hap r (List.mem_append_right _ hr)) (hnw (rspOf m - BitVec.ofNat 64 S, S) (by simp))
      (hnw r (List.mem_append_right _ hr)) ((scratch_num hS).mpr (by omega)) hin
  have hsub : ∀ q, scratchRet d n q → scratchRet m S q := fun q hq => by
    unfold scratchRet at hq
    rw [inRange_iff (by rw [hdN]; omega), hdN] at hq
    exact hstk q (by omega) (by omega)
  refine ⟨hdf, by rw [hrsp, hfb]; omega, ⟨⟨by rw [hrsp, hfb]; omega, by rw [hrsp, hfb]; omega, fun i hi => ?_⟩,
    rt.inv_frame σ _ _ hinv fun q hq => hs q fun hc => hso q (hslot q hc).1 hq, LibcWitness.LiveApart.kept hla hk,
    fun q hq => hso q (hsub q hq),
    LibcWitness.GotSlots.frame hgot fun l hl i hi => hs _ fun hc => hoff l hl i hi (hslot _ hc).1,
    fun l hl i hi hq => hoff l hl i hi (hsub _ hq)⟩,
    ProverStateAt.keep_rt hps hs (fun q hq => ⟨(hslot q hq).2 (ps, psSize) List.mem_cons_self, fun ⟨b, hb, hin⟩ =>
      (hslot q hq).2 b (List.mem_cons_of_mem _ hb) hin⟩) (blocks_live hps),
    ⟨fun r hr => ?_, ?_⟩, hown, hgp⟩
  · obtain ⟨j, hj, e⟩ := ProverAsm.Commit.X64.InRange.exists (hsub _ (inRange_add _ hi))
    rw [e]
    exact hk _ (hmap j hj)
  · rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_cons.mp hr with rfl | hr
      · show (rspOf d - BitVec.ofNat 64 n).toNat + (n + 8) ≤ 2 ^ 64
        rw [hdN]
        omega
      · exact hnw r (List.mem_append_left _ (List.mem_cons_of_mem _ hr))
    · exact hnw r (List.mem_append_right _ hr)
  · rw [List.cons_append]
    refine List.pairwise_cons.mpr ⟨fun r hr => ?_, (List.pairwise_cons.mp hpw).2⟩
    have h1 := hap r hr
    show Apart (rspOf d - BitVec.ofNat 64 n) (n + 8) r.1 r.2
    unfold Apart at h1 ⊢
    simp only [hN] at h1
    rw [hdN]
    omega

/-- **The return of a call that appends to the proof is a step of the transcript**, from the state `m` before the call.
-/
theorem trStep_of_grown (hS : S ≤ (rspOf m).toNat) (hn : n + 8 ≤ S) (hrsp : rspOf d = Fragment.fragBase m)
    (hk : Kept m.dmem d.dmem) (hs : SameOutside m.dmem d.dmem (InRange (Fragment.fragBase m) 8))
    (hq : ProofGrown rt n σ ps h (fun _ ↦ False) sponge' proof' openings d d') :
    ∃ σ' pv, TrStep rt (scratch m S) ps h σ m.dmem σ' pv d'.dmem ∧
      ProverStateAt σ' d'.dmem ps sponge' proof' openings { h with proof := pv } ∧ NotOwned σ' [(ps, psSize)] ∧
      d'.df = false ∧ ∀ r, calleeSaved r = true → reg d' r = reg d r := by
  obtain ⟨σ', pv, ⟨hsv, hinv, hla, hso, hown, hgot, hth⟩, hps, hlive, hmoved, hno, -, hdf⟩ := hq
  have hr3 := (rspOf m).isLt
  have hfb := Fragment.fragBase_toNat (m := m) (by omega)
  have hdN : (rspOf d - BitVec.ofNat 64 n).toNat = (rspOf m).toNat - 8 - n := by
    rw [hrsp, Fragment.sub_toNat (by omega), hfb]
  have hnone : ∀ q, (d.dmem.get? q).isNone → (m.dmem.get? q).isNone := fun q hq => none_of_kept hk hq
  refine ⟨σ', pv, ⟨hinv, hla, hgot, hth, fun q hq => ?_, hlive, ?_, fun q h1 h2 => hsv.2 q h1 (hk q h2),
    (hs.trans hso).mono fun q hq => ?_⟩, hps, hno, hdf, fun r hr => hsv.1 r hr⟩
  · rcases hown q hq with h1 | h1 | h1 | h1 | h1
    · exact .inl h1
    · exact .inr (.inl (hnone q h1))
    · exact absurd hq (hno q ⟨_, List.mem_singleton_self _, h1⟩)
    · exact .inr (.inr h1)
    · exact h1.elim
  · refine hmoved.imp_right fun h2 b hb i hi => ?_
    exact ((h2 b hb).2.2 i hi).1.imp_right (.imp_left (hnone _))
  · rcases hq with hq | hq | hq | (hq | hq | hq) | hq
    · have := slot_num (by omega) hq
      exact .inr (.inr (.inl ((scratch_num hS).mpr (by omega))))
    · exact .inl hq
    · unfold scratch at hq
      rw [inRange_iff (by rw [hdN]; omega), hdN] at hq
      exact .inr (.inr (.inl ((scratch_num hS).mpr (by omega))))
    · exact .inr (.inr (.inr (.inl hq)))
    · exact .inr (.inr (.inr (.inr hq)))
    · exact hq.elim
    · exact .inr (.inl (hnone q hq))

/-! ## What a step keeps -/

omit [Kraken.Labels] in
/-- A block of the state after a step is the new one or an old one. -/
theorem blocks_step {b : Region} (hb : b ∈ ({ h with proof := pv } : PsHeap).blocks) :
    b ∈ pv.block 1 ∨ b ∈ h.blocks := by
  simp only [PsHeap.blocks, List.mem_append] at hb ⊢
  rcases hb with (hb | hb) | hb
  · exact .inl hb
  · exact .inr (.inl (.inr hb))
  · exact .inr (.inr hb)

omit [Kraken.Labels] in
/-- The proof's block is one of the state's. -/
theorem proof_block {b : Region} (hb : b ∈ h.proof.block 1) : b ∈ h.blocks :=
  List.mem_append_left _ (List.mem_append_left _ hb)

/-- **A region apart from the state's blocks stays apart from them**, if it is data memory and none of the runtime's. -/
theorem apart_step {W : BitVec 64 → Prop} {r : Region} (ht : TrStep rt W ps h σ m.dmem σ' pv d.dmem) (hr0 : 0 < r.2)
    (hnw : NoWrap r.1 r.2) (hmap : Mapped m.dmem r.1 r.2) (hown : ∀ q, InRange r.1 r.2 q → ¬ σ.own q)
    (hbn : ∀ b ∈ h.blocks, NoWrap b.1 b.2) (hap : ∀ b ∈ h.blocks, Apart r.1 r.2 b.1 b.2) :
    ∀ b ∈ ({ h with proof := pv } : PsHeap).blocks, Apart r.1 r.2 b.1 b.2 := fun b hb => by
  rcases blocks_step hb with hb | hb
  · have hl := ht.liveApart.2.2 b ((ht.live b).mpr (.inr hb))
    refine Fragment.apart_of_disjoint hr0 hl.2.2.2.2.1 hnw hl.2.1 fun q h1 h2 => ?_
    have hq := h1
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists h1
    exact (ht.safe _ (hmap i hi) (hown _ hq) fun ⟨b', hb1, hb2⟩ => apart_not (hap b' (proof_block hb1)) hnw
      (hbn b' (proof_block hb1)) hq hb2).2.2 ⟨b, hb, h2⟩
  · exact hap b hb

/-- What a step of the transcript keeps of a byte that it does not write. -/
theorem TrStep.kept_byte (ht : TrStep rt (scratch m S) ps h σ m.dmem σ' pv d.dmem) {q : BitVec 64}
    (h1 : (m.dmem.get? q).isSome) (h2 : ¬ σ.own q) (h3 : ¬ InRegions (h.proof.block 1) q) (h4 : ¬ scratch m S q)
    (h5 : ¬ InRange ps psSize q) : d.dmem.get? q = m.dmem.get? q := by
  refine ht.same q ?_
  rintro (h | h | h | h | h)
  · exact h2 h
  · exact not_none_of_some h1 h
  · exact h4 h
  · exact h5 h
  · exact h3 h

/-- **A step keeps what `PsKept` says.** -/
theorem TrStep.kept_all (hla : LiveApart σ m.dmem) (hlv : ∀ b ∈ h.proof.block 1, b ∈ σ.live)
    (ht : TrStep rt (scratch m S) ps h σ m.dmem σ' pv d.dmem) : PsKept S ps σ h.proof m σ' pv d := by
  refine ⟨fun q h1 h2 h3 h4 h5 => ⟨TrStep.kept_byte ht h1 h2 h3 h4 h5, (ht.safe q h1 h2 h3).2⟩, fun b hb hn =>
    ⟨(ht.live b).mpr (.inl ⟨hb, hn⟩), fun hc => ?_⟩, ht.threads⟩
  have hl := hla.2.2 b hb
  have h0 : InRange b.1 b.2 b.1 := inRange_self hl.2.2.2.2.1
  have hm := hl.1 0 hl.2.2.2.2.1
  have ho := hla.1 b hb 0 hl.2.2.2.2.1
  rw [BitVec.add_zero] at hm ho
  exact (ht.safe b.1 hm ho fun ⟨b', hb1, hb2⟩ =>
    live_not_both hla hb (hlv b' hb1) (fun e => hn (e ▸ hb1)) h0 hb2).2.2 ⟨b, hc, h0⟩

omit [Kraken.Labels] in
/-- `PsKept` of two runs, one after the other. -/
theorem _root_.ProverAsm.Contract.Whir.GrindPoly.PsKept.trans {σ1 σ2 : RtState} {pv0 pv1 pv2 : VecHdr}
    {m0 m1 m2 : MachineData} (h1 : PsKept S ps σ pv0 m0 σ1 pv1 m1) (h2 : PsKept S ps σ1 pv1 m1 σ2 pv2 m2)
    (hr : rspOf m1 = rspOf m0) : PsKept S ps σ pv0 m0 σ2 pv2 m2 := by
  refine ⟨fun q a b c e f => ?_, fun b hb hn => ?_, h1.threads.trans h2.threads⟩
  · obtain ⟨g1, g2, g3⟩ := h1.byte q a b c e f
    obtain ⟨k1, k2⟩ := h2.byte q (by rw [g1]; exact a) g2 g3 (by unfold scratch at e ⊢; rwa [hr]) f
    exact ⟨k1.trans g1, k2⟩
  · obtain ⟨g1, g2⟩ := h1.live b hb hn
    exact h2.live b g1 g2

/-! ## The entry facts again -/

/-- **The fragment's entry facts after a step.** -/
theorem siteAt_step (h1 : SiteAt s rt S σ sponge proof openings h ps m)
    (hrc : NotOwned σ [(Statement.TranscriptTier.rcAddr, rcSize)])
    (hsl : s.psSlot + 8 ≤ s.frame)
    (ht : TrStep rt (scratch m S) ps h σ m.dmem σ' pv d.dmem)
    (hps : ProverStateAt σ' d.dmem ps sponge' proof' openings { h with proof := pv })
    (hno : NotOwned σ' [(ps, psSize)]) (hdf : d.df = false) (hrsp : rspOf d = rspOf m) (hg : sponge'.ground = none) :
    SiteAt s rt S σ' sponge' proof' openings { h with proof := pv } ps d := by
  obtain ⟨n1, n2, n3⟩ := h1.nums
  obtain ⟨⟨w1, w2, w4, w5⟩, ⟨a1, a3, a4⟩, a5, a6⟩ := h1.geo
  obtain ⟨⟨hS, hr2, hmap⟩, hinv, hla, hso, hgot, hoff⟩ := h1.rtPre
  -- the stack and the frame
  have hbig : ∀ q, InRange (rspOf m - BitVec.ofNat 64 S) (S + s.frame) q → (m.dmem.get? q).isSome ∧ ¬ σ.own q ∧
      (scratchRet m S q ∨ InRange (rspOf m) s.frame q) := fun q hq => by
    have hN := h1.stk.mp hq
    by_cases hlt : q.toNat < (rspOf m).toNat
    · have hin : scratchRet m S q := InRange.mono ((scratch_num hS).mpr ⟨hN.1, hlt⟩) (by omega)
      refine ⟨?_, hso q hin, .inl hin⟩
      obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hin
      exact hmap i hi
    · have hin : InRange (rspOf m) s.frame q := by
        rw [inRange_iff n2]
        omega
      refine ⟨?_, h1.own q ⟨(rspOf m, s.frame), by simp, hin⟩, .inr hin⟩
      obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hin
      exact h1.frame i hi
  have hbo : ∀ q, InRange (rspOf m - BitVec.ofNat 64 S) (S + s.frame) q → ¬ InRegions (h.proof.block 1) q :=
    fun q hq ⟨b, hb, hin⟩ => apart_not (a4 b (proof_block hb)) w1 (w5 b (proof_block hb)) hq hin
  have hsafe : ∀ q, InRange (rspOf m - BitVec.ofNat 64 S) (S + s.frame) q → (d.dmem.get? q).isSome ∧ ¬ σ'.own q :=
    fun q hq => by
      have := ht.safe q (hbig q hq).1 (hbig q hq).2.1 (hbo q hq)
      exact ⟨this.1, this.2.1⟩
  have hfr : ∀ q, InRange (rspOf m) s.frame q → InRange (rspOf m - BitVec.ofNat 64 S) (S + s.frame) q := fun q hq => by
    rw [inRange_iff n2] at hq
    exact h1.stk.mpr (by omega)
  have hret : ∀ q, scratchRet m S q → InRange (rspOf m - BitVec.ofNat 64 S) (S + s.frame) q := fun q hq =>
    InRange.mono hq (by omega)
  -- a frame byte is not written
  have hfk : ∀ q, InRange (rspOf m) s.frame q → d.dmem.get? q = m.dmem.get? q := fun q hq => by
    have hb := hfr q hq
    refine TrStep.kept_byte ht (hbig q hb).1 (hbig q hb).2.1 (hbo q hb) (fun hc => ?_)
      fun hc => apart_not a3 w1 w4 hb hc
    rw [inRange_iff n2] at hq
    have := (scratch_num hS).mp hc
    omega
  have hrcB : ∀ b ∈ h.blocks, Apart Statement.TranscriptTier.rcAddr rcSize b.1 b.2 := fun b hb =>
    (List.pairwise_cons.mp (List.pairwise_cons.mp h1.apart.2).2).1 b (List.mem_cons_of_mem _ hb)
  have hrcM : Mapped m.dmem Statement.TranscriptTier.rcAddr rcSize := fun i hi => by
    have := h1.rc i (by rw [Init.length_rc]; exact hi)
    rw [this]
    rfl
  have hrcO : ∀ q, InRange Statement.TranscriptTier.rcAddr rcSize q → ¬ σ.own q := fun q hq =>
    hrc q ⟨_, List.mem_singleton_self _, hq⟩
  refine ⟨hdf, by rw [hrsp]; exact h1.align, ⟨⟨by rw [hrsp]; exact hS, by rw [hrsp]; exact hr2, fun i hi => ?_⟩,
    ht.inv, ht.liveApart, fun q hq => ?_, ht.got, fun l hl i hi hq => hoff l hl i hi ?_⟩, fun i hi => ?_, ?_,
    by rw [hrsp]; exact h1.got, h1.gotPs, fun i hi => ?_, ?_, hps, hg, ⟨fun r hr => ?_, ?_⟩⟩
  · rw [hrsp]
    exact (hsafe _ (hret _ (inRange_add _ hi))).1
  · unfold scratchRet at hq
    rw [hrsp] at hq
    exact (hsafe q (hret q hq)).2
  · unfold scratchRet at hq ⊢
    rwa [hrsp] at hq
  · rw [hrsp]
    exact (hsafe _ (hfr _ (inRange_add _ hi))).1
  · rintro q ⟨r, hr, hin⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [hrsp] at hin
      exact (hsafe q (hfr q hin)).2
    · exact hno q ⟨_, List.mem_singleton_self _, hin⟩
  · have hi' : i < rcSize := by rwa [Init.length_rc] at hi
    have hin : InRange Statement.TranscriptTier.rcAddr rcSize (Statement.TranscriptTier.rcAddr + BitVec.ofNat 64 i) :=
      inRange_add _ hi'
    refine (TrStep.kept_byte ht (hrcM i hi') (hrcO _ hin) (fun ⟨b, hb, hc⟩ => apart_not (hrcB b (proof_block hb)) w2
      (w5 b (proof_block hb)) hin hc) (fun hc => ?_) fun hc => apart_not a5 w2 w4 hin hc).trans (h1.rc i hi)
    exact apart_not a1 w1 w2 (InRange.mono hc (by omega)) hin
  · have he : frameAt d s.psSlot = frameAt m s.psSlot := by unfold frameAt; rw [hrsp]
    rw [he]
    refine h1.argPs.of_agree fun i hi => hfk _ ?_
    have hN := h1.slotN (o := s.psSlot) (by omega)
    rw [inRange_iff n2, toNat_add_ofNat _ _ (by omega), hN]
    omega
  · rw [hrsp] at hr
    simp only [List.mem_cons] at hr
    rcases hr with rfl | rfl | hr
    · exact w1
    · exact w2
    · exact hps.2.2.2.2.2.2.1 r (List.mem_cons.mpr hr)
  · rw [hrsp]
    have hpb := hps.2.2.2.2.2.2.2
    have hA := apart_step (r := (rspOf m - BitVec.ofNat 64 S, S + s.frame)) ht (by show 0 < S + s.frame; omega) w1
      (fun i hi => (hbig _ (inRange_add _ hi)).1) (fun q hq => (hbig q hq).2.1) w5 a4
    have hB := apart_step (r := (Statement.TranscriptTier.rcAddr, rcSize)) ht
      (show 0 < rcSize by decide) w2 hrcM hrcO w5 hrcB
    refine List.pairwise_cons.mpr ⟨fun r hr => ?_, List.pairwise_cons.mpr ⟨fun r hr => ?_, hpb⟩⟩
    · simp only [List.mem_cons] at hr
      rcases hr with rfl | rfl | hr
      · exact a1
      · exact a3
      · exact hA r hr
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact a5
      · exact hB r hr

/-- The fragment's entry facts depend on the memory, RSP and the direction flag alone. -/
theorem siteAt_congr (h1 : SiteAt s rt S σ sponge proof openings h ps m) (hd : d.dmem = m.dmem)
    (hr : rspOf d = rspOf m) (hf : d.df = m.df) : SiteAt s rt S σ sponge proof openings h ps d := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3⟩ := h1
  refine ⟨by rw [hf]; exact a1, by rw [hr]; exact a2, ?_, by rw [hd, hr]; exact a4, by rw [hr]; exact a5,
    by rw [hr]; exact a6, a7, by rw [hd]; exact a8, ?_, by rw [hd]; exact b1, b2, by rw [hr]; exact b3⟩
  · unfold RtPre StackOk GotOffStack scratchRet at a3 ⊢
    rwa [hd, hr]
  · unfold frameAt at a9 ⊢
    rwa [hd, hr]

omit [Kraken.Labels] in
/-- The stack below RSP is in a later call's stack. -/
theorem scratch_grind {mc : MachineData} {N : Nat} (hS : S ≤ (rspOf m).toNat) (hSS : S ≤ N + 8)
    (hrsp : rspOf mc = rspOf m - 8#64) (hstk : StackOk mc N) {q : BitVec 64} (hq : scratch m S q) :
    scratchRet mc N q := by
  have h1 := (scratch_num hS).mp hq
  have h5 := hstk.1
  have h2 := hstk.2.1
  have h6 := Fragment.sub_toNat h5
  have h7 := (rspOf mc).isLt
  have hr3 := (rspOf m).isLt
  have h8 : (rspOf mc).toNat = (rspOf m).toNat - 8 ∧ 8 ≤ (rspOf m).toNat := by
    by_cases h8 : 8 ≤ (rspOf m).toNat
    · refine ⟨?_, h8⟩
      rw [hrsp]
      exact Fragment.fragBase_toNat h8
    · have : (rspOf mc).toNat = (rspOf m).toNat + 2 ^ 64 - 8 := by
        rw [hrsp, BitVec.toNat_sub]
        simp only [BitVec.toNat_ofNat]
        omega
      omega
  unfold scratchRet
  rw [inRange_iff (by rw [h6]; omega), h6]
  omega

/-- **What a later `grind` needs after a step.** -/
theorem grindReady_step {S' : Nat} {tb cell : BitVec 64} {T : Nat} {p wp : BitVec 64} {sc : Scratches}
    (htb : sc.tbs 0 = tb) (hS : S ≤ (rspOf m).toNat) (hSS : S ≤ grindStack S' + 8)
    (hg : GrindReady rt S' tb cell σ T p wp sc sponge proof openings h ps n m)
    (ht : TrStep rt (scratch m S) ps h σ m.dmem σ' pv d.dmem)
    (hps : ProverStateAt σ' d.dmem ps sponge' proof' openings { h with proof := pv }) (hrsp : rspOf d = rspOf m)
    (hgr : sponge'.ground = none) :
    GrindReady rt S' tb cell σ' T p wp sc sponge' proof' openings { h with proof := pv } ps n d := by
  obtain ⟨⟨mc, hmem, hrspc, hrdic, hpre⟩, hfr⟩ := hg
  have hstep := grindPre_step_held (d := { mc with dmem := d.dmem }) (W := scratch m S) (F := fun _ ↦ False) htb hpre
    (by rw [hrdic, hmem]; exact ht) (fun q hq => .inl (scratch_grind hS hSS hrspc hpre.1.2.2.1.1 hq))
    (fun _ h => h.elim) (by rw [hrdic]; exact hps) hgr hpre.1.1 rfl
    rfl
  exact ⟨⟨{ mc with dmem := d.dmem }, rfl, by rw [hrsp]; exact hrspc, hrdic, hstep.1⟩, fun q hq hc =>
    hfr q (by rwa [hrsp] at hq) (by have := hstep.2 q hc; rwa [hmem] at this)⟩

/-- **A region of data after a step**: its bytes, still none of the runtime's, still apart from the state's blocks. -/
theorem region_step {F : Nat} {r : Region} (ht : TrStep rt (scratch m S) ps h σ m.dmem σ' pv d.dmem) (hr0 : 0 < r.2)
    (hmap : Mapped m.dmem r.1 r.2) (hown : ∀ q, InRange r.1 r.2 q → ¬ σ.own q)
    (hdisj : Disjoint ((rspOf m - BitVec.ofNat 64 S, S + F) :: r :: (ps, psSize) :: h.blocks)) :
    (∀ q, InRange r.1 r.2 q → d.dmem.get? q = m.dmem.get? q ∧ ¬ σ'.own q) ∧
      ∀ b ∈ ({ h with proof := pv } : PsHeap).blocks, Apart r.1 r.2 b.1 b.2 := by
  simp only [Statement.TranscriptTier.Disjoint, List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hdisj
  obtain ⟨⟨a1, a2, a4, a5⟩, ⟨b1, b3, b4⟩, ⟨c2, c3⟩, -⟩ := hdisj
  refine ⟨fun q hq => ?_, apart_step ht hr0 a2 hmap hown a5 c3⟩
  have hm : (m.dmem.get? q).isSome := by
    obtain ⟨i, hi, e⟩ := ProverAsm.Commit.X64.InRange.exists hq
    rw [e]
    exact hmap i hi
  have hb : ¬ InRegions (h.proof.block 1) q := fun ⟨b, hb, hc⟩ =>
    apart_not (c3 b (proof_block hb)) a2 (a5 b (proof_block hb)) hq hc
  exact ⟨TrStep.kept_byte ht hm (hown q hq) hb
    (fun hc => apart_not b1 a1 a2 (InRange.mono hc (Nat.le_add_right _ _)) hq) fun hc => apart_not c2 a2 a4 hq hc,
    (ht.safe q hm (hown q hq) hb).2.1⟩

end

end

end ProverAsm.Transcript.X64Tier.ObserveSite
