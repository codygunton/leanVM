module

public import ProverAsm.Bus.X64.BodyKit.Heap
public import ProverAsm.Bus.X64.BodyKit.Scalar
import ProverAsm.Runtime.Fragment
import ProverAsm.Transcript.X64Tier.Common
import ProverAsm.Transcript.X64Tier.Grown
import ProverAsm.Transcript.X64Tier.AddRoot.Store
import ProverAsm.Heavy

/-!
# The transcript's calls of the body

The `ProverState` at `ps` is in the regions that the body writes, with its openings' blocks (`PsIn`); the proof's block is held: `own = l1 ++ pv.block 1 ++ l2`.

- `duplex_step`: a challenge, at the word `o` of the frame.
- `reserve_step`: the growth of the proof, before its bytes are written.
- `add_scalar_step`: `add_scalar` of the element at the word `o` of the frame.
- `ps_put`: the `ProverState` after a write to its sponge and its proof.
-/

namespace ProverAsm.Bus.X64.BodyKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Statement.TranscriptTier (VecHdr PsHeap ProverStateAt BytesVecAt BlocksLive VecHdrAt duplexStack DuplexSpec DuplexPre DuplexPost AddScalarPre AddScalarPost addScalarStack rcSize RcAt duplexed stackRegion
  LiveSwap Moved FsAt psSize vecSize reserveSym duplexSym addScalarSym)
open ProverAsm.Statement.Transcript (observed stateSize scalarSize)
open ProverAsm.Statement.RawVec (ReservePreFor ReservePostFor)
open ProverAsm.Runtime.X64.ReserveFs (ReserveFull)
open ProverX64V3Clmul.Runtime (AllocAbort)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile

@[expose] public section

/-- The transcript `t` in the `ProverState` at `ps`, with the sponge `sp` and `bytes` more in the proof, whose block is `pv`'s: no grind's challenge waits; the openings as they were. -/
def TranscriptIn (σ' : RtState) (d : DataMem) (ps : BitVec 64) (t : PsArgs) (sp : Sponge) (bytes : List UInt8) (pv : VecHdr) : Prop :=
  sp.ground = none ∧ ProverStateAt σ' d ps sp (t.proof ++ bytes) t.openings { t.heap with proof := pv }

/-- The openings' blocks of a `ProverState`. -/
abbrev openBlocks (h : PsHeap) : List (BitVec 64 × Nat) := h.openings.block vecSize ++ h.slots.flatMap (·.block 1)

/-- **The `ProverState` at `ps` and its openings' blocks are among the regions that the body writes.** -/
structure PsIn (rw : List (BitVec 64 × Nat)) (ps : BitVec 64) (t : PsArgs) : Prop where
  state : (ps, psSize) ∈ rw
  opens : ∀ b ∈ openBlocks t.heap, b ∈ rw

end

public section

section

/-- **The transcript across a step** that leaves the `ProverState` and its blocks alone; the blocks are live after it. -/
theorem TranscriptIn.keep {d d' : DataMem} {σ σ' : RtState} {ps : BitVec 64} {t : PsArgs} {sp : Sponge} {bytes : List UInt8} {pv : VecHdr} (h : TranscriptIn σ d ps t sp bytes pv)
    (hs : ∀ q, InRegions ((ps, psSize) :: ({ t.heap with proof := pv } : PsHeap).blocks) q → d'.get? q = d.get? q)
    (hl : ∀ b ∈ ({ t.heap with proof := pv } : PsHeap).blocks, b ∈ σ'.live) : TranscriptIn σ' d' ps t sp bytes pv :=
  ⟨h.1, ProverAsm.Transcript.X64Tier.ProverStateAt.keepF_rt h.2 (fun b hb _ ↦ hl b hb) (R := fun q ↦ d'.get? q ≠ d.get? q) (fun _ hq ↦ not_not.mp hq) fun q hq hne ↦ hne (hs q hq)⟩

/-- A `Vec`'s block, if any, is one. -/
theorem VecHdr.block_nodup (v : VecHdr) : (v.block 1).Nodup := by
  unfold VecHdr.block
  split <;> simp

theorem rc_length : Keccak.rcBytes.length = rcSize := by decide +kernel

theorem duplexed_ground {s : Sponge} : (duplexed s).ground = s.ground := by
  simp only [duplexed, duplex, Id.run]
  rfl

theorem Apart.symm' {a b : BitVec 64} {n k : Nat} (h : Apart a n b k) : Apart b k a n := Or.symm h

end

section
open ProverAsm.Transcript.X64Tier

variable {σ σ' : RtState} {d d' : DataMem} {ps : BitVec 64} {sp sp' : Sponge} {pf pf' : List UInt8} {os : List (List UInt8)} {h : PsHeap} {pv : VecHdr}

/-- **The `ProverState` after a write**: its sponge and its proof are given; the bytes of the openings are as they were. -/
theorem ps_put (hP : ProverStateAt σ d ps sp pf os h) (hfs : FsAt d' ps sp') (hv : BytesVecAt σ' d' (ps + BitVec.ofNat 64 240) pv pf') (hl : ∀ b ∈ openBlocks h, b ∈ σ'.live)
    (hs : ∀ q, InRange (ps + BitVec.ofNat 64 264) 24 q ∨ InRegions (openBlocks h) q → d'.get? q = d.get? q)
    (hd : TranscriptTier.Disjoint ((ps, psSize) :: ({ h with proof := pv } : PsHeap).blocks)) : ProverStateAt σ' d' ps sp' pf' os { h with proof := pv } := by
  obtain ⟨-, -, ho, hol, hsl, hsv, -⟩ := hP
  have hso : SameOutside d d' fun q ↦ d'.get? q ≠ d.get? q := fun q hq ↦ Classical.not_not.mp hq
  have inb : ∀ {b : BitVec 64 × Nat}, b ∈ openBlocks h → ∀ i < b.2, ¬ d'.get? (b.1 + BitVec.ofNat 64 i) ≠ d.get? (b.1 + BitVec.ofNat 64 i) :=
    fun hb i hi hx ↦ hx (hs _ (.inr ⟨_, hb, inRange_lt' hi⟩))
  have live : ∀ {bs : List (BitVec 64 × Nat)}, (∀ b ∈ bs, b ∈ openBlocks h) → BlocksLive σ d bs → BlocksLive σ' d' bs := fun hb hx b hm ↦
    ⟨hl b (hb b hm), (BlocksLive.keep_rt hx hso (fun b hm ↦ inb (hb b hm)) b hm).2⟩
  have hop : ∀ b ∈ h.openings.block vecSize, b ∈ openBlocks h := fun _ ↦ List.mem_append_left _
  refine ⟨hfs, hv, VecHdrAt.keep ho hso fun i hi hx ↦ hx (hs _ (.inl (inRange_lt' hi))), live hop hol, hsl, fun i hi hi' ↦ ?_, hd⟩
  have hsl' : ∀ b ∈ h.slots[i].block 1, b ∈ openBlocks h := fun b hb ↦ List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem hi', hb⟩)
  obtain ⟨h1, h2, h3⟩ := hsv i hi hi'
  have h4 := BytesVecAt.keep_rt ⟨h1, h2, h3⟩ hso (fun j hj ↦ ?_) fun b hb ↦ inb (hsl' b hb)
  · exact ⟨h4.1, live hsl' h2, h4.2.2⟩
  · have hc : os.length ≤ h.openings.cap.toNat := ho.2.2.2
    have h0 : h.openings.cap ≠ 0 := fun h0 ↦ by
      rw [h0, show (0 : BitVec 64).toNat = 0 from rfl] at hc
      omega
    have hj' : j < 24 := hj
    have h5 := inb (b := (h.openings.ptr, vecSize * h.openings.cap.toNat)) (hop _ (by unfold VecHdr.block; rw [ite_eq_right h0]; exact List.mem_singleton_self _)) (vecSize * i + j)
      (show 24 * i + j < 24 * h.openings.cap.toNat by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at h5

end

section
variable [LocalArea] [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)} {m0 : MachineData}
  {lines' : Nat → BitVec 64 × Nat} {own l1 l2 : List (BitVec 64 × Nat)} {s0 st : MachineState} {l : Label} {R : MachineState → Prop} {n o : Nat} {ps : BitVec 64} {t : PsArgs} {sp : Sponge} {bytes : List UInt8}
  {pv : VecHdr}
variable (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
include H

omit [Host] H in
theorem gf_in {m0 : MachineData} {o n : Nat} {q : BitVec 64} (h : InRange (gf m0 o) n q) (hn : o + n ≤ LocalArea.bytes) : ∃ i < LocalArea.bytes, q = gf m0 i ∧ o ≤ i ∧ i < o + n :=
  ⟨o + (q - gf m0 o).toNat, by have : (q - gf m0 o).toNat < n := h; omega, by rw [gf_add, eq_add_off], by omega, by have : (q - gf m0 o).toNat < n := h; omega⟩

/-- A range of the frame does not wrap. -/
theorem gf_wrap (hn : o + n ≤ LocalArea.bytes) : NoWrap (gf m0 o) n := by
  have h1 := H.gf_nat (o := o) (by omega)
  have h2 := H.rsp
  have h3 := H.room
  have h4 := H.depth
  unfold NoWrap
  omega

/-- A byte of the frame is off a callee's stack and its return address. -/
theorem gf_ret {m : MachineData} (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 (depth m0 + 8)) (hSr : Sr + LocalArea.bytes + 112 ≤ S) (hn : o < LocalArea.bytes) : ¬ scratchRet m Sr (gf m0 o) := fun hx ↦ by
  have h1 := H.gf_nat (o := o) (by omega)
  have h2 := H.rsp
  have h4 := H.depth
  have h5 : (rspOf m).toNat = (rspOf m0).toNat - (depth m0 + 8) := by rw [hr, H.sub (by omega)]
  have hsub : (rspOf m - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - (depth m0 + 8) - Sr := by
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), h5]
  unfold scratchRet at hx
  rw [inRange_iff (by rw [hsub]; omega), hsub] at hx
  omega

theorem gf_slot (hn : o < LocalArea.bytes) : scratchRet m0 S (gf m0 o) := by
  have h1 := H.gf_nat (o := o) (by omega)
  have h2 := H.rsp
  have h3 := H.room
  have h4 := H.depth
  exact H.stkR.mpr (by omega)

/-- The callee's stack does not wrap. -/
theorem stack_wrap {m : MachineData} (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 (depth m0 + 8)) (hSr : Sr + LocalArea.bytes + 112 ≤ S) : NoWrap (rspOf m - BitVec.ofNat 64 Sr) (Sr + 8) := by
  have h2 := H.rsp
  have h4 := H.depth
  have h5 : (rspOf m).toNat = (rspOf m0).toNat - (depth m0 + 8) := by rw [hr, H.sub (by omega)]
  unfold NoWrap
  rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), h5]
  omega

theorem rw_wrap {r : BitVec 64 × Nat} (hr : r ∈ rw) : NoWrap r.1 r.2 := (H.regs r (List.mem_append_left _ hr)).1.1

/-- A callee's stack is the call's. -/
theorem callee_off {m : MachineData} {q : BitVec 64} (h : KeptAt rt S σ T pool wp tb cell sc (depth m0 + 8) blocks W m0 σ' lines' own m) (hSr : Sr + LocalArea.bytes + 112 ≤ S) (hq : scratchRet m Sr q) : scratchRet m0 S q := by
  have h1 := H.depth
  exact stk_ret H (h.callee_ret H (by omega) (by omega) hq)

omit H in
/-- The openings' blocks of a transcript at a cut are disjoint and not empty. -/
theorem open_facts {f : Nat} {m : MachineData} (h : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines' own m) (hT : TranscriptIn σ' m.dmem ps t sp bytes pv) :
    TranscriptTier.Disjoint ((ps, psSize) :: openBlocks t.heap) ∧ ∀ b ∈ openBlocks t.heap, 0 < b.2 ∧ b ∈ σ'.live := by
  have hb : ∀ b ∈ openBlocks t.heap, b ∈ ({ t.heap with proof := pv } : PsHeap).blocks := fun b hb ↦ by unfold PsHeap.blocks; rw [List.append_assoc]; exact List.mem_append_right _ hb
  refine ⟨ProverAsm.Transcript.X64Tier.Disjoint.sublist ?_ hT.2.2.2.2.2.2.2, fun b hm ↦ ?_⟩
  · unfold PsHeap.blocks
    rw [List.append_assoc]
    exact (List.sublist_append_right _ _).cons_cons _
  · have hl := ProverAsm.Transcript.X64Tier.ProverStateAt.live hT.2 b (hb b hm)
    exact ⟨(h.la.2.2 b hl).2.2.2.2.1, hl⟩

/-- **`duplex`**: the challenge is at the word `o` of the frame. -/
theorem duplex_step (hD : DuplexSpec) (hSr : duplexStack + LocalArea.bytes + 112 ≤ S) (Rc : RoAt S σ T pool wp tb cell sc blocks rw m0 [(TranscriptTier.rcAddr, rcSize)]) (hrc : RcAt m0.dmem) (hps : PsIn rw ps t)
    (h : KeptAt rt S σ T pool wp tb cell sc (depth m0 + 8) blocks W m0 σ' lines' (l1 ++ pv.block 1 ++ l2) st.data) (hpc : st.pc = Kraken.label! duplexSym)
    (hdi : reg st.data .rdi = gf m0 o) (ho : o + 24 ≤ LocalArea.bytes) (hsi : reg st.data .rsi = ps) (hT : TranscriptIn σ' st.data.dmem ps t sp bytes pv) (hr : Reaches s0 st)
    (cont : ∀ st', KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ' lines' (l1 ++ pv.block 1 ++ l2) st'.data →
      After m0 rw s0 st duplexSym [(o, o + 24)] (l1 ++ pv.block 1 ++ l2) st' (InRange ps stateSize) → BytesAt st'.data.dmem (gf m0 o) (challengeOf (duplexed sp).state).toBytes →
      TranscriptIn σ' st'.data.dmem ps t (duplexed sp) bytes pv → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨hg, hT⟩ := hT
  have hss : stateSize = 240 := rfl
  have hps8 : psSize = 288 := rfl
  have hsc : scalarSize = 24 := rfl
  have hw : NoWrap ps psSize := rw_wrap H hps.state
  have hw' : NoWrap ps stateSize := by unfold NoWrap at hw ⊢; omega
  have hsub : ∀ q, InRange ps stateSize q → InRange ps psSize q := fun q hq ↦ Nat.lt_of_lt_of_le hq (by decide)
  have inps : ∀ q, InRange ps stateSize q → InRegions rw q := fun q hq ↦ ⟨_, hps.state, hsub q hq⟩
  have rcb : ∀ q, InRange TranscriptTier.rcAddr rcSize q → _ := fun q hq ↦ Rc.now H h ⟨_, List.mem_singleton_self _, hq⟩
  have hst := stack_wrap H h.rsp hSr
  refine pure_step H (hD sp) hSr h hpc (fun hrt _ ↦ ?_) hr (X := fun q ↦ InRange ps stateSize q ∨ InRange (gf m0 o) scalarSize q) (V := InRange ps stateSize) (kp := l1 ++ pv.block 1 ++ l2) (fun _ h ↦ h)
    (L := [(o, o + 24)]) (fun m' ⟨_, _, h3, h4, h5⟩ ↦ ⟨h4, ?_, h5⟩) (fun q hq ↦ ?_) fun st' ⟨h1, h2, _⟩ hk ha hb ↦ ?_
  · unfold DuplexPre
    rw [hdi, hsi]
    have rcw := (Rc.off _ (List.mem_singleton_self _)).1
    refine ⟨h.df, hrt.1, fun i hi ↦ ((rcb _ (inRange_lt' (by rwa [rc_length] at hi))).1).trans (hrc i hi), hT.1, fun i hi ↦ ?_, ⟨?_, ?_⟩⟩
    · rw [← gf_add]
      exact h.stk_map H (gf_slot H (by omega))
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact hst
      · exact rcw
      · exact hw'
      · exact gf_wrap H ho
    · have a1 := Fragment.apart_of_disjoint (a := rspOf st.data - BitVec.ofNat 64 duplexStack) (n := duplexStack + 8) (b := TranscriptTier.rcAddr) (k := rcSize) (by decide) (by decide) hst rcw
        fun q h1 h2 ↦ (rcb q h2).2.2.2.2.2 (callee_off H h hSr h1)
      have a2 := Fragment.apart_of_disjoint (a := rspOf st.data - BitVec.ofNat 64 duplexStack) (n := duplexStack + 8) (b := ps) (k := stateSize) (by decide) (by decide) hst hw'
        fun q h1 h2 ↦ H.stk_blocks (callee_off H h hSr h1) (inl_reg (inps q h2))
      have a3 := Fragment.apart_of_disjoint (a := rspOf st.data - BitVec.ofNat 64 duplexStack) (n := duplexStack + 8) (b := gf m0 o) (k := scalarSize) (by decide) (by decide) hst (gf_wrap H ho)
        fun q h1 h2 ↦ by obtain ⟨i, hi, rfl, -⟩ := gf_in h2 ho; exact gf_ret H h.rsp hSr hi h1
      have a4 := Fragment.apart_of_disjoint (a := TranscriptTier.rcAddr) (n := rcSize) (b := ps) (k := stateSize) (by decide) (by decide) rcw hw'
        fun q h1 h2 ↦ (Rc.free q ⟨_, List.mem_singleton_self _, h1⟩).2.1 (inr_reg (inl_reg (inps q h2)))
      have a5 := Fragment.apart_of_disjoint (a := TranscriptTier.rcAddr) (n := rcSize) (b := gf m0 o) (k := scalarSize) (by decide) (by decide) rcw (gf_wrap H ho)
        fun q h1 h2 ↦ by obtain ⟨i, hi, rfl, -⟩ := gf_in h2 ho; exact (rcb _ h1).2.2.2.2.2 (gf_slot H hi)
      have a6 := Fragment.apart_of_disjoint (a := ps) (n := stateSize) (b := gf m0 o) (k := scalarSize) (by decide) (by decide) hw' (gf_wrap H ho)
        fun q h1 h2 ↦ by obtain ⟨i, hi, rfl, -⟩ := gf_in h2 ho; exact H.stk_blocks (gf_slot H hi) (inl_reg (inps _ h1))
      simpa [stackRegion] using ⟨⟨a1, a2, a3⟩, ⟨a4, a5⟩, a6⟩
  · rw [hdi, hsi] at h3
    exact fun q hq ↦ h3 q fun hx ↦ hq (hx.elim (fun hx ↦ .inr (.inl hx)) fun hx ↦ hx.elim (fun hx ↦ .inr (.inr hx)) .inl)
  · rcases hq with hq | hq
    · exact .inr (.inl ⟨inps q hq, hq⟩)
    · obtain ⟨i, hi, e, h1, h2⟩ := gf_in hq ho
      exact .inl ⟨i, hi, e, _, List.mem_singleton_self _, h1, h2⟩
  · rw [hdi] at h1
    rw [hsi] at h2
    have hv := hT.2.1
    have low : ∀ {a n : Nat}, 240 ≤ a → a + n ≤ 288 → ∀ q, InRange (ps + BitVec.ofNat 64 a) n q → st'.data.dmem.get? q = st.data.dmem.get? q := fun {a n} h1 h2 q hq ↦ by
      obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
      unfold NoWrap at hw
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      refine ha.written _ ⟨_, hps.state, inRange_lt' (by omega)⟩ fun hx ↦ ?_
      rw [inRange_iff hw', toNat_add_ofNat _ _ (by omega)] at hx
      omega
    have hso : SameOutside st.data.dmem st'.data.dmem fun q ↦ st'.data.dmem.get? q ≠ st.data.dmem.get? q := fun q hq ↦ Classical.not_not.mp hq
    refine cont st' hk ha h1 ⟨duplexed_ground.trans hg, ps_put (h := { t.heap with proof := pv }) hT h2 (ProverAsm.Transcript.X64Tier.BytesVecAt.keep_rt hv hso ?_ ?_)
      (fun b hb ↦ ((open_facts h ⟨hg, hT⟩).2 b hb).2) ?_ hT.2.2.2.2.2.2⟩
    · exact fun i hi hx ↦ hx (low (by decide) (by decide) _ (inRange_lt' hi))
    · exact fun b hb i hi hx ↦ hx (ha.blocks b (List.mem_append_left _ (List.mem_append_right _ hb)) _ (inRange_lt' hi))
    · rintro q (hq | hq)
      · exact low (by decide) (by decide) q hq
      · obtain ⟨b, hb, hin⟩ := hq
        refine ha.written q ⟨b, hps.opens b hb, hin⟩ fun hx ↦ ?_
        have hd := hT.2.2.2.2.2.2
        have hbm : b ∈ ({ t.heap with proof := pv } : PsHeap).blocks := by unfold PsHeap.blocks; rw [List.append_assoc]; exact List.mem_append_right _ hb
        exact not_both_of_apart ((List.pairwise_cons.mp hd.2).1 b hbm) hw (hd.1 b (List.mem_cons_of_mem _ hbm)) (hsub q hx) hin

omit [LocalArea] [Host] H in
theorem two_region {rs : List (BitVec 64 × Nat)} {q : BitVec 64} : TranscriptTier.InRegions rs q ↔ InRegions rs q := Iff.rfl

omit [LocalArea] [Host] H in
/-- The transcript at a cut, with the blocks as the contracts ask them. -/
theorem ps_blocks (hps : PsIn rw ps t) {b : BitVec 64 × Nat} (hb : b ∈ (ps, psSize) :: ({ t.heap with proof := pv } : PsHeap).blocks) : b ∈ rw ∨ b ∈ pv.block 1 := by
  rcases List.mem_cons.mp hb with rfl | hb
  · exact .inl hps.state
  · unfold PsHeap.blocks at hb
    rw [List.append_assoc] at hb
    exact (List.mem_append.mp hb).elim .inr fun hb ↦ .inl (hps.opens b hb)

/-- **A call that may give the proof another block**, from the body: it writes the bytes `V` of the regions `rw` and the proof's old block. -/
theorem grown_step {Q : MachineData → Prop} {V : BitVec 64 → Prop} (hSr : Sr + LocalArea.bytes + 112 ≤ S) (h : KeptAt rt S σ T pool wp tb cell sc (depth m0 + 8) blocks W m0 σ' lines' (l1 ++ pv.block 1 ++ l2) st.data)
    (hpc : st.pc = Kraken.label! l) (hV : ∀ q, V q → InRegions rw q)
    (hrun : RtPre rt Sr σ' st.data → CallRule st.data → Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf st.data ∧ rspOf st'.data = rspOf st.data + 8#64 ∧ Q st'.data) ∨ AllocAbort st') st) (hr : Reaches s0 st)
    (stop : ∀ st', Reaches st st' → AllocAbort st' → R st')
    (hQ : ∀ m', Q m' → ∃ (σ'' : RtState) (pv' : VecHdr) (G : BitVec 64 → Prop), RtPostRel rt Sr σ' σ'' G (InRegions (pv.block 1)) st.data m' ∧ HoleKept st.data m' ∧ m'.df = false ∧
      (∀ q, G q → V q ∨ InRegions (pv.block 1) q) ∧ (∀ q, V q → ¬ σ''.own q) ∧ LiveSwap σ' σ'' (pv.block 1) (pv'.block 1) ∧ Moved Sr σ' σ'' st.data m' (pv.block 1) (pv'.block 1) ∧
      ∀ st' : MachineState, st'.data = m' → KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ'' lines' (l1 ++ pv'.block 1 ++ l2) m' → After m0 rw s0 st l [] (l1 ++ l2) st' V → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  refine callee_step H hSr h hpc hrun hr (fun st' h1 h2 ↦ .done _ (stop st' h1 h2)) fun m' hq ↦ ?_
  obtain ⟨σ'', pv', G, hp, hh, hdf, hG, hGo, hlive, hmv, cont⟩ := hQ m' hq
  have hn := own_nodup h
  have hsrc : ∀ b ∈ pv'.block 1, ∀ q, InRange b.1 b.2 q → σ'.own q ∨ (st.data.dmem.get? q).isNone ∨ InRegions (pv.block 1) q := fun b hb q hq ↦ by
    rcases hmv with e | hha
    · exact .inr (.inr ⟨b, e ▸ hb, hq⟩)
    · have := ((hha b hb).2.2 _ hq).1
      rwa [eq_add_off] at this
  have hdis : ∀ b ∈ l1 ++ l2, b ∉ pv.block 1 := fun b hb hx ↦ by
    have h1 := List.nodup_append.mp hn
    have h2 := List.nodup_append.mp h1.1
    exact (List.mem_append.mp hb).elim (fun hb ↦ h2.2.2 b hb b hx rfl) fun hb ↦ h1.2.2 b (List.mem_append_right _ hx) b hb rfl
  have hown : ∀ b ∈ l1 ++ l2, b ∈ l1 ++ pv.block 1 ++ l2 := fun b hb ↦ (List.mem_append.mp hb).elim (fun hb ↦ List.mem_append_left _ (List.mem_append_left _ hb)) (List.mem_append_right _)
  have hold : ∀ b ∈ pv.block 1, b ∈ l1 ++ pv.block 1 ++ l2 := fun b hb ↦ List.mem_append_left _ (List.mem_append_right _ hb)
  have hnew : ∀ b ∈ pv'.block 1, b ∉ l1 ++ l2 := fun b hb hx ↦ by
    have hl := h.own.live b (hown b hx)
    have hq := inRange_self (a := b.1) (h.la.2.2 b hl).2.2.2.2.1
    have hm := live_byte h.la hl hq
    rcases hsrc b hb _ hq with h1 | h1 | ⟨b', hb', h1⟩
    · exact hm.2 h1
    · exact not_none_of_some hm.1 h1
    · exact hdis b hx (own_eq h (hown b hx) (hold b' hb') hq h1 ▸ hb')
  refine ⟨σ'', G, InRegions (pv.block 1), V, pv.block 1, pv'.block 1, l1 ++ pv'.block 1 ++ l2, l1 ++ l2, [], hp, hh, hdf, hlive, hold, fun b hb ↦ ⟨hown b hb, hdis b hb⟩,
    fun q hq ↦ (hG q hq).elim (fun hq ↦ .inr (.inr (.inl ⟨hV q hq, hq⟩))) .inl, fun q hq ho ↦ (hG q hq).resolve_left fun hq ↦ hGo q hq ho, fun _ hq ↦ hq, hsrc, fun b hb ↦ ?_, ?_, fun st' e hk ha _ ↦ cont st' e hk ha⟩
  · rcases List.mem_append.mp hb with hb | hb
    · rcases List.mem_append.mp hb with hb | hb
      · exact .inl ⟨hown b (List.mem_append_left _ hb), hdis b (List.mem_append_left _ hb)⟩
      · exact .inr hb
    · exact .inl ⟨hown b (List.mem_append_right _ hb), hdis b (List.mem_append_right _ hb)⟩
  · have h1 := List.nodup_append.mp hn
    have h2 := List.nodup_append.mp h1.1
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨h2.1, VecHdr.block_nodup pv', fun a ha b hb e ↦ hnew b hb (List.mem_append_left _ (e ▸ ha))⟩, h1.2.1, fun a ha b hb e ↦ ?_⟩
    rcases List.mem_append.mp ha with ha | ha
    · exact h1.2.2 a (List.mem_append_left _ ha) b hb e
    · exact hnew a ha (List.mem_append_right _ (e ▸ hb))

/-- **The regions of the transcript are disjoint** at a cut, as the contracts ask it. -/
theorem ps_disjoint {f : Nat} {m : MachineData} (hps : PsIn rw ps t) (h : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines' own m) (hpv : ∀ b ∈ pv.block 1, b ∈ own)
    (hd : TranscriptTier.Disjoint ((ps, psSize) :: openBlocks t.heap)) (hpos : ∀ b ∈ openBlocks t.heap, 0 < b.2) : TranscriptTier.Disjoint ((ps, psSize) :: ({ t.heap with proof := pv } : PsHeap).blocks) := by
  have e : ({ t.heap with proof := pv } : PsHeap).blocks = pv.block 1 ++ openBlocks t.heap := by unfold PsHeap.blocks; rw [List.append_assoc]
  have hpw : ∀ b ∈ pv.block 1, NoWrap b.1 b.2 ∧ 0 < b.2 := fun b hb ↦ ⟨(h.la.2.2 b (h.own.live b (hpv b hb))).2.1, (h.la.2.2 b (h.own.live b (hpv b hb))).2.2.2.2.1⟩
  have hr : ∀ b ∈ pv.block 1, ∀ r ∈ rw, 0 < r.2 → Apart b.1 b.2 r.1 r.2 := fun b hb r hr h0 ↦
    Fragment.apart_of_disjoint (hpw b hb).2 h0 (hpw b hb).1 (rw_wrap H hr) fun q h1 h2 ↦ h.own_rw H (hpv b hb) h1 ⟨r, hr, h2⟩
  have hc := List.pairwise_cons.mp hd.2
  rw [e]
  refine ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, List.pairwise_append.mpr ⟨ProverAsm.Transcript.X64Tier.VecHdr.block_pairwise pv 1 _, hc.2, fun b hb r hm ↦ hr b hb r (hps.opens r hm) (hpos r hm)⟩⟩⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact hd.1 _ List.mem_cons_self
    · exact (List.mem_append.mp hr).elim (fun hr ↦ (hpw r hr).1) fun hr ↦ hd.1 r (List.mem_cons_of_mem _ hr)
  · rcases List.mem_append.mp hb with hb | hb
    · exact Apart.symm' (hr b hb _ hps.state (Nat.succ_pos _))
    · exact hc.1 b hb

omit [LocalArea] [Host] H in
/-- Two ranges of the `ProverState`. -/
theorem ps_off {a n v k : Nat} {q : BitVec 64} (hw : NoWrap ps psSize) (h1 : a + n ≤ 288) (h2 : v + k ≤ 288) (h0 : v < 288) (h3 : a + n ≤ v ∨ v + k ≤ a) (hq : InRange (ps + BitVec.ofNat 64 a) n q) :
    InRange ps psSize q ∧ ¬ InRange (ps + BitVec.ofNat 64 v) k q := by
  have e : psSize = 288 := rfl
  unfold NoWrap at hw
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨inRange_lt' (by omega), fun hx ↦ ?_⟩
  have hv : (ps + BitVec.ofNat 64 v).toNat = ps.toNat + v := toNat_add_ofNat _ _ (by omega)
  rw [inRange_iff (by show _ + _ ≤ _; omega), hv, toNat_add_ofNat _ _ (by omega)] at hx
  omega

/-- What `do_reserve_and_handle` asks, for the proof's bytes. -/
theorem reserve_pre (hSr : Sr + LocalArea.bytes + 112 ≤ S) (hps : PsIn rw ps t) (h : KeptAt rt S σ T pool wp tb cell sc (depth m0 + 8) blocks W m0 σ' lines' (l1 ++ pv.block 1 ++ l2) st.data)
    (hdi : reg st.data .rdi = ps + BitVec.ofNat 64 240) (hsi : (reg st.data .rsi).toNat = (t.proof ++ bytes).length) (hT : TranscriptIn σ' st.data.dmem ps t sp bytes pv) (hrt : RtPre rt Sr σ' st.data)
    (hcr : CallRule st.data) : ReservePreFor 1 1 false rt Sr σ' pv st.data := by
  have hw : NoWrap ps psSize := rw_wrap H hps.state
  have h288 : psSize = 288 := rfl
  have hold : ∀ b ∈ pv.block 1, b ∈ l1 ++ pv.block 1 ++ l2 := fun b hb ↦ List.mem_append_left _ (List.mem_append_right _ hb)
  have hv := hT.2.2.1
  have in16 : ∀ q, InRange (ps + BitVec.ofNat 64 240) 16 q → InRange ps psSize q := fun q hq ↦ (ps_off (v := 0) (k := 0) hw (by decide) (by decide) (by decide) (.inr (by decide)) hq).1
  have inrw : ∀ q, InRange ps psSize q → InRegions rw q := fun q hq ↦ ⟨_, hps.state, hq⟩
  have a240 : (ps + BitVec.ofNat 64 240).toNat = ps.toNat + 240 := toNat_add_ofNat _ _ (by unfold NoWrap at hw; omega)
  have hst := stack_wrap H h.rsp hSr
  have w16 : NoWrap (ps + BitVec.ofNat 64 240) 16 := by unfold NoWrap at hw ⊢; omega
  refine ⟨hcr, hrt, ?_, ?_, hv.2.1, nofun, ?_, ?_, ?_⟩
  · rw [hdi]; exact ⟨hv.1.1, hv.1.2.1⟩
  · rw [hsi]; exact hv.1.2.2.2
  · rw [hdi]
    have hpw : ∀ b ∈ pv.block 1, NoWrap b.1 b.2 ∧ 0 < b.2 := fun b hb ↦ ⟨(h.la.2.2 b (h.own.live b (hold b hb))).2.1, (h.la.2.2 b (h.own.live b (hold b hb))).2.2.2.2.1⟩
    refine ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, ProverAsm.Transcript.X64Tier.VecHdr.block_pairwise pv 1 _⟩⟩⟩
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact w16
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hst
      · exact (hpw r hr).1
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact Fragment.apart_of_disjoint (Nat.succ_pos _) (Nat.succ_pos _) w16 hst fun q h1 h2 ↦ H.stk_blocks (callee_off H h hSr h2) (inl_reg (inrw q (in16 q h1)))
      · exact Fragment.apart_of_disjoint (Nat.succ_pos _) (hpw r hr).2 w16 (hpw r hr).1 fun q h1 h2 ↦ h.own_rw H (hold r hr) h2 (inrw q (in16 q h1))
    · exact Fragment.apart_of_disjoint (Nat.succ_pos _) (hpw b hb).2 hst (hpw b hb).1 fun q h1 h2 ↦ h.own_stk H (hold b hb) h2 (callee_off H h hSr h1)
  · rintro q ⟨r, hr, hin⟩
    obtain rfl := List.mem_singleton.mp hr
    rw [hdi] at hin
    exact fun hx ↦ (h.mine H (by omega) (.inr (.inl (inrw q (in16 q hin))))).2.1 (.inl hx)
  · rw [hdi]
    exact fun l hl i hi hin ↦ (H.regs _ (List.mem_append_left _ hps.state)).2.2 l hl i hi (in16 _ hin)

/-- **The transcript after the growth**: the same, the proof in the block of `pv'`. -/
theorem grown_transcript {σ'' : RtState} {pv' : VecHdr} {st' : MachineState} (hps : PsIn rw ps t) (h : KeptAt rt S σ T pool wp tb cell sc (depth m0 + 8) blocks W m0 σ' lines' (l1 ++ pv.block 1 ++ l2) st.data)
    (hT : TranscriptIn σ' st.data.dmem ps t sp bytes pv) (ha : After m0 rw s0 st reserveSym [] (l1 ++ l2) st' (InRange (ps + BitVec.ofNat 64 240) 16))
    (hk : KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ'' lines' (l1 ++ pv'.block 1 ++ l2) st'.data) (hraw : ProverAsm.Statement.RawVec.RawVecAt st'.data.dmem (ps + BitVec.ofNat 64 240) pv')
    (hbl : BlocksLive σ'' st'.data.dmem (pv'.block 1)) (hby : BytesAt st'.data.dmem pv'.ptr (bytesOf st.data.dmem pv.ptr (1 * (t.proof ++ bytes).length))) (hsw : LiveSwap σ' σ'' (pv.block 1) (pv'.block 1))
    (hcap : (t.proof ++ bytes).length ≤ pv'.cap.toNat) : TranscriptIn σ'' st'.data.dmem ps t sp bytes pv' := by
  have hw : NoWrap ps psSize := rw_wrap H hps.state
  have hold : ∀ b ∈ pv.block 1, b ∈ l1 ++ pv.block 1 ++ l2 := fun b hb ↦ List.mem_append_left _ (List.mem_append_right _ hb)
  obtain ⟨hod, hop⟩ := open_facts h hT
  obtain ⟨hg, hP⟩ := hT
  have hv := hP.2.1
  have in16 : ∀ q, InRange (ps + BitVec.ofNat 64 240) 16 q → InRange ps psSize q := fun q hq ↦ (ps_off (v := 0) (k := 0) hw (by decide) (by decide) (by decide) (.inr (by decide)) hq).1
  have inrw : ∀ q, InRange ps psSize q → InRegions rw q := fun q hq ↦ ⟨_, hps.state, hq⟩
  have low : ∀ {a n : Nat}, a + n ≤ 288 → (a + n ≤ 240 ∨ 256 ≤ a) → ∀ q, InRange (ps + BitVec.ofNat 64 a) n q → st'.data.dmem.get? q = st.data.dmem.get? q := fun h1 h2 q hq ↦ by
    obtain ⟨h3, h4⟩ := ps_off hw h1 (by decide : 240 + 16 ≤ 288) (by decide) h2 hq
    exact ha.written q (inrw q h3) h4
  have hso : SameOutside st.data.dmem st'.data.dmem fun q ↦ st'.data.dmem.get? q ≠ st.data.dmem.get? q := fun q hq ↦ Classical.not_not.mp hq
  have hoff : ∀ b ∈ openBlocks t.heap, ∀ q, InRange b.1 b.2 q → ¬ InRange ps psSize q := fun b hb q hq hx ↦
    not_both_of_apart ((List.pairwise_cons.mp hod.2).1 b hb) hw (hod.1 b (List.mem_cons_of_mem _ hb)) hx hq
  refine ⟨hg, ps_put (h := { t.heap with proof := pv }) hP (ProverAsm.Transcript.X64Tier.FsAt.keep hP.1 hso fun i hi hx ↦ hx ?_)
    (ProverAsm.Transcript.X64Tier.bytesVecAt_of_grown hraw hbl hby hv.2.2 (hv.1.2.2.1.of_agree fun i hi ↦ ?_) (by omega)) (fun b hb ↦ (hsw b).mpr (.inl ⟨(hop b hb).2, fun hx ↦ ?_⟩)) ?_
    (ps_disjoint H hps hk (fun b hb ↦ List.mem_append_left _ (List.mem_append_right _ hb)) hod fun b hb ↦ (hop b hb).1)⟩
  · refine low (a := 0) (n := 240) (by decide) (.inl (by decide)) _ ?_
    rw [BitVec.add_zero]
    exact inRange_lt' hi
  · refine low (a := 256) (n := 8) (by decide) (.inr (by decide)) _ ?_
    rw [show ps + BitVec.ofNat 64 TranscriptTier.proofOff + 16#64 = ps + BitVec.ofNat 64 256 from BitVec.add_assoc ..]
    exact inRange_lt' hi
  · exact h.own_rw H (hold b hx) (inRange_self (hop b hb).1) ⟨b, hps.opens b hb, inRange_self (hop b hb).1⟩
  · rintro q (hq | ⟨b, hb, hq⟩)
    · exact low (by decide) (.inr (by decide)) q hq
    · exact ha.written q ⟨b, hps.opens b hb, hq⟩ fun hx ↦ hoff b hb q hq (in16 q hx)

/-- **The growth of the proof** by `n` bytes at least, when it has no room for them. -/
theorem reserve_step (hres : ReserveFull AllocAbort rt Sr) (hSr : Sr + LocalArea.bytes + 112 ≤ S) (hps : PsIn rw ps t)
    (h : KeptAt rt S σ T pool wp tb cell sc (depth m0 + 8) blocks W m0 σ' lines' (l1 ++ pv.block 1 ++ l2) st.data) (hpc : st.pc = Kraken.label! reserveSym)
    (hdi : reg st.data .rdi = ps + BitVec.ofNat 64 240) (hsi : (reg st.data .rsi).toNat = (t.proof ++ bytes).length) (hdx : (reg st.data .rdx).toNat = n) (hfull : pv.cap.toNat < (t.proof ++ bytes).length + n)
    (hlen : (t.proof ++ bytes).length + n < 2 ^ 62) (hT : TranscriptIn σ' st.data.dmem ps t sp bytes pv) (hr : Reaches s0 st) (stop : ∀ st', Reaches st st' → AllocAbort st' → R st')
    (cont : ∀ st' σ'' pv', KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ'' lines' (l1 ++ pv'.block 1 ++ l2) st'.data →
      After m0 rw s0 st reserveSym [] (l1 ++ l2) st' (InRange (ps + BitVec.ofNat 64 240) 16) → (t.proof ++ bytes).length + n ≤ pv'.cap.toNat → pv'.cap.toNat < 2 ^ 63 →
      TranscriptIn σ'' st'.data.dmem ps t sp bytes pv' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hw : NoWrap ps psSize := rw_wrap H hps.state
  have h288 : psSize = 288 := rfl
  have hold : ∀ b ∈ pv.block 1, b ∈ l1 ++ pv.block 1 ++ l2 := fun b hb ↦ List.mem_append_left _ (List.mem_append_right _ hb)
  obtain ⟨hod, hop⟩ := open_facts h hT
  obtain ⟨hg, hP⟩ := hT
  have hv := hP.2.1
  have in16 : ∀ q, InRange (ps + BitVec.ofNat 64 240) 16 q → InRange ps psSize q := fun q hq ↦ (ps_off (v := 0) (k := 0) hw (by decide) (by decide) (by decide) (.inr (by decide)) hq).1
  have inrw : ∀ q, InRange ps psSize q → InRegions rw q := fun q hq ↦ ⟨_, hps.state, hq⟩
  have a240 : (ps + BitVec.ofNat 64 240).toNat = ps.toNat + 240 := toNat_add_ofNat _ _ (by unfold NoWrap at hw; omega)
  have hst := stack_wrap H h.rsp hSr
  have w16 : NoWrap (ps + BitVec.ofNat 64 240) 16 := by unfold NoWrap at hw ⊢; omega
  refine grown_step H hSr h hpc (fun q hq ↦ inrw q (in16 q hq)) (fun hrt hcr ↦ ?_) hr stop (Q := ReservePostFor 1 1 rt Sr σ' pv st.data) fun m' hq ↦ ?_
  · have := hres σ' pv st.data (reserve_pre H hSr hps h hdi hsi ⟨hg, hP⟩ hrt hcr) (by rw [hsi, hdx]; exact hfull) (by rw [hsi, hdx]; exact hlen)
    rwa [← hpc] at this
  · obtain ⟨σ'', pv', hp, hraw, hcap, hlt, -, hbl, hby, hlv, hmv, hno, -, hh, hdf⟩ := hq
    rw [hdi] at hp hraw hno
    rw [hsi] at hcap hby
    rw [hdx] at hcap
    refine ⟨σ'', pv', _, hp, hh, hdf, fun q hq ↦ hq, fun q hq ↦ hno q ⟨_, List.mem_singleton_self _, hq⟩, ProverAsm.Transcript.X64Tier.liveSwap_of_grown h.la.2.1 hlv, hmv, fun st' e hk ha ↦ ?_⟩
    subst e
    exact cont st' σ'' pv' hk ha hcap (by omega) (grown_transcript H hps h ⟨hg, hP⟩ ha hk hraw hbl hby (ProverAsm.Transcript.X64Tier.liveSwap_of_grown h.la.2.1 hlv) (by omega))

/-- **`add_scalar`** of the element at the word `o` of the frame. -/
theorem add_scalar_step {Sx : Nat} {x : E} (hadd : AddScalarAbort rt Sx) (hSx : addScalarStack Sx + LocalArea.bytes + 112 ≤ S) (Rc : RoAt S σ T pool wp tb cell sc blocks rw m0 [(TranscriptTier.rcAddr, rcSize)]) (hrc : RcAt m0.dmem)
    (hps : PsIn rw ps t) (h : KeptAt rt S σ T pool wp tb cell sc (depth m0 + 8) blocks W m0 σ' lines' (l1 ++ pv.block 1 ++ l2) st.data) (hpc : st.pc = Kraken.label! addScalarSym)
    (hdi : reg st.data .rdi = ps) (hsi : reg st.data .rsi = gf m0 o) (ho : o + 24 ≤ LocalArea.bytes) (hx : BytesAt st.data.dmem (gf m0 o) x.toBytes) (hlen : (t.proof ++ bytes).length < 2 ^ 61)
    (hT : TranscriptIn σ' st.data.dmem ps t sp bytes pv) (hr : Reaches s0 st) (stop : ∀ st', Reaches st st' → AllocAbort st' → R st')
    (cont : ∀ st' σ'' pv', KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ'' lines' (l1 ++ pv'.block 1 ++ l2) st'.data → After m0 rw s0 st addScalarSym [] (l1 ++ l2) st' (InRange ps psSize) →
      TranscriptIn σ'' st'.data.dmem ps t (observed sp x) (bytes ++ x.toBytes) pv' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hw : NoWrap ps psSize := rw_wrap H hps.state
  have hold : ∀ b ∈ pv.block 1, b ∈ l1 ++ pv.block 1 ++ l2 := fun b hb ↦ List.mem_append_left _ (List.mem_append_right _ hb)
  obtain ⟨hg, hP⟩ := hT
  have inrw : ∀ q, InRange ps psSize q → InRegions rw q := fun q hq ↦ ⟨_, hps.state, hq⟩
  have hst := stack_wrap H h.rsp hSx
  have rcw := (Rc.off _ (List.mem_singleton_self _)).1
  have rcb : ∀ q, InRange TranscriptTier.rcAddr rcSize q → _ := fun q hq ↦ Rc.now H h ⟨_, List.mem_singleton_self _, hq⟩
  refine grown_step H hSx h hpc inrw (fun hrt hcr ↦ ?_) hr stop
    (Q := fun m' ↦ AddScalarPost rt Sx σ' sp (t.proof ++ bytes) t.openings { t.heap with proof := pv } x st.data m' ∧ HoleKept st.data m') fun m' ⟨hq, hh⟩ ↦ ?_
  · have := hadd σ' sp (t.proof ++ bytes) t.openings { t.heap with proof := pv } x hlen st.data ⟨⟨h.df, hcr.1, hrt, by rw [hdi]; exact hP, ?_, ?_, ?_⟩, ?_, hg, by rw [hsi]; exact hx⟩
    · rwa [← hpc] at this
    · rw [hdi, hsi]
      have hd := hP.2.2.2.2.2.2
      have hb : ∀ r ∈ (ps, psSize) :: ({ t.heap with proof := pv } : PsHeap).blocks, NoWrap r.1 r.2 ∧ 0 < r.2 ∧ ∀ q, InRange r.1 r.2 q → InRegions rw q ∨ ∃ b ∈ l1 ++ pv.block 1 ++ l2, InRange b.1 b.2 q := fun r hm ↦ by
        refine ⟨hd.1 r hm, ?_, fun q hq ↦ (ps_blocks hps hm).imp (fun hr ↦ ⟨r, hr, hq⟩) fun hr ↦ ⟨r, hold r hr, hq⟩⟩
        rcases List.mem_cons.mp hm with rfl | hm
        · exact Nat.succ_pos _
        · exact (h.la.2.2 r (ProverAsm.Transcript.X64Tier.ProverStateAt.live hP r hm)).2.2.2.2.1
      have offs : ∀ r ∈ (ps, psSize) :: ({ t.heap with proof := pv } : PsHeap).blocks, ∀ q, InRange r.1 r.2 q → ¬ scratchRet m0 S q := fun r hm q hq hs ↦
        ((hb r hm).2.2 q hq).elim (fun hx ↦ H.stk_blocks hs (inl_reg hx)) fun ⟨b, hb, hx⟩ ↦ h.own_stk H hb hx hs
      refine ⟨fun r hm ↦ ?_, List.pairwise_cons.mpr ⟨fun r hm ↦ ?_, List.pairwise_cons.mpr ⟨fun r hm ↦ ?_, List.pairwise_cons.mpr ⟨fun r hm ↦ ?_, hd.2⟩⟩⟩⟩
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact hst
        rcases List.mem_cons.mp hm with rfl | hm
        · exact rcw
        rcases List.mem_cons.mp hm with rfl | hm
        · exact gf_wrap H ho
        · exact (hb r hm).1
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact Fragment.apart_of_disjoint (Nat.succ_pos _) (Nat.succ_pos _) hst rcw fun q h1 h2 ↦ (rcb q h2).2.2.2.2.2 (callee_off H h hSx h1)
        rcases List.mem_cons.mp hm with rfl | hm
        · exact Fragment.apart_of_disjoint (Nat.succ_pos _) (Nat.succ_pos _) hst (gf_wrap H ho) fun q h1 h2 ↦ by obtain ⟨i, hi, rfl, -⟩ := gf_in h2 ho; exact gf_ret H h.rsp hSx hi h1
        · exact Fragment.apart_of_disjoint (Nat.succ_pos _) (hb r hm).2.1 hst (hb r hm).1 fun q h1 h2 ↦ offs r hm q h2 (callee_off H h hSx h1)
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact Fragment.apart_of_disjoint (Nat.succ_pos _) (Nat.succ_pos _) rcw (gf_wrap H ho) fun q h1 h2 ↦ by obtain ⟨i, hi, rfl, -⟩ := gf_in h2 ho; exact (rcb _ h1).2.2.2.2.2 (gf_slot H hi)
        · refine Fragment.apart_of_disjoint (Nat.succ_pos _) (hb r hm).2.1 rcw (hb r hm).1 fun q h1 h2 ↦ ?_
          have hl : Lent S (addScalarStack Sx) rw (l1 ++ pv.block 1 ++ l2) m0 st.data [r] := fun r' hr' ↦ by
            obtain rfl := List.mem_singleton.mp hr'
            exact ⟨(hb r' hm).1, fun q hq ↦ ⟨((hb r' hm).2.2 q hq).elim (fun hx ↦ .inr (.inl hx)) fun hx ↦ .inr (.inr hx), fun hx ↦ offs r' hm q hq (callee_off H h hSx hx)⟩⟩
          exact hl.ro H h Rc ⟨r, List.mem_singleton_self _, h2⟩ ⟨_, List.mem_singleton_self _, h1⟩
      · exact Fragment.apart_of_disjoint (Nat.succ_pos _) (hb r hm).2.1 (gf_wrap H ho) (hb r hm).1 fun q h1 h2 ↦ by obtain ⟨i, hi, rfl, -⟩ := gf_in h1 ho; exact offs r hm _ h2 (gf_slot H hi)
    · rw [hdi, hsi]
      rintro q ⟨r, hm, hq⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      · exact fun hx ↦ (h.mine H (by omega) (.inr (.inl (inrw q hq)))).2.1 (.inl hx)
      · exact (rcb q hq).2.2.1
      · obtain ⟨i, hi, rfl, -⟩ := gf_in hq ho
        exact fun hx ↦ (h.back (.inl hx)).elim (H.stk_rt (gf_slot H hi)).2 fun ⟨r, hr, hin⟩ ↦ H.stk_blocks (gf_slot H hi) ⟨r, List.mem_append_right _ hr, hin⟩
    · rw [hdi]
      exact (H.regs _ (List.mem_append_left _ hps.state)).2.2
    · exact fun i hi ↦ ((rcb _ (inRange_lt' (by rwa [rc_length] at hi))).1).trans (hrc i hi)
  · obtain ⟨σ'', pv', hp, hP', hlv, hmv, hno, -, hdf⟩ := hq
    rw [hdi] at hp hP' hno
    refine ⟨σ'', pv', _, hp, hh, hdf, fun q hq ↦ hq.imp_right fun hq ↦ hq.resolve_right id, fun q hq ↦ hno q ⟨_, List.mem_singleton_self _, hq⟩, hlv, hmv, fun st' e hk ha ↦ ?_⟩
    subst e
    exact cont st' σ'' pv' hk ha ⟨(ProverAsm.Transcript.X64Tier.AddRoot.observed_ground _ _).trans hg, by rw [List.append_assoc] at hP'; exact hP'⟩

end

end

#guard_axioms ps_put
#guard_axioms duplex_step
#guard_axioms grown_step
#guard_axioms reserve_step
#guard_axioms add_scalar_step

end ProverAsm.Bus.X64.BodyKit

