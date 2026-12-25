module

public import ProverX64V3Clmul.Hints.Insert.GrowBase

/-!
# `Index::insert`'s growth: its context (x86-64)

`GC`: what holds at each cut of the growth, memory `d`: the entry's precondition, the runtime from
the entry (`RtI`) with the live blocks `Q` and the tracked blocks `bs`, which were the runtime's, not
data memory or old at the entry and are apart from the stack and the `Index`, and the old slots in
place. `GC.region`: a byte of the `Index` or a tracked block is no byte of the runtime's, of the
callees' stack or of a GOT slot. `callEff_of`: a callee's `RtPost` as `At2.call`'s `CallEff`.
-/

namespace ProverX64V3Clmul.Hints.Insert

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Model.Hints
open ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.KeccakGkr LeanVM.Parameters

@[expose] public section

/-- **The growth's context**, at memory `d`. -/
structure GC [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (hc : IndexHdr) (t : Index)
    (m0 : MachineData) (Q : RtState → Prop) (bs : List Region) (d : MachineData) : Prop where
  pre : BasePre rt S σ hc t m0
  grow : t.slots.size < 2 * (t.len + 1)
  df : d.df = false
  run : RtI rt S σ m0 (hc.blocks t.slots.size) Q bs d
  src : ∀ p, InRegions bs p → σ.own p ∨ Unm m0 p ∨ InRegions (hc.blocks t.slots.size) p
  apart : Disjoint (stackRegion m0 (S + insertFrame) :: (aOf m0, indexBytes) :: bs)
  oldS : ∀ i (hi : i < t.slots.size),
    SlotAt d.dmem (hc.slots + BitVec.ofNat 64 (16 * i)) t.slots[i]

end

public section

theorem disjoint_cons {c : Region} {L : List Region} (h : Disjoint L) (hc : NoWrap c.1 c.2)
    (ha : ∀ r ∈ L, Apart c.1 c.2 r.1 r.2) : Disjoint (c :: L) :=
  ⟨fun r hr ↦ (List.mem_cons.mp hr).elim (fun h ↦ h ▸ hc) (h.1 r), List.pairwise_cons.mpr ⟨ha, h.2⟩⟩

theorem disjoint_perm {L L' : List Region} (hp : L.Perm L') (h : Disjoint L) : Disjoint L' :=
  ⟨fun r hr ↦ h.1 r (hp.mem_iff.mpr hr), (hp.pairwise_iff fun h ↦ Or.symm h).mp h.2⟩

theorem disjoint_sublist {L L' : List Region} (hs : L'.Sublist L) (h : Disjoint L) : Disjoint L' :=
  ⟨fun r hr ↦ h.1 r (hs.subset hr), h.2.sublist hs⟩

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {hc : IndexHdr} {t : Index}
  {m0 : MachineData} {Q : RtState → Prop} {bs : List Region} {d : MachineData}

theorem GC.geo (h : GC rt S σ hc t m0 Q bs d) :
    Geo (rspOf m0).toNat S (aOf m0).toNat hc.slots.toNat hc.tags.toNat t.slots.size :=
  geo_of h.pre.2.2.2.2.1.2.2.1 h.pre.1.1.1

/-- A byte of the entry's stack is no byte of the `Index` or an old block. -/
theorem GC.stkGI (h : GC rt S σ hc t m0 Q bs d) {p : BitVec 64}
    (hp : scratchRet m0 (S + insertFrame) p) : ¬ GI m0 (hc.blocks t.slots.size) p := by
  have G := h.geo
  have hs := h.pre.1.1.1
  have hIF : insertFrame = 80 := rfl
  have hst : (rspOf m0 - BitVec.ofNat 64 (S + insertFrame)).toNat =
      (rspOf m0).toNat - (S + insertFrame) := toNat_sub_of_le hs
  have := G.r8
  have hp' : (rspOf m0).toNat - (S + 80) ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat + 8 := by
    unfold scratchRet at hp
    rw [Runtime.inRange_iff (by rw [hst]; omega), hst] at hp; omega
  rintro (hq | hq)
  · rw [Runtime.inRange_iff G.a] at hq
    have := G.a_st; omega
  · have := inRegions_blocks G.sl G.t hq
    have := G.sl_st; have := G.t_st; omega

theorem GC.wrGI (h : GC rt S σ hc t m0 Q bs d) {p : BitVec 64} (hp : WrI S m0 p) :
    ¬ GI m0 (hc.blocks t.slots.size) p :=
  h.stkGI (scratch_ret hp)

/-- A byte of the entry's stack is not the runtime's at any cut. -/
theorem GC.stk_not_own (h : GC rt S σ hc t m0 Q bs d) {σc : RtState} {d' : MachineData}
    (hF : Frame rt σ σc (WrI S m0) (GI m0 (hc.blocks t.slots.size)) m0 d') {p : BitVec 64}
    (hp : scratchRet m0 (S + insertFrame) p) : ¬ σc.own p := fun ho ↦ by
  have hpre := h.pre.1
  rcases hF.2.2.2.2.1 p ho with h' | h' | h'
  · exact hpre.2.2.2.1 p hp h'
  · exact not_isNone_of_isSome (mapped_at hpre.1.2.2 hp) h'
  · exact h.stkGI hp h'

/-- A byte of the entry's stack (the callees', the frame, the return address) is no byte of the
`Index` or a tracked block. -/
theorem GC.stk_apart (h : GC rt S σ hc t m0 Q bs d) {p : BitVec 64}
    (hp : scratchRet m0 (S + insertFrame) p) :
    ¬ InRange (aOf m0) indexBytes p ∧ ¬ InRegions bs p := by
  obtain ⟨hnw, hpw⟩ := h.apart
  have hs0 : NoWrap (stackRegion m0 (S + insertFrame)).1 (stackRegion m0 (S + insertFrame)).2 :=
    hnw _ (List.mem_cons_self ..)
  have hp0 : InRange (stackRegion m0 (S + insertFrame)).1 (stackRegion m0 (S + insertFrame)).2 p :=
    hp
  have hp' := (Runtime.inRange_iff hs0).mp hp0
  rw [List.pairwise_cons] at hpw
  refine ⟨fun hq ↦ ?_, fun ⟨r, hr, hq⟩ ↦ ?_⟩
  · have ha := hpw.1 _ (List.mem_cons_self ..)
    have hnwA : NoWrap (aOf m0) indexBytes := hnw _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hq' := (Runtime.inRange_iff hnwA).mp hq
    unfold Apart at ha
    dsimp only at ha hq' hp'
    omega
  · have ha := hpw.1 r (List.mem_cons_of_mem _ hr)
    have hnwr : NoWrap r.1 r.2 :=
      hnw r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
    have hq' := (Runtime.inRange_iff hnwr).mp hq
    unfold Apart at ha
    omega

omit [Kraken.Labels] in
/-- Slots in place where memory agrees on their block. -/
theorem slots_of_agree {d d' : DataMem} {b : BitVec 64} {s : Array (K × Nat)}
    (h : ∀ i (hi : i < s.size), SlotAt d (b + BitVec.ofNat 64 (16 * i)) s[i])
    (hag : ∀ q, InRange b (16 * s.size) q → d'.get? q = d.get? q) :
    ∀ i (hi : i < s.size), SlotAt d' (b + BitVec.ofNat 64 (16 * i)) s[i] := by
  intro i hi
  obtain ⟨h1, h2⟩ := h i hi
  have hq : ∀ j < 12, d'.get? (b + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 j) =
      d.get? (b + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 j) := fun j hj ↦
    hag _ (inRange_off (by omega))
  refine ⟨h1.of_agree fun j hj ↦ hq j (by omega), h2.of_agree fun j hj ↦ ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hq (8 + j) (by omega)

/-- **The function's own writes** at a cut of the growth: in its stack, the `Index` or the tracked
blocks, none in the old slots. -/
theorem GC.step (h : GC rt S σ hc t m0 Q bs d) {d' : MachineData} (hk : Kept d.dmem d'.dmem)
    {X : BitVec 64 → Prop} (hso : SameOutside d.dmem d'.dmem X)
    (hX : ∀ q, X q → WrI S m0 q ∨ InRange (aOf m0) indexBytes q ∨ InRegions bs q)
    (hXo : ∀ q, X q → ¬ InRange hc.slots (16 * t.slots.size) q) (hdf : d'.df = false)
    (hh : HoleKept d d') : GC rt S σ hc t m0 Q bs d' :=
  ⟨h.pre, h.grow, hdf, RtI.step h.pre.1 h.run h.pre.2.2.2.2.1.2.2.2.2 h.src (fun _ hp ↦ h.wrGI hp)
    hk hso hX hh, h.src, h.apart, slots_of_agree h.oldS fun q hq ↦ hso q fun hx ↦ hXo q hx hq⟩

/-- The `Index` and the tracked blocks, data memory the runtime does not own. -/
theorem GC.mine (h : GC rt S σ hc t m0 Q bs d) {p : BitVec 64}
    (hp : InRange (aOf m0) indexBytes p ∨ InRegions bs p) :
    ∃ σc, Q σc ∧ ¬ σc.own p ∧ (d.dmem.get? p).isSome := by
  obtain ⟨σc, hQ, hF, hbl, hno, -⟩ := h.run
  refine ⟨σc, hQ, ?_⟩
  rcases hp with hp | ⟨b, hb, hp⟩
  · exact ⟨hno p ⟨_, List.mem_singleton_self _, hp⟩,
      mapped_at (h.pre.2.2.2.2.1.2.1.of_kept hF.1) hp⟩
  · exact ⟨not_own_of_live hF.2.2.1 (hbl b hb).1 hp, mapped_at (hbl b hb).2.1 hp⟩

end

end ProverX64V3Clmul.Hints.Insert
