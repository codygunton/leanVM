module

public import ProverX64V3Clmul.Hints.Insert.Room

/-!
# The runtime across `Index::insert`'s growth (x86-64)

The growth calls `malloc`, `calloc`, `free` and `Index::insert` itself, and writes its frame, the
`Index` and the blocks it allocated. `RtI` (the runtime from the entry, `Facts.lean`) carries across
each:

- `RtI.step`: the function's own writes, in its stack, the `Index` or the tracked blocks;
- `RtPre.of_frame_down`: the runtime's precondition at a call, RSP below the entry's;
- `Frame.after_call`: a callee's `RtPost` chained after the function's `Frame`, its gifts absorbed
  when they were the runtime's or not data memory at the entry;
- `handed_apart`, `handed_src`: a block an allocator handed out is apart from what was data memory
  the runtime did not own, and was the runtime's or not data memory at the entry.
-/

namespace ProverX64V3Clmul.Hints.Insert

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Model.Hints
open ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.KeccakGkr LeanVM.Parameters

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σc σ' : RtState} {m0 d d' : MachineData}
  {old : List Region} {Q : RtState → Prop} {bs : List Region}

omit [Kraken.Labels] in
theorem scratch_ret {m : MachineData} {n : Nat} {p : BitVec 64} (h : scratch m n p) :
    scratchRet m n p := by
  unfold scratch InRange at h; unfold scratchRet InRange; omega

/-- **The runtime's precondition at a call**: RSP `j` below the entry's, `S + j` of the entry's `T`
bytes of stack, the gifts off the entry's stack. -/
theorem RtPre.of_frame_down {T S' j : Nat} {W G : BitVec 64 → Prop} {m : MachineData}
    (h : RtPre rt T σ m0) (hf : Frame rt σ σ' W G m0 m)
    (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 j) (hSj : S' + j ≤ T)
    (hG : ∀ p, G p → ¬ scratchRet m0 T p) : RtPre rt S' σ' m := by
  obtain ⟨⟨hT, htop, hmap⟩, -, -, hsc, -, hgo⟩ := h
  obtain ⟨hk, hinv, hla, -, ho, hgs, -⟩ := hf
  have hrm : (rspOf m).toNat = (rspOf m0).toNat - j := by rw [hr]; exact toNat_sub_of_le (by omega)
  have hin : ∀ p, scratchRet m S' p → scratchRet m0 T p := fun p hp ↦ by
    rw [scratchRet_iff (by rw [hrm]; omega) (by rw [hrm]; omega), hrm] at hp
    rw [scratchRet_iff hT htop]
    omega
  have hmap0 : ∀ p, scratchRet m0 T p → (m0.dmem.get? p).isSome = true := fun p hp ↦ by
    unfold scratchRet InRange at hp
    have := hmap _ hp
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
  refine ⟨⟨by rw [hrm]; omega, by rw [hrm]; omega, fun i hi ↦ hk _ (hmap0 _ (hin _ ?_))⟩, hinv,
    hla, fun p hp ho' ↦ ?_, hgs, fun l hl i hi hp ↦ hgo l hl i hi (hin _ hp)⟩
  · have hS : S' ≤ (rspOf m).toNat := by rw [hrm]; omega
    rw [scratchRet_iff hS (by rw [hrm]; omega), toNat_add_of_lt (by rw [toNat_sub_of_le hS]; omega),
      toNat_sub_of_le hS]
    omega
  · have hp0 := hin p hp
    rcases ho p ho' with h | h | h
    · exact hsc p hp0 h
    · exact not_isNone_of_isSome (hmap0 p hp0) h
    · exact hG p h hp0

/-- **Gifts absorbed**: bytes given to the runtime that were the runtime's, not data memory or
already gifts at the entry. -/
theorem Frame.absorb {W G X : BitVec 64 → Prop} (h : Frame rt σ σ' W (fun p ↦ G p ∨ X p) m0 d)
    (hX : ∀ p, X p → σ.own p ∨ (m0.dmem.get? p).isNone ∨ G p) : Frame rt σ σ' W G m0 d := by
  obtain ⟨hk, hinv, hla, hso, ho, hgs⟩ := h
  refine ⟨hk, hinv, hla, fun p hp ↦ hso p fun h ↦ hp ?_, fun p hp ↦ ?_, hgs⟩
  · rcases h with h | h | (h | h) | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · rcases hX p h with h | h | h
      · exact .inl h
      · exact .inr (.inr (.inr h))
      · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  · rcases ho p hp with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · exact hX p h

/-- A byte of the stack the function writes, the runtime's at no time. -/
theorem wr_not_own (hpre : RtPre rt (S + insertFrame) σ m0)
    (hF : Frame rt σ σc (WrI S m0) (GI m0 old) m0 d) (hWG : ∀ p, WrI S m0 p → ¬ GI m0 old p)
    {p : BitVec 64} (hp : WrI S m0 p) : ¬ σc.own p := fun ho ↦ by
  have hs : scratchRet m0 (S + insertFrame) p := scratch_ret hp
  rcases hF.2.2.2.2.1 p ho with h | h | h
  · exact hpre.2.2.2.1 p hs h
  · have hm : (m0.dmem.get? p).isSome := by
      have := hpre.1.2.2 (p - (rspOf m0 - BitVec.ofNat 64 (S + insertFrame))).toNat hs
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
    exact not_isNone_of_isSome hm h
  · exact hWG p hp h

/-- **The function's own writes**: in its stack, the `Index` or the tracked blocks, which are the
runtime's, not data memory or old at the entry. -/
theorem RtI.step (hpre : RtPre rt (S + insertFrame) σ m0) (hrun : RtI rt S σ m0 old Q bs d)
    (hgot : GotApart (aOf m0) indexBytes)
    (hsrc : ∀ p, InRegions bs p → σ.own p ∨ Unm m0 p ∨ InRegions old p)
    (hWG : ∀ p, WrI S m0 p → ¬ GI m0 old p) (hk : Kept d.dmem d'.dmem) {X : BitVec 64 → Prop}
    (hso : SameOutside d.dmem d'.dmem X)
    (hX : ∀ q, X q → WrI S m0 q ∨ InRange (aOf m0) indexBytes q ∨ InRegions bs q)
    (hh : HoleKept d d') : RtI rt S σ m0 old Q bs d' := by
  obtain ⟨σc, hQ, hF, hbl, hno, hhk⟩ := hrun
  have hla : LiveApart σc d.dmem := hF.2.2.1
  have hgs : GotSlots σc d.dmem := hF.2.2.2.2.2.1
  have hblk : ∀ q, InRegions bs q →
      (σ.own q ∨ WrI S m0 q ∨ GI m0 old q ∨ (m0.dmem.get? q).isNone) ∧ ¬ σc.own q ∧
      ∀ l ∈ runtimeSyms, ∀ i < 8, q ≠ gotAddr l + BitVec.ofNat 64 i := by
    intro q hq
    obtain ⟨b, hb, hqb⟩ := hq
    have hl := (hbl b hb).1
    refine ⟨?_, not_own_of_live hla hl hqb, fun l hl' i hi he ↦
      not_got_of_live hgs hl hl' hi (he ▸ hqb)⟩
    rcases hsrc q ⟨b, hb, hqb⟩ with h | h | h
    · exact .inl h
    · exact .inr (.inr (.inr h))
    · exact .inr (.inr (.inl (.inr h)))
  have hF' : Frame rt σ σc (WrI S m0) (GI m0 old) m0 d' := by
    refine Frame.step hF hk hso (fun q hq ↦ ?_) fun l hl i hi hq ↦ ?_
    · rcases hX q hq with hq | hq | hq
      · exact ⟨.inr (.inl hq), wr_not_own hpre hF hWG hq⟩
      · exact ⟨.inr (.inr (.inl (.inl hq))), hno q ⟨_, List.mem_singleton_self _, hq⟩⟩
      · exact ⟨(hblk q hq).1, (hblk q hq).2.1⟩
    · rcases hX _ hq with hq | hq | hq
      · exact hpre.2.2.2.2.2 l hl i hi (scratch_ret hq)
      · exact hgot l hl i hi hq
      · exact (hblk _ hq).2.2 l hl i hi rfl
  exact ⟨σc, hQ, hF', fun b hb ↦ ⟨(hbl b hb).1, fun i hi ↦ hk _ ((hbl b hb).2.1 i hi),
    (hbl b hb).2.2⟩, hno, hhk.trans hh⟩

/-- **A callee's run after the function's**: its `RtPost` from the call `m1`, RSP `80` below the
entry's, its scratch stack in the function's, its gifts `Gc` absorbed. -/
theorem Frame.after_call {m1 m2 : MachineData} {Gc : BitVec 64 → Prop}
    (hF : Frame rt σ σc (WrI S m0) (GI m0 old) m0 m1)
    (hr : rspOf m1 = rspOf m0 - BitVec.ofNat 64 insertFrame)
    (hs : S + insertFrame ≤ (rspOf m0).toNat) (hpost : RtPost rt S σc σ' Gc m1 m2)
    (hG : ∀ p, Gc p → σ.own p ∨ (m0.dmem.get? p).isNone ∨ GI m0 old p) :
    Frame rt σ σ' (WrI S m0) (GI m0 old) m0 m2 := by
  have h := hF.trans (Frame.of_post hpost)
  have hW : ∀ p, (WrI S m0 p ∨ scratch m1 S p) → WrI S m0 p := fun p hp ↦ by
    rcases hp with hp | hp
    · exact hp
    · have hIF : insertFrame = 80 := rfl
      have hrm : (rspOf m1).toNat = (rspOf m0).toNat - insertFrame := by
        rw [hr]; exact toNat_sub_of_le (by omega)
      rw [scratch_iff (by rw [hrm]; omega), hrm] at hp
      show scratch m0 (S + insertFrame) p
      rw [scratch_iff hs]
      omega
  exact Frame.absorb (h.mono hW fun _ h ↦ h) hG

omit [Kraken.Labels] in
/-- **A handed-out block is apart** from a range of data memory the runtime did not own. -/
theorem handed_apart {d1 : DataMem} {b r : BitVec 64} {N M : Nat} (hN : 0 < N) (hM : 0 < M)
    (hb : ∀ i < N, σc.own (b + BitVec.ofNat 64 i) ∨ (d1.get? (b + BitVec.ofNat 64 i)).isNone)
    (hr : ∀ i < M, (d1.get? (r + BitVec.ofNat 64 i)).isSome ∧ ¬ σc.own (r + BitVec.ofNat 64 i)) :
    Apart b N r M := by
  by_contra hc
  obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hN hM hc
  obtain ⟨i, hi, rfl⟩ := addr_of_range (n := N) h1 h2
  obtain ⟨j, hj, he⟩ := addr_of_range (n := M) h3 h4
  rcases hb i hi with h | h
  · exact (hr j hj).2 (he ▸ h)
  · exact not_isNone_of_isSome (he ▸ (hr j hj).1) h

end

end ProverX64V3Clmul.Hints.Insert
