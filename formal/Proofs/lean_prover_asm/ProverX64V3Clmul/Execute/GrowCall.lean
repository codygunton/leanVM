module

public import ProverX64V3Clmul.Execute.GrowRun

/-!
# `Mem::grow`'s calls (x86-64)

What the run keeps (`Carry`, `GrowRun.lean`) across `grow_one`, the call that may move the page
table's block (`Carry.regrow`), and the facts about the bytes the run gave the runtime (`FreshB`)
that it needs: such a byte is not the `Mem`'s (`GrowPre.mem_not_fresh`), and no block live at the
entry but the table's has one (`GrowPre.not_old`).
-/

namespace ProverX64V3Clmul.Execute.Grow

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Calib
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.KeccakGkr (Frame Frame.trans Frame.mono Frame.of_post toNat_add_of_lt
  scratchRet_iff scratch_iff isNone_of_kept not_isNone_of_isSome)

/-! ## Generic facts -/

public section

/-- A byte in a range of mapped bytes is mapped. -/
theorem isSome_of_mapped {d : DataMem} {a q : BitVec 64} {n : Nat} (hm : Mapped d a n)
    (hq : InRange a n q) : (d.get? q).isSome := by
  unfold InRange at hq
  have := hm _ hq
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this

/-- A byte in a range is the range's start plus its offset. -/
theorem inRange_elim {a q : BitVec 64} {n : Nat} (hq : InRange a n q) :
    ∃ i < n, q = a + BitVec.ofNat 64 i :=
  ⟨(q - a).toNat, hq, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm,
    BitVec.sub_add_cancel]⟩

/-- Two ranges that share a byte are not apart. -/
theorem not_apart_of_inRange {a b q : BitVec 64} {n n' : Nat} (ha : NoWrap a n) (hb : NoWrap b n')
    (h1 : InRange a n q) (h2 : InRange b n' q) : ¬ Apart a n b n' := by
  unfold NoWrap at ha hb
  rw [inRange_iff ha] at h1
  rw [inRange_iff hb] at h2
  unfold Apart
  omega

/-- A range holds its first byte. -/
theorem inRange_self {a : BitVec 64} {n : Nat} (hn : 0 < n) : InRange a n a := by
  unfold InRange
  simpa using hn

/-- Two blocks of a list pairwise apart, distinct, are apart. -/
theorem apart_of_pairwise {l : List (BitVec 64 × Nat)}
    (hd : l.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) {b b' : BitVec 64 × Nat}
    (hb : b ∈ l) (hb' : b' ∈ l) (hne : b ≠ b') : Apart b.1 b.2 b'.1 b'.2 := by
  induction l with
  | nil => simp at hb
  | cons y t ih =>
    rw [List.pairwise_cons] at hd
    rcases List.mem_cons.1 hb with rfl | hb1
    · rcases List.mem_cons.1 hb' with rfl | hb1'
      · exact absurd rfl hne
      · exact hd.1 _ hb1'
    · rcases List.mem_cons.1 hb' with rfl | hb1'
      · exact Or.symm (hd.1 _ hb1)
      · exact ih hd.2 hb1 hb1'

/-- Two live blocks, distinct, are apart. -/
theorem apart_of_live {σ : RtState} (hd : LiveDisjoint σ) {b b' : BitVec 64 × Nat}
    (hb : b ∈ σ.live) (hb' : b' ∈ σ.live) (hne : b ≠ b') : Apart b.1 b.2 b'.1 b'.2 :=
  apart_of_pairwise hd hb hb' hne

/-- A list pairwise apart holds a nonempty block at most once. -/
theorem not_mem_erase_self {l : List (BitVec 64 × Nat)}
    (hd : l.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) {x : BitVec 64 × Nat} (hx : 0 < x.2) :
    x ∉ l.erase x := by
  induction l with
  | nil => simp
  | cons y t ih =>
    rw [List.pairwise_cons] at hd
    by_cases hy : y = x
    · subst hy
      rw [List.erase_cons_head]
      intro ht
      have := hd.1 _ ht
      unfold Apart at this
      omega
    · rw [List.erase_cons_tail (by simpa using hy)]
      rintro (_ | ⟨_, ht⟩)
      · exact hy rfl
      · exact ih hd.2 ht

/-- The live blocks less a table's block, which is nonempty. -/
theorem mem_foldl_erase {l : List (BitVec 64 × Nat)}
    (hd : l.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) {hv : VecHdr} {b : BitVec 64 × Nat} :
    b ∈ (hv.block 8).foldl List.erase l ↔ b ∈ l ∧ b ∉ hv.block 8 := by
  unfold VecHdr.block
  split
  · simp
  · rename_i hc
    have hpos : 0 < 8 * hv.cap.toNat := by
      have : hv.cap.toNat ≠ 0 := fun h0 ↦ hc (BitVec.eq_of_toNat_eq (by simpa using h0))
      omega
    simp only [List.foldl_cons, List.foldl_nil, List.mem_singleton]
    by_cases hb : b = (hv.ptr, 8 * hv.cap.toNat)
    · subst hb
      exact ⟨fun h ↦ absurd h (not_mem_erase_self hd hpos), fun h ↦ absurd rfl h.2⟩
    · rw [List.mem_erase_of_ne hb]
      exact ⟨fun h ↦ ⟨h, hb⟩, fun h ↦ h.1⟩

/-- A table's block, when it has one: nonempty. -/
theorem block_pos {hv : VecHdr} {b : BitVec 64 × Nat} (hb : b ∈ hv.block 8) : 0 < b.2 := by
  unfold VecHdr.block at hb
  split at hb
  · simp at hb
  · rename_i hc
    rw [List.mem_singleton] at hb
    subst hb
    have : hv.cap.toNat ≠ 0 := fun h0 ↦ hc (BitVec.eq_of_toNat_eq (by simpa using h0))
    show 0 < 8 * hv.cap.toNat
    omega

/-- **A word copied**: the `k` bytes at `o` of a copy of `N ≥ o + k` bytes hold the word they held. -/
theorem wordAt_of_copy {d d' : DataMem} {a a' : BitVec 64} {N o k v : Nat}
    (hc : BytesAt d' a' (bytesOf d a N)) (hw : WordAt d (a + BitVec.ofNat 64 o) k v)
    (hle : o + k ≤ N) : WordAt d' (a' + BitVec.ofNat 64 o) k v := by
  have he : ∀ i < k, d'.get? (a' + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      d.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add,
      hc (o + i) (by simp [NativeRustcX64.bytesOf]; omega)]
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
    have hs := hw.1 i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hs
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs
    rw [hx, Option.getD_some]
  refine ⟨fun i hi ↦ by rw [he i hi]; exact hw.1 i hi, ?_⟩
  rw [← hw.2]
  unfold wordOf
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [he i (List.mem_range.mp hi)]

end

/-! ## Bytes the run gave the runtime -/

public section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {h0 : VecHdr} {len0 : Nat}
  {m0 : MachineData}

omit [Host] in
theorem FreshB.gg {q : BitVec 64} (hq : FreshB σ0 h0 m0 q) : Gg σ0 h0 m0 q := by
  rcases hq with hq | hq | hq
  · exact .inr (.inr (.inl hq))
  · exact .inr (.inr (.inr hq))
  · exact .inr (.inl hq)

/-- No byte of the `Mem` was given to the runtime. -/
theorem GrowPre.mem_not_fresh (h : GrowPre rt S σ0 h0 len0 m0) {q : BitVec 64}
    (hq : InRange (reg m0 .rdi) memBytes q) : ¬ FreshB σ0 h0 m0 q := by
  rintro (hf | hf | ⟨b, hb, hf⟩)
  · exact h.memOwn q ⟨_, List.mem_singleton_self _, hq⟩ hf
  · exact not_isNone_of_isSome (isSome_of_mapped h.mem hq) hf
  · exact not_apart_of_inRange (h.live b hb).2.2 h.memNoWrap hf hq (h.memLive b (h.live b hb).1)

/-- **No block live at the entry but the table's has a byte given to the runtime.** -/
theorem GrowPre.not_old (h : GrowPre rt S σ0 h0 len0 m0) {b : BitVec 64 × Nat} (hb : b ∈ σ0.live)
    (hb0 : b ∉ h0.block 8) (hpos : 0 < b.2) (hf : FreshB σ0 h0 m0 b.1) : False := by
  have hla := h.rt.2.2.1
  rcases hf with hf | hf | ⟨b', hb', hf⟩
  · exact hla.1 b hb 0 hpos (by rwa [BitVec.add_zero])
  · exact not_isNone_of_isSome (by simpa using (hla.2.2 b hb).1 0 hpos) hf
  · have hne : b ≠ b' := fun e ↦ hb0 (e ▸ hb')
    exact not_apart_of_inRange (hla.2.2 b hb).2.1 (h.live b' hb').2.2 (inRange_self hpos) hf
      (apart_of_live hla.2.1 hb (h.live b' hb').1 hne)

/-- The calls' scratch stack, below the frame's base, is in the entry's. -/
theorem GrowPre.scratch_sub (h : GrowPre rt S σ0 h0 len0 m0) {d : MachineData}
    (hr : rspOf d = stackBelow m0 growFrame) {p : BitVec 64} (hp : scratch d S p) :
    scratch m0 (S + growFrame) p := by
  have hT := h.T'
  have hfr := h.frame
  rw [← hr] at hfr
  rw [scratch_iff (by omega)] at hp
  rw [scratch_iff h.T]
  unfold growFrame
  omega

end

/-! ## What the run keeps, at a call -/

public section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {h0 : VecHdr} {len0 : Nat}
  {m0 : MachineData} {n : Nat} {σ : RtState} {hv : VecHdr} {ps : List (BitVec 64)} {d : MachineData}

/-- A byte the runtime owns in the run's state was given to it during the run. -/
theorem Carry.own_fresh (c : Carry rt S σ0 h0 len0 m0 n σ hv ps d) {q : BitVec 64} (ho : σ.own q) :
    FreshB σ0 h0 m0 q := by
  rcases c.fr.2.2.2.2.1 q ho with h' | h' | h' | h' | h' | h'
  · exact .inl h'
  · exact .inr (.inl h')
  · refine absurd ho (c.memOwn q ⟨_, List.mem_singleton_self _, ?_⟩)
    unfold InRange at h' ⊢
    unfold memBytes
    dsimp only
    omega
  · exact .inr (.inr h')
  · exact .inl h'
  · exact .inr (.inl h')

/-- A byte unmapped in the run's state was unmapped at the entry. -/
theorem Carry.none_fresh (c : Carry rt S σ0 h0 len0 m0 n σ hv ps d) {q : BitVec 64}
    (hq : (d.dmem.get? q).isNone) : FreshB σ0 h0 m0 q :=
  .inr (.inl (isNone_of_kept c.fr.1 hq))

/-- No byte of the `Mem` is in the table's block. -/
theorem Carry.mem_not_blk (h : GrowPre rt S σ0 h0 len0 m0) (c : Carry rt S σ0 h0 len0 m0 n σ hv ps d)
    {q : BitVec 64} (hq : InRange (reg m0 .rdi) memBytes q) : ¬ InRegions (hv.block 8) q :=
  fun ⟨b, hb, hq'⟩ ↦ not_apart_of_inRange (c.live b hb).2.2 h.memNoWrap hq' hq
    (c.memLive b (c.live b hb).1)

/-- A byte of the `Mem` the runtime owns in the run's state: none. -/
theorem Carry.mem_not_own (c : Carry rt S σ0 h0 len0 m0 n σ hv ps d) {q : BitVec 64}
    (hq : InRange (reg m0 .rdi) memBytes q) : ¬ σ.own q :=
  c.memOwn q ⟨_, List.mem_singleton_self _, hq⟩

end

end ProverX64V3Clmul.Execute.Grow
