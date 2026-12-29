module

public import ProverAsm.Runtime.HashTable
public import ProverAsm.Runtime.X64.AllocLoneDef
public import ProverAsm.Runtime.HashTableRel

/-!
# `reserve_rehash` outside a dispatch (x86-64)

What every copy of `RawTable<T>::reserve_rehash` shares when its walk in a claim is run alone (`AllocGo.lone`): the function writes the 32 bytes
of the header, and it holds the table's block.

- `TablePre.lone`: the caller's facts (`LonePre`), from the copy's precondition.
- `TablePre.post`: the postcondition `TablePostRel`, from the return's state and the new table.
-/

namespace ProverAsm.Runtime.HashTable

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Topo ProverAsm.Runtime.Hrk ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.KeccakGkr (not_isNone_of_isSome)

public section

variable [Kraken.Labels] {K V : Type} {size add S : Nat} {E : DataMem → BitVec 64 → K → V → Prop} {hash : K → Nat}
  {ps : List (Label × List UInt8)} {extra : MachineData → Prop} {rt : Runtime} {σ σ' : RtState} {ctrl ctrl' : BitVec 64} {t t' : RawTable K V}
  {mp : K → Option V} {R : BitVec 64 → Prop} {m m' : MachineData}

omit [Kraken.Labels] in
/-- The header's bytes are data memory. -/
theorem RawTableAtBy.hdr_mapped {d : DataMem} {a p : BitVec 64} (h : RawTableAtBy size E d a ctrl t) (hp : InRange a 32 p) :
    (d.get? p).isSome := by
  obtain ⟨i, hi, rfl⟩ := inRange_off hp
  have hs : ∀ {o v : Nat}, WordAt d (a + BitVec.ofNat 64 o) 8 v → o ≤ i → i < o + 8 → (d.get? (a + BitVec.ofNat 64 i)).isSome :=
    fun {o v} hw h1 h2 ↦ by
      have := hw.1 (i - o) (by omega)
      rwa [Sym.addr_add, show o + (i - o) = i by omega] at this
  rcases Nat.lt_or_ge i 8 with h' | h1
  · exact h.ptr.1 i h'
  rcases Nat.lt_or_ge i 16 with h' | h2
  · exact hs (o := 8) h.mask h1 h'
  rcases Nat.lt_or_ge i 24 with h' | h3
  · exact hs (o := 16) h.growth h2 h'
  · exact hs (o := 24) h.items h3 (by omega)

omit [Kraken.Labels] in
theorem block_regions {b : Region} (hb : b ∈ block size ctrl t.mask) : b ∈ regions size ctrl t.mask := by
  unfold regions
  split
  · next h0 => rw [block, ite_eq_left h0] at hb; cases hb
  · exact hb

/-- **The caller's facts**: `R` are bytes that the copy reads. -/
theorem TablePre.lone (h : TablePre size E hash ps extra rt S σ ctrl t mp m)
    (hh : HoleUnmapped m.dmem) (hR : ∀ p, R p → (m.dmem.get? p).isSome ∧ ¬ σ.own p ∧ ¬ InRegions (block size ctrl t.mask) p) :
    LonePre rt S σ R (InRange (reg m .rdi) 32) (block size ctrl t.mask) ((block size ctrl t.mask).foldl List.erase σ.live) m := by
  obtain ⟨-, h1, h2, -, h3, -, h4, h5, h6, -⟩ := h
  have hd := List.pairwise_cons.mp h4.2
  have hmem : ∀ b ∈ block size ctrl t.mask, b ∈ stackRegion m S :: regions size ctrl t.mask ++ poolRegions ps := fun b hb ↦
    List.mem_append_left _ (List.mem_cons_of_mem _ (block_regions hb))
  have hs0 : stackRegion m S ∈ stackRegion m S :: regions size ctrl t.mask ++ poolRegions ps := List.mem_append_left _ List.mem_cons_self
  refine ⟨h1, ?_, fun p ⟨b, hb, hp⟩ hs ↦ ?_, fun p hp ↦ ?_, h6, hh⟩
  · unfold block at h3 ⊢
    split
    · exact .refl _
    · next h0 =>
      rw [ite_eq_right h0] at h3
      exact List.perm_cons_erase (h3 _ (List.mem_singleton_self _)).1
  · exact not_inRange_of_apart (h4.1 _ (List.mem_cons_of_mem _ hs0)) (h4.1 b (List.mem_cons_of_mem _ (hmem b hb)))
      ((List.pairwise_cons.mp hd.2).1 b (List.mem_append_left _ (block_regions hb))) hs hp
  · rcases hp with hp | hp
    · obtain ⟨a1, a2, a3⟩ := hR p hp
      exact ⟨a1, fun hz ↦ hz.elim a2 fun hz ↦ hz.elim (not_isNone_of_isSome a1) a3⟩
    · have hm := h2.hdr_mapped hp
      refine ⟨hm, fun hz ↦ ?_⟩
      rcases hz with hz | hz | ⟨b, hb, hz⟩
      · exact h5 p ⟨_, List.mem_cons_self, hp⟩ hz
      · exact not_isNone_of_isSome hm hz
      · exact not_inRange_of_apart (h4.1 _ List.mem_cons_self) (h4.1 b (List.mem_cons_of_mem _ (hmem b hb))) (hd.1 b (hmem b hb)) hp hz

/-- The header is off the function's stack. -/
theorem TablePre.hdr_off (h : TablePre size E hash ps extra rt S σ ctrl t mp m) {p : BitVec 64} (hp : InRange (reg m .rdi) 32 p) :
    ¬ scratchRet m S p := fun hs ↦ by
  have h4 := h.2.2.2.2.2.2.1
  have hs0 : stackRegion m S ∈ stackRegion m S :: regions size ctrl t.mask ++ poolRegions ps := List.mem_append_left _ List.mem_cons_self
  exact not_inRange_of_apart (h4.1 _ List.mem_cons_self) (h4.1 _ (List.mem_cons_of_mem _ hs0)) ((List.pairwise_cons.mp h4.2).1 _ hs0) hp hs

/-- **The postcondition**, from the return's state, where the function holds the new table's block. -/
theorem TablePre.post (h : TablePre size E hash ps extra rt S σ ctrl t mp m)
    (h0 : LonePre rt S σ R (InRange (reg m .rdi) 32) (block size ctrl t.mask) ((block size ctrl t.mask).foldl List.erase σ.live) m)
    (hl : LoneAt rt S σ (InRange (reg m .rdi) 32) (block size ctrl t.mask) ((block size ctrl t.mask).foldl List.erase σ.live) m σ'
      (block size ctrl' t'.mask) m')
    (hret : ∀ i < 8, m'.dmem.get? (rspOf m + BitVec.ofNat 64 i) = m.dmem.get? (rspOf m + BitVec.ofNat 64 i))
    (hr : ∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r) (hdf : m'.df = false) (hne : t'.mask ≠ 0)
    (ht : RawTableAtBy size E m'.dmem (reg m .rdi) ctrl' t') (hrep : t'.Rep hash mp) (hadd : add ≤ t'.growth) :
    TablePostRel size E hash add rt S σ ctrl t mp m m' := by
  have h4 := h.2.2.2.2.2.2.1
  have hd := List.pairwise_cons.mp h4.2
  have hs0 : stackRegion m S ∈ stackRegion m S :: regions size ctrl t.mask ++ poolRegions ps := List.mem_append_left _ List.mem_cons_self
  have hbl : ∀ b ∈ block size ctrl' t'.mask, b ∈ σ'.live ∧ Mapped m'.dmem b.1 b.2 ∧ NoWrap b.1 b.2 ∧ 0 < b.2 := fun b hb ↦
    have h2 := hl.body.at_.2.1.2.2 b (hl.body.mem_live hb)
    ⟨hl.body.mem_live hb, h2.1, h2.2.1, h2.2.2.2.2.1⟩
  have hz : ∀ b ∈ block size ctrl' t'.mask, ∀ q, InRange b.1 b.2 q → Zone σ (block size ctrl t.mask) m q := fun b hb q hq ↦
    hl.body.zone q ⟨b, hb, hq⟩
  have hreg : regions size ctrl' t'.mask = block size ctrl' t'.mask := by unfold regions; rw [ite_eq_right hne]
  refine ⟨hdf, σ', ctrl', t', hl.post h0 hret hr, hl.body.own, ht, hrep, hadd, fun b hb ↦ ⟨(hbl b hb).1, (hbl b hb).2.1, (hbl b hb).2.2.1⟩, hl.live,
    .inr fun b hb ↦ hl.handed h0 hb, ?_, ?_, ?_⟩
  · rintro p ⟨r, hr, hp⟩ ho
    obtain rfl := List.mem_singleton.1 hr
    exact (h0.use p (.inr hp)).2 (hl.body.own p ho)
  · intro r hr
    rw [hreg] at hr
    rcases List.mem_cons.1 hr with rfl | hr
    · exact h4.1 _ List.mem_cons_self
    rcases List.mem_cons.1 hr with rfl | hr
    · exact h4.1 _ (List.mem_cons_of_mem _ hs0)
    · exact (hbl r hr).2.2.1
  · rw [hreg]
    have hone : (block size ctrl' t'.mask).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 := by
      unfold block
      rw [ite_eq_right hne]
      exact List.pairwise_singleton _ _
    refine List.pairwise_cons.2 ⟨fun r hr ↦ ?_, List.pairwise_cons.2 ⟨fun r hr ↦ ?_, hone⟩⟩
    · rcases List.mem_cons.1 hr with rfl | hr
      · exact hd.1 _ hs0
      · refine apart_of_off (Nat.succ_pos 31) (hbl r hr).2.2.2 (h4.1 _ List.mem_cons_self) (hbl r hr).2.2.1 fun i hi hq ↦ ?_
        exact (h0.use _ (.inr (inRange_at (h4.1 _ List.mem_cons_self) hi))).2 (hz r hr _ hq)
    · have hw := h4.1 _ (List.mem_cons_of_mem _ hs0)
      refine apart_of_off (Nat.succ_pos _) (hbl r hr).2.2.2 hw (hbl r hr).2.2.1 fun i hi hq ↦ ?_
      exact zone_off_stack h0.rt h0.off (inRange_at hw hi) (hz r hr _ hq)

end

end ProverAsm.Runtime.HashTable
