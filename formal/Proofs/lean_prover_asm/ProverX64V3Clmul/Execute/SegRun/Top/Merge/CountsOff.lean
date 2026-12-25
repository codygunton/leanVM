module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadNext
public import ProverX64V3Clmul.Execute.SegRun.Worker.FixupsReads

/-!
# `segments::run`'s merge (x86-64): the counts the fixups change

`countsSpec` proves `CountsSpec` (`Merge.HeadNext`): the counts `finish`'s fixups add to are none of
the bytes the fixups read. An output's blocks split in two (`fixedBlocks`, `chunkBlocks`): each count
lies in a chunk of rows (`CountAt`, the chunk's entry in its table's `Vec`), and the fixups read the
output's slot, the other blocks and the kit's read-only data (`out_split`). The blocks are pairwise
apart, within an output and between two (`outsBlocks`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM.Semantics (KeccakState)
open ProverAsm.Model.Execute (Run)
open ProverAsm.Model.Segments (Segment RawTable Over)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.SegWalk
open ProverX64V3Clmul.Execute.SegWalk.Loop
open ProverX64V3Clmul.Execute.SegWalk.Kit

@[expose] public section

/-- An output's blocks but its chunks of rows. -/
def fixedBlocks (hs hc : VecHdr) (h : SegHdrs) (rs : Nat → RowTable) (lb : List Region) :
    List Region :=
  hs.block 40 ++ hc.block 4 ++ h.blocks ++
    ((List.range 6).flatMap fun t ↦ (rs t).outer.block 24) ++ lb

/-- An output's chunks of rows. -/
def chunkBlocks (rs : Nat → RowTable) : List Region :=
  (List.range 6).flatMap fun t ↦ (rs t).chunks.flatMap fun ch ↦ ch.1.block (rowBytes t)

end

public section

/-- The heap's blocks are the two. -/
theorem heapBlocks_perm (hs hc : VecHdr) (h : SegHdrs) (rs : Nat → RowTable) (lb : List Region) :
    (fixedBlocks hs hc h rs lb ++ chunkBlocks rs).Perm (heapBlocks hs hc h rs lb) := by
  have h1 := List.flatMap_append_perm (List.range 6) (fun t ↦ (rs t).outer.block 24)
    (fun t ↦ (rs t).chunks.flatMap fun ch ↦ ch.1.block (rowBytes t))
  unfold fixedBlocks chunkBlocks heapBlocks rowBlocks RowTable.blocks
  simp only [List.append_assoc]
  refine (List.Perm.refl _).append ((List.Perm.refl _).append ((List.Perm.refl _).append ?_))
  refine ((List.Perm.refl _).append List.perm_append_comm).trans ?_
  rw [← List.append_assoc]
  exact h1.append (List.Perm.refl _)

/-- Two ranges apart, the other way round. -/
theorem apart_comm {a b : BitVec 64} {n m : Nat} (h : Apart a n b m) : Apart b m a n := by
  unfold Apart at h ⊢
  omega

/-- Two words at one address are equal. -/
theorem wordAt_ptr {d : DataMem} {a x y : BitVec 64} (h : WordAt d a 8 x.toNat)
    (h' : WordAt d a 8 y.toNat) : x = y :=
  BitVec.eq_of_toNat_eq (h.2.symm.trans h'.2)

/-- **What an output's fixups read and change**, whatever segment and headers they are stated with
(memory's words fix the headers): its slot, its blocks but the chunks and the read-only data; and
each count lies in a chunk. -/
theorem out_split [Kraken.Labels] {ro : List Region} {d : DataMem} {o : BitVec 64} {r : Run}
    {g : Segment} {ks : Array KeccakState} {bl : List Region}
    (H : HeapAt ro d o (o + 288#64) (o + 560#64) r g ks bl) (hD : Disjoint bl)
    (hlow : ∀ b ∈ bl, b.1.toNat + b.2 < 2 ^ 64) :
    ∃ A C : List Region, (∀ a ∈ A, a ∈ bl) ∧ (∀ b ∈ C, b ∈ bl) ∧
      (∀ a ∈ A, ∀ b ∈ C, Apart a.1 a.2 b.1 b.2) ∧
      ∀ (s : Segment) (fp ctrl : BitVec 64) (t : RawTable Over) (cp : Nat → BitVec 64)
        (nch : Nat → Nat) (addr : Nat → BitVec 64) (l : List (BitVec 64 × Nat)),
        SegFixupsAt d o s fp ctrl t cp nch addr l →
        (∀ q, SegFixupsReads o fp ctrl s.fixups.size t.mask cp nch q →
          InRange o outBytes q ∨ InRegions A q ∨ InRegions ro q) ∧
        ∀ x ∈ l, ∃ b ∈ C, ∃ k, x.1 = b.1 + BitVec.ofNat 64 k ∧ k + 4 ≤ b.2 := by
  obtain ⟨hs, es, hc, pcs, x, h, rs, lb, -, hseg, hP, rfl, hE⟩ := H
  have hx : h.x = x := hP.hx
  have hperm := heapBlocks_perm hs hc h rs lb
  have hsubA : ∀ a ∈ fixedBlocks hs hc h rs lb, a ∈ heapBlocks hs hc h rs lb := fun a ha ↦
    hperm.mem_iff.mp (List.mem_append_left _ ha)
  have hsubC : ∀ b ∈ chunkBlocks rs, b ∈ heapBlocks hs hc h rs lb := fun b hb ↦
    hperm.mem_iff.mp (List.mem_append_right _ hb)
  have hAC := (List.pairwise_append.mp ((hperm.pairwise_iff fun h ↦ apart_comm h).mpr hD.2)).2.2
  refine ⟨_, _, hsubA, hsubC, hAC, fun s fp ctrl t cp nch addr l hF ↦ ?_⟩
  -- memory's words fix the headers
  have hfp : fp = x.fixups.ptr := by
    refine wordAt_ptr hF.vecPtr ?_
    have := hseg.fixups.2.1
    rwa [show o + 288#64 + 24#64 + 8#64 = o + 320#64 by bv_omega] at this
  have hn : s.fixups.size = g.fixups.size := by
    have := hseg.fixups.2.2.1
    rw [show o + 288#64 + 24#64 + 16#64 = o + 328#64 by bv_omega] at this
    exact hF.vecLen.2.symm.trans this.2
  have hov := hseg.overlay
  rw [show o + 288#64 + 120#64 = o + 408#64 by bv_omega] at hov
  obtain ⟨hdr, -, -⟩ := hov
  have hct : ctrl = x.overCtrl := wordAt_ptr hF.table.ptr hdr.ptr
  have hmk : t.mask = x.over.mask := hF.table.mask.2.symm.trans hdr.mask.2
  have hcp : ∀ tb < 6, cp tb = (rs tb).outer.ptr ∧ nch tb = (rs tb).chunks.length := fun tb htb ↦ by
    have hrt := hP.rows tb htb
    have w1 := hrt.outer.2.1
    have w2 := hrt.outer.2.2.1
    rw [show o + BitVec.ofNat 64 (48 + 32 * tb) + 8#64 = o + BitVec.ofNat 64 (56 + 32 * tb) from
      add_ofNat_ofNat o (by omega)] at w1
    rw [show o + BitVec.ofNat 64 (48 + 32 * tb) + 16#64 = o + BitVec.ofNat 64 (64 + 32 * tb) from
      add_ofNat_ofNat o (by omega)] at w2
    exact ⟨wordAt_ptr (hF.chunks tb htb).1 w1, (hF.chunks tb htb).2.2.symm.trans w2.2⟩
  constructor
  · intro q hq
    rw [hfp, hct, hn, hmk] at hq
    -- the overlay's block, when it is allocated
    have hbOver : x.over.mask ≠ 0 → (x.overCtrl - BitVec.ofNat 64 (48 * (x.over.mask + 1)),
        48 * (x.over.mask + 1) + x.over.mask + 1 + 16) ∈ fixedBlocks hs hc h rs lb := fun hm ↦ by
      have hbl := block_of_dvd (size := 48) (ctrl := x.overCtrl) (mask := x.over.mask) (by norm_num) hm
      have hmem : (x.overCtrl - BitVec.ofNat 64 (48 * (x.over.mask + 1)),
          48 * (x.over.mask + 1) + x.over.mask + 1 + 16) ∈
          ProverAsm.Runtime.HashTable.block 48 x.overCtrl x.over.mask := by
        rw [hbl]; exact List.mem_singleton_self _
      simp only [fixedBlocks, SegHdrs.blocks, hx, List.mem_append]
      tauto
    have hLo : x.over.mask ≠ 0 → 48 * (x.over.mask + 1) + x.over.mask + 1 + 16 < 2 ^ 64 := fun hm ↦ by
      have h' : (x.overCtrl - BitVec.ofNat 64 (48 * (x.over.mask + 1))).toNat +
        (48 * (x.over.mask + 1) + x.over.mask + 1 + 16) < 2 ^ 64 := hlow _ (hsubA _ (hbOver hm))
      omega
    have hslot : ∀ {k n : Nat}, InRange (o + BitVec.ofNat 64 k) n q → k + n ≤ 584 →
        InRange o outBytes q ∨ InRegions (fixedBlocks hs hc h rs lb) q ∨ InRegions ro q :=
      fun hh hk ↦ .inl (inRange_of_add (m := outBytes) hh hk (show 584 < 2 ^ 64 by norm_num))
    rcases hq with h1 | h2 | ⟨tb, htb, h3⟩ | ⟨i, hi, h4⟩ | ⟨j, hj, h5⟩ | ⟨hm, i, hi, h6⟩ |
        ⟨tb, htb, e, hc', h7⟩
    · exact hslot (k := 320) h1 (by omega)
    · exact hslot (k := 408) h2 (by omega)
    · exact hslot (k := 56 + 32 * tb) h3 (by omega)
    · -- a fixup's bytes: in the fixups' buffer
      right; left
      have hle := hseg.fixups.2.2.2
      have hcap : x.fixups.cap ≠ 0 := by
        intro h0
        have : x.fixups.cap.toNat = 0 := by rw [h0]; rfl
        omega
      have hmem : (x.fixups.ptr, 12 * x.fixups.cap.toNat) ∈ fixedBlocks hs hc h rs lb := by
        have hb : (x.fixups.ptr, 12 * x.fixups.cap.toNat) ∈ x.fixups.block 12 := by
          rw [VecHdr.block, ite_eq_right hcap]
          exact List.mem_singleton_self _
        unfold fixedBlocks SegHdrs.blocks
        rw [hx]
        simp only [List.mem_append, hb, true_or, or_true]
      have hL : 12 * x.fixups.cap.toNat < 2 ^ 64 := by
        have h' : x.fixups.ptr.toNat + 12 * x.fixups.cap.toNat < 2 ^ 64 := hlow _ (hsubA _ hmem)
        omega
      exact ⟨_, hmem, inRange_of_add h4 (by omega) hL⟩
    · -- the overlay's control bytes
      by_cases hm : x.over.mask = 0
      · right; right
        apply hE x.overCtrl (by simp [emptyCtrls, hx, hm]) q
        rw [h5]
        unfold InRange
        have : j < 16 := by omega
        bv_omega
      · right; left
        have hL := hLo hm
        refine ⟨_, hbOver hm, ?_⟩
        rw [h5]
        unfold InRange
        bv_omega
    · -- a bucket's key or delta
      right; left
      have hm' : x.over.mask ≠ 0 := by omega
      have hL := hLo hm'
      refine ⟨_, hbOver hm', ?_⟩
      rcases h6 with h6 | h6
      · unfold bucketAt at h6
        exact inRange_below h6 (by omega) (by omega) hL (by omega)
      · unfold bucketAt at h6
        have e : x.overCtrl - BitVec.ofNat 64 (48 * (i + 1)) + 44#64 =
            x.overCtrl - BitVec.ofNat 64 (48 * (i + 1) - 44) := by bv_omega
        rw [e] at h6
        exact inRange_below h6 (by omega) (by omega) hL (by omega)
    · -- a chunk's entry in the rows' chunk `Vec`
      right; left
      rw [(hcp tb htb).1] at h7
      rw [(hcp tb htb).2] at hc'
      have hlen := (hP.rows tb htb).outer.2.2.2
      have hcap : (rs tb).outer.cap ≠ 0 := by
        intro h0
        have : (rs tb).outer.cap.toNat = 0 := by rw [h0]; rfl
        omega
      have hb : ((rs tb).outer.ptr, 24 * (rs tb).outer.cap.toNat) ∈ (rs tb).outer.block 24 := by
        rw [VecHdr.block, ite_eq_right hcap]
        exact List.mem_singleton_self _
      have hmem : ((rs tb).outer.ptr, 24 * (rs tb).outer.cap.toNat) ∈ fixedBlocks hs hc h rs lb :=
        List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨tb, List.mem_range.mpr htb, hb⟩))
      have hL : 24 * (rs tb).outer.cap.toNat < 2 ^ 64 := by
        have h' : (rs tb).outer.ptr.toNat + 24 * (rs tb).outer.cap.toNat < 2 ^ 64 :=
          hlow _ (hsubA _ hmem)
        omega
      exact ⟨_, hmem, inRange_of_add h7 (by omega) hL⟩
  · -- a count: in its row's chunk
    intro y hy
    rw [hF.list] at hy
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
    have htb := (hF.fixup i i.isLt).tableLt
    obtain ⟨hj, hfield, dp, len, w8, w16, hlt, hadr⟩ := hF.count i i.isLt
    dsimp only
    rw [hadr]
    generalize s.fixups[i.1] = f at *
    obtain ⟨tb, row, field, cell⟩ := f
    dsimp only at *
    obtain ⟨hcp1, hcp2⟩ := hcp tb htb
    rw [hcp1] at w8 w16
    rw [hcp2] at hj
    have hrt := hP.rows tb htb
    have hch := hrt.chunks (row / 2 ^ 14) hj
    have c8 := hch.2.1
    have c16 := hch.2.2.1
    rw [show (rs tb).outer.ptr + BitVec.ofNat 64 (24 * (row / 2 ^ 14)) + 8#64 =
      (rs tb).outer.ptr + BitVec.ofNat 64 (24 * (row / 2 ^ 14) + 8) from
        add_ofNat_ofNat _ rfl] at c8
    rw [show (rs tb).outer.ptr + BitVec.ofNat 64 (24 * (row / 2 ^ 14)) + 16#64 =
      (rs tb).outer.ptr + BitVec.ofNat 64 (24 * (row / 2 ^ 14) + 16) from
        add_ofNat_ofNat _ rfl] at c16
    obtain rfl : dp = _ := w8.2.symm.trans c8.2
    obtain rfl : len = _ := w16.2.symm.trans c16.2
    have hcapLe := hch.2.2.2
    have hmem := List.getElem_mem hj
    generalize (rs tb).chunks[row / 2 ^ 14] = ch at *
    have hcap : ch.1.cap ≠ 0 := by
      intro h0
      have : ch.1.cap.toNat = 0 := by rw [h0]; rfl
      omega
    have hsz : rowSize tb = rowBytes tb := by
      have : tb = 0 ∨ tb = 1 ∨ tb = 2 ∨ tb = 3 ∨ tb = 4 ∨ tb = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have h4 := countOff_add_four hfield
    refine ⟨(ch.1.ptr, rowBytes tb * ch.1.cap.toNat), ?_, rowSize tb * (row % 2 ^ 14) + countOff tb field,
      ?_, ?_⟩
    · refine List.mem_flatMap.mpr ⟨tb, List.mem_range.mpr htb, List.mem_flatMap.mpr ⟨ch, hmem, ?_⟩⟩
      rw [VecHdr.block, ite_eq_right hcap]
      exact List.mem_singleton_self _
    · show BitVec.ofNat 64 (ch.1.ptr.toNat + rowSize tb * (row % 2 ^ 14) + countOff tb field) =
        ch.1.ptr + BitVec.ofNat 64 (rowSize tb * (row % 2 ^ 14) + countOff tb field)
      rw [Nat.add_assoc, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · show rowSize tb * (row % 2 ^ 14) + countOff tb field + 4 ≤ rowBytes tb * ch.1.cap.toNat
      rw [← hsz]
      have h1 : rowSize tb * (row % 2 ^ 14 + 1) ≤ rowSize tb * ch.1.cap.toNat :=
        Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_add, Nat.mul_one] at h1
      omega

/-- **The counts are off the bytes the fixups read**: `CountsSpec`. -/
theorem countsSpec [Host] (c : Ctx) : CountsSpec c := by
  intro d ob L obl fx hfx hD hbl hlow
  obtain ⟨hDn, hDp⟩ := List.pairwise_flatMap.mp hD.2
  have hin : ∀ k < L, ∀ b ∈ obl k, b ∈ outsBlocks obl L := fun k hk b hb ↦
    List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, hb⟩
  have hDk : ∀ k < L, Disjoint (obl k) := fun k hk ↦
    ⟨fun b hb ↦ hD.1 b (hin k hk b hb), hDn k (List.mem_range.mpr hk)⟩
  -- two outputs' blocks are apart
  have hne : ∀ k < L, ∀ k' < L, k ≠ k' → ∀ a ∈ obl k, ∀ b ∈ obl k', Apart a.1 a.2 b.1 b.2 := by
    have hlt : ∀ k k', k < k' → k' < L → ∀ a ∈ obl k, ∀ b ∈ obl k', Apart a.1 a.2 b.1 b.2 := by
      intro k k' h1 h2
      have := List.pairwise_iff_getElem.mp hDp k k' (by simp; omega) (by simp; omega) h1
      simpa only [List.getElem_range] using this
    intro k hk k' hk' h a ha b hb
    rcases Nat.lt_or_gt_of_ne h with h | h
    · exact hlt k k' h hk' a ha b hb
    · exact apart_comm (hlt k' k h hk b hb a ha)
  have hsplit : ∀ k < L, (∃ A C : List Region, (∀ a ∈ A, a ∈ obl k) ∧ (∀ b ∈ C, b ∈ obl k) ∧
      (∀ a ∈ A, ∀ b ∈ C, Apart a.1 a.2 b.1 b.2) ∧
      ∀ (s : Segment) (fp ctrl : BitVec 64) (t : RawTable Over) (cp : Nat → BitVec 64)
        (nch : Nat → Nat) (addr : Nat → BitVec 64) (l : List (BitVec 64 × Nat)),
        SegFixupsAt d (slot ob k) s fp ctrl t cp nch addr l →
        (∀ q, SegFixupsReads (slot ob k) fp ctrl s.fixups.size t.mask cp nch q →
          InRange (slot ob k) outBytes q ∨ InRegions A q ∨ InRegions walkConsts q) ∧
        ∀ x ∈ l, ∃ b ∈ C, ∃ e, x.1 = b.1 + BitVec.ofNat 64 e ∧ e + 4 ≤ b.2) ∧
      ∃ s fp ctrl t cp nch addr, FixAt c d ob obl fx k s fp ctrl t cp nch addr := fun k hk ↦ by
    obtain ⟨g, fp, ctrl, t, cp, nch, addr, hH, hF⟩ := hfx k hk
    exact ⟨out_split hH (hDk k hk) fun b hb ↦ (hbl k hk b hb).2.2.1,
      g.2.1, fp, ctrl, t, cp, nch, addr, hF⟩
  -- a count lies in a block of its output
  have hcnt : ∀ k < L, ∀ x ∈ fx k, ∃ b ∈ obl k, ∃ e, x.1 = b.1 + BitVec.ofNat 64 e ∧ e + 4 ≤ b.2 := by
    intro k hk x hx
    obtain ⟨⟨A, C, -, hC, -, hS⟩, s, fp, ctrl, t, cp, nch, addr, hF⟩ := hsplit k hk
    obtain ⟨b, hb, e, he⟩ := (hS _ _ _ _ _ _ _ _ hF.1).2 x hx
    exact ⟨b, hC b hb, e, he⟩
  have hreg : ∀ {b : Region} {e : Nat} {y q : BitVec 64}, y = b.1 + BitVec.ofNat 64 e → e + 4 ≤ b.2 →
      b.1.toNat + b.2 < 2 ^ 64 → InRange y 4 q → InRange b.1 b.2 q := by
    intro b e y q hy he hb hq
    subst hy
    exact inRange_of_add hq he (by omega)
  refine ⟨fun k hk x hx i hi ↦ ?_, fun q hq k hk ↦ ?_, fun q ⟨k, hk, x, hx, hq⟩ ↦ ?_⟩
  · obtain ⟨b, hb, e, he, hle⟩ := hcnt k hk x hx
    rw [he, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (hbl k hk b hb).2.1 _ (by omega)
  · rintro ⟨x, hx, hqx⟩
    obtain ⟨⟨A, C, hA, hC, hAC, hS⟩, s, fp, ctrl, t, cp, nch, addr, hF⟩ := hsplit k hk
    obtain ⟨b, hb, e, he, hle⟩ := (hS _ _ _ _ _ _ _ _ hF.1).2 x hx
    have hbk := hbl k hk b (hC b hb)
    have hqb : InRange b.1 b.2 q := hreg he hle hbk.2.2.1 hqx
    have hnb : NoWrap b.1 b.2 := by have := hbk.2.2.1; unfold NoWrap; omega
    have hoff : ¬ InRange ob (outBytes * L) q := fun h ↦
      not_inRange_both hbk.1 hnb (by unfold NoWrap; omega) hqb h
    rcases hq with ⟨k', hk', s', fp', ctrl', t', cp', nch', addr', hF', hq⟩ | hq
    swap
    · exact hoff hq
    by_cases hkk : k' = k
    · subst hkk
      rcases (hS _ _ _ _ _ _ _ _ hF'.1).1 q hq with h | ⟨a, ha, h⟩ | h
      · exact hoff (slot_sub hk h)
      · have hak := (hbl k' hk a (hA a ha)).2.2.1
        exact not_inRange_both (hAC a ha b hb) (by unfold NoWrap; omega) hnb h hqb
      · exact hbk.2.2.2 q hqb h
    · rcases hF'.2 q hq with h | ⟨a, ha, h⟩ | h
      · exact hoff (slot_sub hk' h)
      · have hak := (hbl k' hk' a ha).2.2.1
        exact not_inRange_both (hne k' hk' k hk hkk a ha b (hC b hb)) (by unfold NoWrap; omega) hnb h hqb
      · exact hbk.2.2.2 q hqb h
  · obtain ⟨b, hb, e, he, hle⟩ := hcnt k hk x hx
    have hbk := (hbl k hk b hb).2.2.1
    have h1 := hreg he hle hbk hq
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by unfold NoWrap; omega)] at h1
    omega

end

#guard_axioms countsSpec

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
