module

public import ProverAsm.Model.OrchA.Open
public import ProverAsm.Model.Witness.Columns.Stacked
import Common.Log2Ceil

/-!
# The stack's blocks are aligned

`stackOffsets_aligned`: `stackOffsets` lays the blocks out largest first (its `mergeSort`), so each
block's offset is a sum of blocks at least as large, a multiple of its own size, and the block
ends within `2^log2Ceil` of the total. A column on a slot of `q_keccak` sits in `q_keccak`'s block
of `64` slots. So every placement of `placementsOf` is an aligned block inside the stack
(`placementsOf_aligned`), and a witness's layout is aligned (`layoutAligned_of_witness`).
-/

namespace ProverAsm.Model.OrchA

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol.Verifier

@[expose] public section

/-- Block `i` of size `2^f i`, placed in `acc`, starts at a multiple of its size and ends before
`acc.2`. -/
def Placed (f : Nat → Nat) (acc : List Nat × Nat) (i : Nat) : Prop :=
  2 ^ f i ∣ acc.1.getD i 0 ∧ acc.1.getD i 0 + 2 ^ f i ≤ acc.2

/-- **Placing blocks largest first keeps each placed.** -/
theorem foldl_placed (f : Nat → Nat) : ∀ (l : List Nat) (acc : List Nat × Nat),
    l.Pairwise (fun i j ↦ f j ≤ f i) → (∀ j ∈ l, 2 ^ f j ∣ acc.2) →
    (∀ j ∈ l, j < acc.1.length) → ∀ i, (i ∈ l ∨ Placed f acc i) →
      Placed f (l.foldl (fun (acc : List Nat × Nat) i ↦ (acc.1.set i acc.2, acc.2 + 2 ^ f i)) acc) i
  | [], _, _, _, _, i, h => by simpa using h
  | j :: l, acc, hp, hd, hl, i, h => by
    rw [List.foldl_cons]
    have hpj := List.pairwise_cons.1 hp
    refine foldl_placed f l _ hpj.2 (fun j' hj' ↦ ?_) (fun j' hj' ↦ ?_) i ?_
    · have h1 : 2 ^ f j' ∣ 2 ^ f j := Nat.pow_dvd_pow 2 (hpj.1 j' hj')
      exact Nat.dvd_add (hd j' (.tail _ hj')) h1
    · simpa using hl j' (.tail _ hj')
    · by_cases hi : i ∈ l
      · exact .inl hi
      · right
        have hjlt := hl j (.head _)
        by_cases hij : i = j
        · subst hij
          refine ⟨?_, ?_⟩ <;>
            simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self hjlt, Option.getD_some]
          · exact hd i (.head _)
          · exact le_rfl
        · have hP : Placed f acc i := by
            rcases h with h | h
            · rcases List.mem_cons.1 h with rfl | h
              · exact absurd rfl hij
              · exact absurd h hi
            · exact h
          obtain ⟨h1, h2⟩ := hP
          refine ⟨?_, ?_⟩ <;>
            simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hij)] at h1 h2 ⊢
          · exact h1
          · exact le_trans h2 (Nat.le_add_right _ _)

/-- `stackOffsets`' log-size is that of the blocks' words. -/
theorem stackOffsets_snd (sizes : List Nat) :
    (stackOffsets sizes).2 = log2Ceil (sizes.map (2 ^ ·)).sum := by
  unfold stackOffsets
  dsimp only
  generalize hord : List.mergeSort (List.range sizes.length) _ = order
  have hperm : order.Perm (List.range sizes.length) := by rw [← hord]; exact List.mergeSort_perm _ _
  have hfold : ∀ (l : List Nat) (acc : List Nat × Nat),
      (l.foldl (fun (acc : List Nat × Nat) i ↦
        (acc.1.set i acc.2, acc.2 + 2 ^ sizes.getD i 0)) acc).2 =
        acc.2 + (l.map fun i ↦ 2 ^ sizes.getD i 0).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons i l ih =>
      intro acc
      rw [List.foldl_cons, ih]
      simp only [List.map_cons, List.sum_cons]
      omega
  rw [hfold, Nat.zero_add, (hperm.map _).sum_eq]
  congr 2
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simpa using h1 : i < sizes.length), Option.getD_some]

/-- `log2Ceil` is at most `k` on at most `2^k`. -/
theorem log2Ceil_le {n k : Nat} (h : n ≤ 2 ^ k) : log2Ceil n ≤ k := by
  rw [log2Ceil_eq_clog]
  exact (Nat.clog_le_iff_le_pow (by decide)).2 h

/-- **`stackOffsets` aligns its blocks**: block `i`'s offset is a multiple of `2^size`, and the
block ends within `2^` the log-size. -/
theorem stackOffsets_aligned (sizes : List Nat) {i : Nat} (hi : i < sizes.length) :
    2 ^ sizes.getD i 0 ∣ (stackOffsets sizes).1.getD i 0 ∧
      (stackOffsets sizes).1.getD i 0 + 2 ^ sizes.getD i 0 ≤ 2 ^ (stackOffsets sizes).2 := by
  unfold stackOffsets
  dsimp only
  generalize hord : List.mergeSort (List.range sizes.length) _ = order
  have hperm : order.Perm (List.range sizes.length) := by
    rw [← hord]; exact List.mergeSort_perm _ _
  have hsorted : order.Pairwise fun i j ↦ sizes.getD j 0 ≤ sizes.getD i 0 := by
    rw [← hord]
    refine (List.pairwise_mergeSort (fun a b c ↦ ?_) (fun a b ↦ ?_) _).imp fun {a b} h ↦ ?_
    · simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true]; omega
    · simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true]; omega
    · simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h; omega
  have hP := foldl_placed (fun i ↦ sizes.getD i 0) order (List.replicate sizes.length 0, 0) hsorted
    (fun _ _ ↦ Nat.dvd_zero _)
    (fun j hj ↦ by simpa using List.mem_range.1 (hperm.mem_iff.1 hj)) i
    (.inl (hperm.mem_iff.2 (List.mem_range.2 hi)))
  refine ⟨hP.1, le_trans hP.2 ?_⟩
  rw [log2Ceil_eq_clog]
  exact Nat.le_pow_clog (by decide) _

open Witness.Columns in
/-- **A block column's block is aligned**: it starts at a multiple of its `2^κ` words and ends
within `placementsOf`'s stack. -/
theorem offOf_aligned (ks : List Nat) {c : Nat} (hc : c ∈ blockColsOf ks) :
    2 ^ ks.getD c 0 ∣ offOf ks c ∧ offOf ks c + 2 ^ ks.getD c 0 ≤ 2 ^ (placementsOf ks).2.1 := by
  set sizes := (blockColsOf ks).map (ks.getD · 0) with hsizes
  have hi : (blockColsOf ks).idxOf c < sizes.length := by
    rw [hsizes, List.length_map]; exact List.idxOf_lt_length_of_mem hc
  have hsz : sizes.getD ((blockColsOf ks).idxOf c) 0 = ks.getD c 0 := by
    rw [hsizes, List.length_map] at *
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
      List.getElem_idxOf, Option.map_some, Option.getD_some]
  have hlog : (stackOffsets sizes).2 ≤ (placementsOf ks).2.1 := by
    unfold placementsOf
    exact le_max_right _ _
  obtain ⟨h1, h2⟩ := stackOffsets_aligned sizes hi
  rw [hsz] at h1 h2
  exact ⟨h1, h2.trans (Nat.pow_le_pow_right (by decide) hlog)⟩

/-- A placement's block of `2^v` words starts at a multiple of `2^v` and ends within `2^μ`. -/
def AlignedIn (p : Placement) (μ : Nat) : Prop :=
  2 ^ p.variableCount ∣ p.index ∧ p.index + 2 ^ p.variableCount ≤ 2 ^ μ

open Witness.Columns in
/-- **`placementsOf` aligns every column's block**: a block column by `stackOffsets`
(`offOf_aligned`), a column on a slot of `q_keccak` inside `q_keccak`'s block of `64` slots, and a
column placed nowhere at the default `⟨0, 0⟩`. -/
theorem placementsOf_aligned (m lb : Nat) (hs : List Nat) (c : Nat) :
    AlignedIn (((placementsOf (columnKappas m lb hs)).1.getD c none).getD default)
      (placementsOf (columnKappas m lb hs)).2.1 := by
  set ks := columnKappas m lb hs with hks
  have hlen : ks.length = 210 := columnKappas_length m lb hs
  -- a column placed nowhere
  have hnone : AlignedIn default (placementsOf ks).2.1 :=
    ⟨Nat.dvd_zero _, show 0 + 2 ^ 0 ≤ _ by simpa using Nat.one_le_two_pow⟩
  rw [Witness.Columns.placementsOf_getD]
  split_ifs with hc
  swap
  · exact hnone
  rw [hlen] at hc
  unfold placementOf
  split
  · -- a column on slot `s` of `q_keccak`, whose block is `64` slots of `2^h` words
    next s hs' =>
    have hk : 73 ≤ c ∧ s < 64 := by
      rw [keccakSlot_eq] at hs'
      split_ifs at hs' <;> cases hs' <;> omega
    have hkc : ks.getD c 0 = hs.getD 5 0 := by
      rw [hks, columnKappas_getD _ _ _ _ hc, kappaAt_keccak hs hk.1 hc]
    have hkq : ks.getD qkeccak 0 = hs.getD 5 0 + 6 := by
      rw [hks, columnKappas_getD _ _ _ _ (by decide)]; rfl
    obtain ⟨hq1, hq2⟩ := offOf_aligned ks (qkeccak_mem_blockColsOf m lb hs)
    have h64 : 2 ^ ks.getD qkeccak 0 = 2 ^ hs.getD 5 0 * 64 := by rw [hkq, Nat.pow_add]
    rw [h64] at hq1 hq2
    simp only [AlignedIn, Option.getD_some]
    rw [hkc]
    refine ⟨Nat.dvd_add (Nat.dvd_trans (Nat.dvd_mul_right _ _) hq1) (Nat.dvd_mul_left _ _), ?_⟩
    have : s * 2 ^ hs.getD 5 0 + 2 ^ hs.getD 5 0 ≤ 2 ^ hs.getD 5 0 * 64 := by
      rw [← Nat.succ_mul, Nat.mul_comm]; exact Nat.mul_le_mul_left _ hk.2
    omega
  · split
    · exact hnone
    · -- a column with a block of its own
      next hs' hv =>
      exact offOf_aligned ks ((mem_blockColsOf ks).2 ⟨by omega, hs', hv⟩)

/-- **A witness's layout is aligned** (`LayoutAligned`): its placements are `placementsOf`'s. -/
theorem layoutAligned_of_witness {prog : LeanIsaProgram} {input : PublicInput}
    {t : LeanVM.Semantics.Execution prog} {W : LeanVM.Prover.Witness}
    (hW : witness? prog input t = some W) : LayoutAligned W.layout := by
  obtain ⟨-, -, -, -, hpl, hlog, -⟩ := Witness.Columns.buildLayout_some (buildLayout_of_witness hW)
  intro c
  unfold Layout.placement
  rw [hpl, hlog]
  exact placementsOf_aligned _ _ _ c

end

end ProverAsm.Model.OrchA
