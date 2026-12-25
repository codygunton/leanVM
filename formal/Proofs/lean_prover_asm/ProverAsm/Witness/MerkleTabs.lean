module

public import ProverAsm.Witness.CommitMerkle
public import ProverAsm.Commit.X64.Keep.Layout

/-!
# The Merkle sink's invariant with tables that share bytes

`CommitMerkle.lean`'s invariant `invM` has no table, so it does not exercise `MerkleInv`'s tables, which may
share bytes (`Runtime/MerkleSite.lean`: the builder's regions pairwise apart and apart from each table, the
tables not apart from each other). Here, in `Witness/Commit.lean`'s memory `dm`:

- `invM_tabs`: the invariant holds with five tables that overlap and agree on their bytes (`tabsP`): two slices of
  `.LCPI615_0`'s words `1, 2, 4, 8` that overlap in part, its word `4` inside both, and `run_layers`' shuffle table
  twice at one address; each table holds its bytes (`BytesAt`);
- `old_merkleInv_fails`: the clause the invariant had before (the builder's regions and the tables pairwise
  apart) fails on them;
- `merkleInv_hdr_table`: a table on the builder's header fails the invariant, in any memory.
-/

@[expose] public section

namespace ProverAsm.Witness.MerkleTabs

open NativeRustcX64 XmssAsm.Witness ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement
  ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle
  ProverAsm.Witness.Commit ProverAsm.Witness.CommitMerkle

/-- Tables of `dm` that share bytes: `.LCPI615_0`'s words `1, 2` and `2, 4` (a partial overlap), its word `4`
(inside both), `run_layers`' shuffle table twice at `0x80260` (one object). -/
def tabsP : List (BitVec 64 × List UInt8) :=
  [(0x80060, w 1 ++ w 2), (0x80068, w 2 ++ w 4), (0x80070, w 4), (0x80260, layersShuffleBytes),
    (0x80260, layersShuffleBytes)]

/-- The two regions of `dm` that hold the tables. -/
def tabLay : List (BitVec 64 × Nat) := [(0x80060, 32), (0x80260, 32)]

/-- `n` bytes from byte `j` of region `i` of `dm`, held at `a`. -/
theorem holdsAt_sub {i j : Nat} {a : BitVec 64} {bs : List UInt8} (hi : i < ents.length)
    (hj : j + bs.length ≤ ents[i].2.2.length) (ha : ents[i].1 + BitVec.ofNat 64 j = a)
    (hb : (ents[i].2.2.drop j).take bs.length = bs) : HoldsAt dm a bs := by
  have h := hold_sub (hold i hi) j bs.length hj
  rwa [ha, hb] at h

/-- Each table holds its bytes: `.LCPI615_0`'s region is `ents`' `65`th, the shuffle table's the `86`th. -/
theorem tabsP_bytes : ∀ t ∈ tabsP, BytesAt dm t.1 t.2 := by
  intro t ht
  simp only [tabsP, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact holdsAt_sub (i := 65) (j := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact holdsAt_sub (i := 65) (j := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact holdsAt_sub (i := 65) (j := 16) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact holdsAt_sub (i := 86) (j := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact holdsAt_sub (i := 86) (j := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- A byte of a table is in `tabLay`. -/
theorem tabsP_in {t : BitVec 64 × List UInt8} (ht : t ∈ tabsP) {q : BitVec 64} (hq : InRange t.1 t.2.length q) :
    InRegions tabLay q := by
  simp only [tabsP, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · refine ⟨(0x80060, 32), List.mem_cons_self, ?_⟩
    have hl : (w 1 ++ w 2).length = 16 := by decide
    rw [hl] at hq
    unfold InRange at hq ⊢
    bv_omega
  · refine ⟨(0x80060, 32), List.mem_cons_self, ?_⟩
    have hl : (w 2 ++ w 4).length = 16 := by decide
    rw [hl] at hq
    unfold InRange at hq ⊢
    bv_omega
  · refine ⟨(0x80060, 32), List.mem_cons_self, ?_⟩
    have hl : (w 4).length = 8 := by decide
    rw [hl] at hq
    unfold InRange at hq ⊢
    bv_omega
  · exact ⟨(0x80260, 32), List.mem_cons_of_mem _ List.mem_cons_self, hq⟩
  · exact ⟨(0x80260, 32), List.mem_cons_of_mem _ List.mem_cons_self, hq⟩

/-- `tabLay`'s bytes are data memory of `dm`. -/
theorem mapped_tabLay {q : BitVec 64} (h : InRegions tabLay q) : (dm.get? q).isSome := by
  obtain ⟨r, hr, hq⟩ := h
  simp only [tabLay, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact mapped_inRange (mapped_of (hold 65 (by decide +kernel) : HoldsAt dm 0x80060 _) 32 (by decide +kernel)) hq
  · exact mapped_inRange (mapped_of (hold 86 (by decide +kernel) : HoldsAt dm 0x80260 _) 32 (by decide +kernel)) hq

/-- **The invariant holds with tables that share bytes**: `invM`'s builder, `tabsP`'s five tables, which overlap
exactly, by containment and in part, and agree on their bytes. -/
theorem invM_tabs : MerkleInv pM wBase uM wUptr 2 0 lhW tabsP ArenaM FreeM dm :=
  ProverAsm.Commit.X64.Keep.merkleInv_tabs invM
    (fun t ht q hq ↦
      have hin := tabsP_in ht hq
      ⟨fun ha ↦ arena_none ha (mapped_tabLay hin),
        fun hf ↦ apart (regionsApart_of tabLay _ (by decide +kernel)) hin (free_iff.mp hf),
        fun hp ↦ apart (regionsApart_of tabLay [(pM + BitVec.ofNat 64 mbFlagsPtr, 8)] (by decide +kernel)) hin
          (inRegions_head hp),
        mapped_tabLay hin⟩)
    tabsP_bytes (by unfold NoWrap; decide) (by unfold Apart; decide)

/-- **The old clause fails on these tables**: the builder's regions and the tables together pairwise apart, as
the invariant asked before the tables could share bytes. -/
theorem old_merkleInv_fails :
    ¬ (merkleRegions pM wBase uM wUptr 2 0 tabsP).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
  unfold Apart
  decide

/-- **A table on the builder's header fails the invariant**: the header is one of the builder's regions, each
apart from each table, in any memory. -/
theorem merkleInv_hdr_table (lh : LeafHasher) (Arena Free : BitVec 64 → Prop) (d : DataMem) :
    ¬ MerkleInv pM wBase uM wUptr 2 0 lh [(pM, z 8)] Arena Free d := by
  intro h
  have hap := h.2.2.2.2.2.2 (pM, mbBytes) List.mem_cons_self (pM, z 8) List.mem_cons_self
  revert hap
  unfold Apart
  decide

end ProverAsm.Witness.MerkleTabs

end
