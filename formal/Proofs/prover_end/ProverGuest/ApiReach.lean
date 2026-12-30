module

public import ProverGuest.PopsSize
import ProverAsm.Heavy

/-!
# The pushes of a call of `aggregate` are below `2 ^ 31` in size

`aggregate` pushes the guest's witness streams before it calls `cpu::prove`. It checks the request, and it walks each child's proof without checking its equations. So for a child whose proof is not valid the values that it pushes can be any, but how many it pushes, and how long each entry is, is fixed by a few numbers:

- `ApiSize`: the raw signatures after the repeats are dropped, the children, the claims of all children, and the blobs;
- `ApiSize.table`: for each stream the greatest number of entries and the greatest length of an entry;
- **`ApiReach`**: the rate, the number of children and the weight are within the limits that `aggregate` checks, and the pushes are within the table;
- **`ApiReach.fits`**: then the size of all pushes is below `2 ^ 31` (`PushesFit`).

**The numbers of the table.**

- A leanXMSS signature has 80 chains, a path of 32 siblings and an index of 4 windows; a leanSPHINCS signature has 17 trees of height 10 and three layers of 40 chains, with paths of at most 20 siblings. A value of 20 bytes is two cells.
- A child's proof has at most 6 levels of queries, 369 queries in all, and trees of depth at most 28: the greatest in the fixed table of the query counts and in the shapes that it admits. A leaf is at most 64 cells. A level's cap has at most 512 nodes, of two cells each. The scalars are padded to 8,192, and a longer list is an error of `aggregate`.
- The orders of the column groups and of the block groups have at most one entry for each column or block of the machine's layout.
- The bytecode's polynomial has at most 64 variables.

**Open**: that the pushes of the Rust are within the table. It is read from the code, function by function; no theorem speaks of `aggregate`. No field of `ApiReach` says anything of the total size.

**For the guest of this fork, with the tables that `guest-export` writes.** Nothing here holds for another guest without new tables and new checks.
-/

namespace ProverGuest

open LeanVM.Guest.Core LeanVM.Guest.Memory

@[expose] public section

/-- **The size and the rate of a call of `cpu::prove` on the guest**: what the theorems of the call use. -/
structure PushesFit (ps : List Pop) (ρ : Nat) : Prop where
  /-- One for each entry, its words, and the bytes of its stream's name. -/
  size : popsSize ps < 2 ^ 31
  rate : 1 ≤ ρ ∧ ρ ≤ 4

/-- **The numbers of a request to `aggregate`**: its raw leanXMSS and leanSPHINCS signatures after the repeats are dropped, its children, the claims of all children of both schemes, and its blobs. -/
structure ApiSize where
  xmss : Nat
  sphincs : Nat
  children : Nat
  childClaims : Nat
  blobs : Nat

/-- The weight that `aggregate` computes. -/
def ApiSize.weight (z : ApiSize) : Nat := 8200 * z.children + 800 * z.blobs + 16 * z.xmss + 100 * z.sphincs + z.childClaims

/-- **For each stream the greatest number of entries and the greatest length of an entry.** -/
def ApiSize.table (z : ApiSize) : List (String × Nat × Nat) :=
  [ -- the node
    ("meta", 1, 8), ("fiat_shamir_iv", 1, 2), ("signers_split", 2 + 2 * z.children, 3),
    ("claims", z.xmss + z.sphincs + z.childClaims, 5), ("dup_claims", z.xmss + z.sphincs + z.childClaims, 5),
    -- a raw leanXMSS signature; both schemes have `wots_chain`
    ("raw_index", z.xmss, 1), ("lx_claim", z.xmss, 13), ("lx_rand", z.xmss, 2), ("lx_stream_edge", z.xmss, 2), ("lx_index", z.xmss, 4), ("lx_windows", z.xmss, 4),
    ("lx_digits", z.xmss, 20), ("wots_chain", z.xmss + 3 * z.sphincs, 160), ("lx_stream", z.xmss, 97), ("lx_sibs", z.xmss, 64), ("lx_q", z.xmss, 48),
    -- a raw leanSPHINCS signature
    ("sp_raw_index", z.sphincs, 1), ("sp_claim", z.sphincs, 13), ("sp_rand", z.sphincs, 2), ("sp_junk", z.sphincs, 5), ("sp_edges", z.sphincs, 8), ("sp_index", z.sphincs, 14),
    ("sp_index_windows", z.sphincs, 5), ("sp_fors_windows", z.sphincs, 34), ("sp_roots", z.sphincs, 18), ("sp_fors", 17 * z.sphincs, 2), ("sp_fors_sibs", 17 * z.sphincs, 20),
    ("sp_fors_q", 17 * z.sphincs, 6), ("sp_sibs", 3 * z.sphincs, 40), ("sp_ctr", 3 * z.sphincs, 4), ("sp_stream", 3 * z.sphincs, 47), ("sp_digits", 3 * z.sphincs, 40), ("sp_top_q", z.sphincs, 21),
    -- a child: its claims
    ("child_meta", z.children, 2), ("child_mono", 2 * z.children, 1), ("child_claim_gap", z.childClaims, 1), ("child_claim_index", z.childClaims, 1), ("child_defer", z.children, 65), ("child_da", z.children, 2),
    -- a child: what the replay read of its proof
    ("stream", z.children, 8192), ("zc_tau_max", z.children, 1), ("table_logs", z.children, 6), ("col_group_order", z.children, 1024), ("block_group_order", z.children, 1024),
    ("merkle_slots", 369 * z.children, 2), ("merkle_leaf_rows", 369 * z.children, 64), ("merkle_children", 10332 * z.children, 2), ("merkle_caps", 6 * z.children, 1024), ("merkle_cap_active", 6 * z.children, 512),
    -- the deferred claims and the blobs
    ("leaf_defer", 1, 1), ("bc_sumcheck_msgs", 1, 128), ("bc_star_hint", 1, 1), ("da_challenge", 1, 1), ("da_n_blobs", 1, 1), ("da_symbols", 128 * z.blobs, 128), ("da_pick", 1, 1)]

/-- **What `aggregate` guarantees of its call of `cpu::prove`**, for a request of the numbers `z`, whether or not the children's proofs are valid. -/
structure ApiReach (z : ApiSize) (ps : List Pop) (ρ : Nat) : Prop where
  /-- `aggregate` returns an error for another rate. -/
  rate : 1 ≤ ρ ∧ ρ ≤ 4
  /-- It returns an error for a greater weight. -/
  weight : z.weight ≤ 200000
  /-- Each push is of a stream of the table. -/
  names : ∀ p ∈ ps, p.1 ∈ z.table.map (·.1)
  /-- A stream has no more entries than the table says. -/
  count : ∀ t ∈ z.table, (ps.filter (·.1 == t.1)).length ≤ t.2.1
  /-- An entry is not longer than the table says. -/
  length : ∀ t ∈ z.table, ∀ p ∈ ps, p.1 = t.1 → p.2.length ≤ t.2.2

end

theorem popsSize_split (q : Pop → Bool) : ∀ ps : List Pop, popsSize ps = popsSize (ps.filter q) + popsSize (ps.filter (!q ·))
  | [] => rfl
  | p :: ps => by
    have h := popsSize_split q ps
    have e : ∀ l : List Pop, popsSize (p :: l) = popSize p + popsSize l := fun l ↦ by rw [popsSize, List.map_cons, List.sum_cons, popsSize]
    by_cases hq : q p = true
    · rw [List.filter_cons_of_pos hq, List.filter_cons_of_neg (by simp [hq]), e, e, h]
      omega
    · rw [List.filter_cons_of_neg hq, List.filter_cons_of_pos (by simpa using hq), e, e, h]
      omega

theorem popsSize_le_mul {b : Nat} : ∀ {ps : List Pop}, (∀ p ∈ ps, popSize p ≤ b) → popsSize ps ≤ ps.length * b
  | [], _ => by simp [popsSize]
  | p :: ps, h => by
    have h1 := h p List.mem_cons_self
    have h2 := popsSize_le_mul fun q hq ↦ h q (List.mem_cons_of_mem _ hq)
    rw [popsSize, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, ← popsSize]
    omega

/-- **The size of pushes within a table**, for names of at most `b` bytes. -/
theorem popsSize_table {b : Nat} : ∀ (T : List (String × Nat × Nat)) (ps : List Pop), (∀ t ∈ T, t.1.utf8ByteSize ≤ b) → (∀ p ∈ ps, p.1 ∈ T.map (·.1)) → (∀ t ∈ T, (ps.filter (·.1 == t.1)).length ≤ t.2.1) →
    (∀ t ∈ T, ∀ p ∈ ps, p.1 = t.1 → p.2.length ≤ t.2.2) → popsSize ps ≤ (T.map fun t ↦ t.2.1 * (1 + t.2.2 + b)).sum
  | [], ps, _, hn, _, _ => by
    obtain rfl : ps = [] := List.eq_nil_iff_forall_not_mem.2 fun p hp ↦ absurd (hn p hp) List.not_mem_nil
    exact Nat.le_refl _
  | t :: T, ps, hb, hn, hc, hl => by
    have h1 : popsSize (ps.filter (·.1 == t.1)) ≤ t.2.1 * (1 + t.2.2 + b) := by
      refine Nat.le_trans (popsSize_le_mul (b := 1 + t.2.2 + b) fun p hp ↦ ?_) (Nat.mul_le_mul_right _ (hc t List.mem_cons_self))
      obtain ⟨hp, he⟩ := List.mem_filter.1 hp
      have he : p.1 = t.1 := by simpa using he
      have h2 := hl t List.mem_cons_self p hp he
      have h3 := hb t List.mem_cons_self
      rw [popSize, he]
      omega
    have h2 := popsSize_table T (ps.filter fun p ↦ !(p.1 == t.1)) (fun u hu ↦ hb u (List.mem_cons_of_mem _ hu)) (fun p hp ↦ by
        obtain ⟨hp, he⟩ := List.mem_filter.1 hp
        refine (List.mem_cons.1 (hn p hp)).resolve_left fun h ↦ ?_
        have h : p.1 = t.1 := h
        simp [h] at he)
      (fun u hu ↦ Nat.le_trans (List.Sublist.length_le (List.Sublist.filter _ List.filter_sublist)) (hc u (List.mem_cons_of_mem _ hu)))
      (fun u hu p hp ↦ hl u (List.mem_cons_of_mem _ hu) p (List.mem_filter.1 hp).1)
    rw [popsSize_split (fun p ↦ p.1 == t.1) ps, List.map_cons, List.sum_cons]
    exact Nat.add_le_add h1 h2

/-- The names of the table have at most 20 bytes. -/
theorem table_names (z : ApiSize) : ∀ t ∈ z.table, t.1.utf8ByteSize ≤ 20 := by
  have h : ∀ n ∈ (ApiSize.mk 0 0 0 0 0).table.map (·.1), n.utf8ByteSize ≤ 20 := by decide +kernel
  exact fun t ht ↦ h t.1 (show t.1 ∈ z.table.map (·.1) from List.mem_map_of_mem ht)

public section

/-- **The pushes of a call of `aggregate` are below `2 ^ 31` in size.** -/
theorem ApiReach.fits {z : ApiSize} {ps : List Pop} {ρ : Nat} (h : ApiReach z ps ρ) : PushesFit ps ρ := by
  refine ⟨Nat.lt_of_le_of_lt (popsSize_table z.table ps (table_names z) h.names h.count h.length) ?_, h.rate⟩
  have hw := h.weight
  unfold ApiSize.weight at hw
  simp only [ApiSize.table, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

end

end ProverGuest

#guard_axioms ProverGuest.ApiReach.fits
