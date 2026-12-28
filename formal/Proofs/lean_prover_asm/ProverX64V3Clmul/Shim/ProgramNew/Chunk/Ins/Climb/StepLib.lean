module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.InsFinal
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.StepEntry

/-!
# A level of the climb: the cuts' regions

- `regions_extra`, `take_rs`, `base_regions`: a cut's regions are the base ones, then its own.
- `ch_get`: a region among a cut's children (`chRs`).
- `blk_of_nodes`: new regions at nodes' addresses, distinct, are in distinct blocks of the nodes.
- `c330_dead`: the `_330` panic's condition never holds.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

/-- **A region past the base ones** of a cut whose regions are the base ones and `l`. -/
theorem regions_extra {c : Cut2} {l : List (Nat × Nat)} (h : c.rs = baseRs ++ l)
    {g : Nat → BitVec 64} {q : Nat} {b : BitVec 64} {m : Nat}
    (hq : (c.regions g)[q]? = some (b, m)) (h11 : 11 ≤ q) :
    ∃ x, l[q - 11]? = some x ∧ b = g x.1 ∧ m = x.2 := by
  have hl : baseRs.length = 11 := rfl
  rw [Cut.regions_get, h, List.getElem?_append_right (by rw [hl]; exact h11), hl] at hq
  cases hx : l[q - 11]? with
  | none => rw [hx] at hq; cases hq
  | some x =>
    rw [hx] at hq
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hq
    exact ⟨x, rfl, hq.1.symm, hq.2.symm⟩

theorem take_rs {c : Cut2} {l : List (Nat × Nat)} (h : c.rs = baseRs ++ l) :
    c.rs.take 11 = baseRs := by
  rw [h]; exact List.take_left' rfl

theorem baseRs_lt26 : ∀ x ∈ baseRs, x.1 < 26 := by decide

theorem baseRs_low : ∀ x ∈ baseRs, x.1 < 101 := fun x hx => by have := baseRs_lt26 x hx; omega

/-- **The base regions**, the ghosts below `101` the same. -/
theorem base_regions {A B : Cut2} (hA : A.rs.take 11 = baseRs) (hB : B.rs.take 11 = baseRs)
    {g g' : Nat → BitVec 64} (hg : ∀ x ∈ baseRs, g' x.1 = g x.1) :
    ∀ j < 11, (B.regions g')[j]? = (A.regions g)[j]? := by
  intro j hj
  rw [Cut.regions_get, Cut.regions_get, ← List.getElem?_take_of_lt hj, hB,
    ← List.getElem?_take_of_lt hj (l := A.rs), hA]
  cases hx : baseRs[j]? with
  | none => rfl
  | some x =>
    simp only [Option.map_some, hg x (List.mem_of_getElem? hx)]

/-- **A region among the children** `chRs c` after `l`. -/
theorem ch_get {l : List (Nat × Nat)} {c k : Nat} {x : Nat × Nat}
    (h : (l ++ chRs c)[k]? = some x) :
    (k < l.length ∧ l[k]? = some x) ∨ ∃ j < c, k = l.length + j ∧ x = (101 + j, 368) := by
  by_cases hk : k < l.length
  · rw [List.getElem?_append_left hk] at h
    exact .inl ⟨hk, h⟩
  · rw [List.getElem?_append_right (by omega)] at h
    simp only [chRs, List.getElem?_map] at h
    cases hj : (List.range c)[k - l.length]? with
    | none => rw [hj] at h; cases h
    | some j =>
      rw [hj] at h
      obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hj
      simp only [Option.map_some, Option.some.injEq] at h
      rw [List.length_range] at hlt
      exact .inr ⟨k - l.length, hlt, by omega, by rw [List.getElem_range] at h; exact h.symm⟩

theorem chRs_get {c j : Nat} (hj : j < c) : (chRs c)[j]? = some (101 + j, 368) := by
  simp only [chRs, List.getElem?_map, List.getElem?_range hj, Option.map_some]

theorem gLow_lt {g : Nat → BitVec 64} {j : Nat} (h : j < 96) : gLow g j = g j := by simp only [gLow, h, ↓reduceIte]

theorem gQ_lt {g : Nat → BitVec 64} {j : Nat} (h : j < 101) : gQ g j = g j := by simp only [gQ, h, ↓reduceIte]

theorem size_int {X : FNode} (h : 0 < X.h) : X.size = 464 := by
  unfold FNode.size; simp only [show X.h ≠ 0 by omega, ↓reduceIte]

/-- A node's size, by its address. -/
def nsz (ns : List FNode) (b : BitVec 64) : Nat := ((ns.find? (·.a == b)).map FNode.size).getD 0

theorem nsz_of {ns : List FNode} (hnd : (ns.map (·.a)).Nodup) {y : FNode} (hy : y ∈ ns) :
    nsz ns y.a = y.size := by
  unfold nsz
  obtain ⟨z, hz⟩ : ∃ z, ns.find? (·.a == y.a) = some z :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨y, hy, by simp⟩)
  have hz1 := List.find?_some hz
  have hz2 := List.mem_of_find?_eq_some hz
  rw [hz]
  simp only [beq_iff_eq] at hz1
  rw [List.inj_on_of_nodup_map hnd hz2 hy hz1]
  rfl

/-- **New regions at nodes' addresses**, distinct regions at distinct addresses: in distinct blocks
of the nodes. -/
theorem blk_of_nodes {ns : List FNode} (hnd : (ns.map (·.a)).Nodup) {R : List (BitVec 64 × Nat)}
    (hn : ∀ q b m, 11 ≤ q → R[q]? = some (b, m) → ∃ y ∈ ns, y.a = b ∧ m ≤ y.size)
    (hd : ∀ q1 q2 b1 m1 b2 m2, 11 ≤ q1 → 11 ≤ q2 → q1 ≠ q2 → R[q1]? = some (b1, m1) →
      R[q2]? = some (b2, m2) → b1 ≠ b2) :
    ∃ blk : Nat → HeapBlock,
      (∀ q b m, 11 ≤ q → R[q]? = some (b, m) → blk q ∈ flatBlocks ns ∧ (blk q).1 = b ∧
        m ≤ (blk q).2) ∧
      (∀ q1 q2 b1 m1 b2 m2, 11 ≤ q1 → 11 ≤ q2 → q1 ≠ q2 → R[q1]? = some (b1, m1) →
        R[q2]? = some (b2, m2) → blk q1 ≠ blk q2) := by
  refine ⟨fun q => ((R[q]?).map fun p => (p.1, nsz ns p.1)).getD (0, 0), ?_, ?_⟩
  · intro q b m hq h
    obtain ⟨y, hy, rfl, hm⟩ := hn q b m hq h
    simp only [h, Option.map_some, Option.getD_some, nsz_of hnd hy]
    exact ⟨node_mem_flat hy, trivial, hm⟩
  · intro q1 q2 b1 m1 b2 m2 h1 h2 hne hq1 hq2 he
    simp only [hq1, hq2, Option.map_some, Option.getD_some] at he
    exact hd q1 q2 b1 m1 b2 m2 h1 h2 hne hq1 hq2 (congrArg Prod.fst he)


/-- **A cut's regions are nodes**: the cut's own regions `l`, each at a node's address. -/
theorem reg_nodes {c : Cut2} {l : List (Nat × Nat)} (h : c.rs = baseRs ++ l) {g : Nat → BitVec 64}
    {ns : List FNode} (hl : ∀ x ∈ l, ∃ y ∈ ns, y.a = g x.1 ∧ x.2 ≤ y.size) :
    ∀ q b m, 11 ≤ q → (c.regions g)[q]? = some (b, m) → ∃ y ∈ ns, y.a = b ∧ m ≤ y.size := by
  intro q b m hq hbq
  obtain ⟨x, hx, rfl, rfl⟩ := regions_extra h hbq hq
  exact hl x (List.mem_of_getElem? hx)

/-- A node is not its own parent. -/
theorem _root_.ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.LinksD.p_ne_a {ns : List FNode} {root : BitVec 64} {H : Nat} {D : BitVec 64 → Prop}
    (hl : LinksD ns root H D) {y : FNode} (hy : y ∈ ns) : y.p ≠ y.a := fun he => by
  by_cases h0 : y.p = 0
  · exact hl.ne0 y hy (he ▸ h0)
  · obtain ⟨m, hm, hma, hmh, -⟩ := hl.up y hy h0
    have := hl.eq_of_a hm hy (hma.trans he)
    rw [this] at hmh
    omega

/-- The edges' windows of an insert's map. -/
theorem insOk_edge {f : Nat → Option Src} {i L : Nat} (h : insOk f i L = true) {j : Nat}
    (hj : j < L - i) : ∀ t < 8, f (368 + 8 * (i + 2 + j) + t) = some (.old (368 + 8 * (i + 1 + j) + t)) := by
  intro t ht
  simp only [insOk, Bool.and_eq_true, List.all_eq_true, List.mem_range'_1] at h
  have := winOk_spec (h.1.1.1.1.1.2 (i + 1 + j) ⟨by omega, by omega⟩) t ht
  rwa [show 368 + 8 * (i + 1 + j + 1) = 368 + 8 * (i + 2 + j) by omega] at this

/-- **The regions of an insert's last cut**, fresh blocks: its own regions `l` at nodes that are not
`X`'s children, at distinct addresses, then `X`'s children from edge `e1`. -/
theorem fr_ins {ns : List FNode} {root : BitVec 64} {H : Nat} {D : BitVec 64 → Prop}
    (hl : LinksD ns root H D) {X : FNode} (hX : X ∈ ns) {e1 cnt : Nat}
    (hcnt : e1 + cnt ≤ X.edges.length) {l : List (Nat × Nat)} {B : Cut2}
    (hB : B.rs = baseRs ++ (l ++ chRs cnt)) {g' : Nat → BitVec 64}
    (hhead : ∀ x ∈ l, ∃ y ∈ ns, y.a = g' x.1 ∧ x.2 ≤ y.size ∧ y.p ≠ X.a)
    (hnd : (l.map fun x ↦ g' x.1).Nodup)
    (hch : ∀ j (hj : j < cnt), g' (101 + j) = X.edges[e1 + j]'(by omega)) :
    ∃ blk : Nat → HeapBlock,
      (∀ q b m, 11 ≤ q → (B.regions g')[q]? = some (b, m) → blk q ∈ flatBlocks ns ∧ (blk q).1 = b ∧
        m ≤ (blk q).2) ∧
      (∀ q1 q2 b1 m1 b2 m2, 11 ≤ q1 → 11 ≤ q2 → q1 ≠ q2 → (B.regions g')[q1]? = some (b1, m1) →
        (B.regions g')[q2]? = some (b2, m2) → blk q1 ≠ blk q2) := by
  -- each region: a head, or the child at edge `e1 + j`
  have hcls : ∀ q b m, 11 ≤ q → (B.regions g')[q]? = some (b, m) →
      (∃ (k : Nat) (hk : k < l.length), q = 11 + k ∧ b = g' l[k].1 ∧ m = l[k].2) ∨
        ∃ j < cnt, q = 11 + l.length + j ∧ b = g' (101 + j) ∧ m = 368 := by
    intro q b m hq h
    obtain ⟨x, hx, rfl, rfl⟩ := regions_extra hB h hq
    rcases ch_get hx with ⟨hk, hx'⟩ | ⟨j, hj, hqj, rfl⟩
    · obtain ⟨-, rfl⟩ := List.getElem?_eq_some_iff.mp hx'
      exact .inl ⟨q - 11, hk, by omega, rfl, rfl⟩
    · exact .inr ⟨j, hj, by omega, rfl, rfl⟩
  have hchild : ∀ j (hj : j < cnt), ∃ c ∈ ns, c.a = g' (101 + j) ∧ c.p = X.a ∧ c.pi = e1 + j := by
    intro j hj
    obtain ⟨c, hc, hca, hcp, hcpi, -⟩ := hl.down X hX (e1 + j) (by omega)
    exact ⟨c, hc, by rw [hca, hch j hj], hcp, hcpi⟩
  refine blk_of_nodes hl.nodup (fun q b m hq h => ?_) (fun q1 q2 b1 m1 b2 m2 h1 h2 hne hq1 hq2 => ?_)
  · rcases hcls q b m hq h with ⟨k, hk, -, rfl, rfl⟩ | ⟨j, hj, -, rfl, rfl⟩
    · obtain ⟨y, hy, hya, hys, -⟩ := hhead _ (List.getElem_mem hk)
      exact ⟨y, hy, hya, hys⟩
    · obtain ⟨c, hc, hca, -⟩ := hchild j hj
      exact ⟨c, hc, hca, c.size_ge⟩
  · intro he
    rcases hcls q1 b1 m1 h1 hq1 with ⟨k1, hk1, rfl, rfl, -⟩ | ⟨j1, hj1, rfl, rfl, -⟩ <;>
      rcases hcls q2 b2 m2 h2 hq2 with ⟨k2, hk2, rfl, rfl, -⟩ | ⟨j2, hj2, rfl, rfl, -⟩
    · have := (List.Nodup.getElem_inj_iff hnd (i := k1) (j := k2) (hi := by simpa using hk1)
        (hj := by simpa using hk2)).mp (by simpa using he)
      omega
    · obtain ⟨y, hy, hya, -, hyp⟩ := hhead _ (List.getElem_mem hk1)
      obtain ⟨c, hc, hca, hcp, -⟩ := hchild j2 hj2
      exact hyp (by rw [hl.eq_of_a hy hc (hya.trans (he.trans hca.symm))]; exact hcp)
    · obtain ⟨y, hy, hya, -, hyp⟩ := hhead _ (List.getElem_mem hk2)
      obtain ⟨c, hc, hca, hcp, -⟩ := hchild j1 hj1
      exact hyp (by rw [hl.eq_of_a hy hc (hya.trans (he.symm.trans hca.symm))]; exact hcp)
    · obtain ⟨c1, hc1, hca1, -, hpi1⟩ := hchild j1 hj1
      obtain ⟨c2, hc2, hca2, -, hpi2⟩ := hchild j2 hj2
      have := congrArg FNode.pi (hl.eq_of_a hc1 hc2 (hca1.trans (he.trans hca2.symm)))
      omega

/-- **The `_330` panic is dead**: the split's height in R14 and R11 are one ghost. -/
theorem c330_dead [Kraken.Labels] (env : Env) : c330.eval env ≠ true := by
  simp [c330, SBool.eval, Chunk.eq64]

/-- A ghost at or below `n`, which `σ` (its ghosts above `n`) does not set. -/
theorem lookup_gt {σ : List (Nat × Sym)} {n : Nat} (h : ∀ q ∈ σ, n < q.1) {j : Nat} (hj : j ≤ n) :
    σ.lookup j = none := by
  induction σ with
  | nil => rfl
  | cons q σ ih =>
    obtain ⟨a, v⟩ := q
    have ha := h (a, v) List.mem_cons_self
    simp only [List.lookup_cons]
    rw [show (j == a) = false from by simp only at ha; simp; omega]
    exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)

/-- The base regions' and the frame's ghosts, the cuts' words. -/
theorem lookup_low {σ : List (Nat × Sym)} (h : ∀ q ∈ σ, 101 ≤ q.1) {j : Nat} (hj : j < 101) :
    σ.lookup j = none := by
  induction σ with
  | nil => rfl
  | cons q σ ih =>
    obtain ⟨a, v⟩ := q
    have ha := h (a, v) List.mem_cons_self
    simp only [List.lookup_cons]
    rw [show (j == a) = false from by simp only at ha; simp; omega]
    exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb
