module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.Height

/-!
# The nodes' links across the climb

`LinksD ns root H D`: `LinksX`, the nodes of `parent` `0` the root or at an address of `D`.

- `insCfg ns P i e R`: the right half at `R` (detached) inserted into its left node's parent `P`:
  `P` takes the entry `e` at `i` and the edge `R` at `i + 1` (`FNode.ins`), the right half becomes
  `P`'s child at `i + 1`, `P`'s children past edge `i` move one edge up. `insCfg_links` keeps
  `LinksD`, `entries_insCfg` adds one entry, `flatBlocks_insCfg` adds the entry's blocks.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins

open NativeRustcX64 ProverAsm.Model.End

set_option Elab.async false

@[expose] public section

/-- **The nodes' links, the nodes at `D` detached**: a node of `parent` `0` is the root or at
`D`. -/
structure LinksD (ns : List FNode) (root : BitVec 64) (H : Nat) (D : BitVec 64 → Prop) : Prop where
  nodup : (ns.map (·.a)).Nodup
  hroot : ∃ r ∈ ns, r.a = root ∧ r.h = H ∧ r.p = 0
  ne0 : ∀ n ∈ ns, n.a ≠ 0
  top : ∀ n ∈ ns, n.p = 0 → n.a = root ∨ D n.a
  up : ∀ n ∈ ns, n.p ≠ 0 → ∃ m ∈ ns, m.a = n.p ∧ m.h = n.h + 1 ∧ m.edges[n.pi]? = some n.a
  down : ∀ m ∈ ns, ∀ j (hj : j < m.edges.length), ∃ c ∈ ns, c.a = m.edges[j] ∧ c.p = m.a ∧
    c.pi = j ∧ c.h + 1 = m.h

section
variable {ns : List FNode} {root x : BitVec 64} {H : Nat} {D : BitVec 64 → Prop}

theorem LinksX.toD (h : LinksX ns root H x) : LinksD ns root H (· = x) :=
  ⟨h.nodup, h.hroot, h.ne0, h.top, h.up, h.down⟩

theorem LinksD.toX (h : LinksD ns root H D) (hD : ∀ n ∈ ns, n.p = 0 → D n.a → n.a = root ∨ n.a = x) :
    LinksX ns root H x :=
  ⟨h.nodup, h.hroot, h.ne0, fun n hn hp => (h.top n hn hp).elim .inl (hD n hn hp), h.up, h.down⟩

theorem LinksD.toLinks (h : LinksD ns root H D) (hD : ∀ n ∈ ns, n.p = 0 → D n.a → n.a = root) :
    Links ns root H :=
  ⟨h.nodup, h.hroot, h.ne0, fun n hn hp => (h.top n hn hp).elim id (hD n hn hp), h.up, h.down⟩

theorem LinksD.mono (h : LinksD ns root H D) {D' : BitVec 64 → Prop} (hD : ∀ a, D a → D' a) :
    LinksD ns root H D' :=
  ⟨h.nodup, h.hroot, h.ne0, fun n hn hp => (h.top n hn hp).imp_right (hD _), h.up, h.down⟩

/-- Two nodes at one address are one. -/
theorem LinksD.eq_of_a (h : LinksD ns root H D) {m n : FNode} (hm : m ∈ ns) (hn : n ∈ ns)
    (ha : m.a = n.a) : m = n :=
  List.inj_on_of_nodup_map h.nodup hm hn ha

/-- A node's parent is not its child. -/
theorem LinksD.p_ne_child (h : LinksD ns root H D) {m n : FNode} (hm : m ∈ ns) (hn : n ∈ ns)
    (hp : m.p = n.a) (hnp : n.p = m.a) : False := by
  obtain ⟨q, hq, hqa, hqh, -⟩ := h.up m hm (by rw [hp]; exact h.ne0 n hn)
  obtain ⟨q', hq', hqa', hqh', -⟩ := h.up n hn (by rw [hnp]; exact h.ne0 m hm)
  have e1 : q = n := h.eq_of_a hq hn (hqa.trans hp)
  have e2 : q' = m := h.eq_of_a hq' hm (hqa'.trans hnp)
  subst e1 e2
  omega

end

/-! ## The insert into a parent -/

/-- Node `n` with the entry `e` at `i` and the edge `c` at `i + 1`. -/
def _root_.ProverX64V3Clmul.Shim.ProgramNew.Chunk.FNode.ins (n : FNode) (i : Nat)
    (e : Nat × Nat × Nat × Nat) (c : BitVec 64) : FNode :=
  { n with vals := n.vals.insertIdx i e, edges := n.edges.insertIdx (i + 1) c }

/-- A node after the insert into `P` at `i` of the node at `R`: `P` takes the entry and the edge,
`R` becomes `P`'s child at `i + 1`, `P`'s children past `i` move one edge up. -/
def insUpd (P : FNode) (i : Nat) (e : Nat × Nat × Nat × Nat) (R : BitVec 64) (m : FNode) : FNode :=
  if m.a = P.a then P.ins i e R
  else if m.a = R then { m with p := P.a, pi := i + 1 }
  else if m.p = P.a ∧ i + 1 ≤ m.pi then { m with pi := m.pi + 1 }
  else m

/-- The nodes after the insert into `P` at `i` of the node at `R`. -/
def insCfg (ns : List FNode) (P : FNode) (i : Nat) (e : Nat × Nat × Nat × Nat) (R : BitVec 64) :
    List FNode :=
  ns.map (insUpd P i e R)

section
variable {ns : List FNode} {root : BitVec 64} {H : Nat} {D : BitVec 64 → Prop} {P Rn : FNode}
  {i : Nat} {e : Nat × Nat × Nat × Nat}

theorem insUpd_a (m : FNode) : (insUpd P i e Rn.a m).a = m.a := by
  unfold insUpd FNode.ins
  split
  · rename_i h; exact h.symm
  · split
    · rfl
    · split <;> rfl

theorem insUpd_P : insUpd P i e Rn.a P = P.ins i e Rn.a := by
  unfold insUpd; simp only [↓reduceIte]

theorem insUpd_R (h : Rn.a ≠ P.a) : insUpd P i e Rn.a Rn = { Rn with p := P.a, pi := i + 1 } := by
  unfold insUpd; simp only [h, ↓reduceIte]

/-- A node neither `P` nor `R`: a child of `P` past `i` one edge up, else as it was. -/
theorem insUpd_other {m : FNode} (h1 : m.a ≠ P.a) (h2 : m.a ≠ Rn.a) :
    insUpd P i e Rn.a m = if m.p = P.a ∧ i + 1 ≤ m.pi then { m with pi := m.pi + 1 } else m := by
  unfold insUpd; simp only [h1, h2, ↓reduceIte]

/-- A node other than `P` keeps its height and edges. -/
theorem insUpd_edges {m : FNode} (h1 : m.a ≠ P.a) :
    (insUpd P i e Rn.a m).h = m.h ∧ (insUpd P i e Rn.a m).edges = m.edges := by
  unfold insUpd
  split
  · exact absurd ‹_› h1
  · split
    · exact ⟨by simp, by simp⟩
    · split <;> exact ⟨by simp, by simp⟩

/-- A node neither `R` nor a child of `P` keeps its links up. -/
theorem insUpd_keep {m : FNode} (hP : m.a = P.a → m = P) (h2 : m.a ≠ Rn.a) (hmp : m.p ≠ P.a) :
    (insUpd P i e Rn.a m).p = m.p ∧ (insUpd P i e Rn.a m).pi = m.pi ∧
      (insUpd P i e Rn.a m).h = m.h := by
  by_cases h1 : m.a = P.a
  · obtain rfl := hP h1
    rw [insUpd_P]; exact ⟨rfl, rfl, rfl⟩
  · rw [insUpd_other h1 h2]
    rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hmp h.1)]
    exact ⟨rfl, rfl, rfl⟩

/-- **The insert into a parent keeps the links**: `P` internal, `R` detached one below it, not the
root, `i` an edge of `P`. -/
theorem insCfg_links (hl : LinksD ns root H D) (hP : P ∈ ns) (hR : Rn ∈ ns) (hRp : Rn.p = 0)
    (hRh : Rn.h + 1 = P.h) (hRr : Rn.a ≠ root) (hi : i + 1 ≤ P.edges.length) :
    LinksD (insCfg ns P i e Rn.a) root H D := by
  have hRP : Rn.a ≠ P.a := fun he => by
    have := hl.eq_of_a hR hP he
    rw [this] at hRh; omega
  have hP0 : P.a ≠ 0 := hl.ne0 P hP
  have eqP : ∀ m ∈ ns, m.a = P.a → m = P := fun m hm h => hl.eq_of_a hm hP h
  have eqR : ∀ m ∈ ns, m.a = Rn.a → m = Rn := fun m hm h => hl.eq_of_a hm hR h
  have hmem : ∀ m ∈ ns, insUpd P i e Rn.a m ∈ insCfg ns P i e Rn.a := fun m hm =>
    List.mem_map_of_mem hm
  have hel : (P.edges.insertIdx (i + 1) Rn.a).length = P.edges.length + 1 :=
    List.length_insertIdx_of_le_length hi _
  have hPmem : P.ins i e Rn.a ∈ insCfg ns P i e Rn.a := insUpd_P (Rn := Rn) ▸ hmem P hP
  have hRmem : ({ Rn with p := P.a, pi := i + 1 } : FNode) ∈ insCfg ns P i e Rn.a :=
    insUpd_R hRP ▸ hmem Rn hR
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold insCfg
    rw [List.map_map, show ((·.a) ∘ insUpd P i e Rn.a) = (·.a) from funext fun m => insUpd_a m]
    exact hl.nodup
  · obtain ⟨r, hr, hra, hrh, hrp⟩ := hl.hroot
    have hrR : r.a ≠ Rn.a := fun he => hRr (he ▸ hra)
    have hrp' : r.p ≠ P.a := by rw [hrp]; exact hP0.symm
    obtain ⟨k1, -, k3⟩ := insUpd_keep (i := i) (e := e) (eqP r hr) hrR hrp'
    exact ⟨_, hmem r hr, by rw [insUpd_a, hra], by rw [k3, hrh], by rw [k1, hrp]⟩
  · intro m' hm'
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hm'
    rw [insUpd_a]; exact hl.ne0 m hm
  · intro m' hm' hp0
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hm'
    rw [insUpd_a]
    by_cases h1 : m.a = P.a
    · obtain rfl := eqP m hm h1
      rw [insUpd_P] at hp0
      exact hl.top m hm hp0
    · by_cases h2 : m.a = Rn.a
      · obtain rfl := eqR m hm h2
        rw [insUpd_R hRP] at hp0
        exact absurd hp0 hP0
      · rw [insUpd_other h1 h2] at hp0
        split at hp0
        · exact hl.top m hm hp0
        · exact hl.top m hm hp0
  · intro m' hm' hp0
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hm'
    -- a parent other than `P` is as it was
    have other : ∀ q ∈ ns, q.a ≠ P.a → ∀ {pi : Nat} {a : BitVec 64}, q.edges[pi]? = some a →
        ∃ q' ∈ insCfg ns P i e Rn.a, q'.a = q.a ∧ q'.h = q.h ∧ q'.edges[pi]? = some a :=
      fun q hq hqP pi a he => ⟨_, hmem q hq, insUpd_a q, (insUpd_edges hqP).1,
        by rw [(insUpd_edges hqP).2]; exact he⟩
    by_cases h1 : m.a = P.a
    · obtain rfl := eqP m hm h1
      rw [insUpd_P] at hp0 ⊢
      obtain ⟨q, hq, hqa, hqh, hqe⟩ := hl.up m hm hp0
      have hqP : q.a ≠ m.a := fun he => by rw [eqP q hq he] at hqh; omega
      obtain ⟨q', hq', h1, h2, h3⟩ := other q hq hqP hqe
      exact ⟨q', hq', h1.trans hqa, by rw [h2, hqh]; rfl, h3⟩
    · by_cases h2 : m.a = Rn.a
      · obtain rfl := eqR m hm h2
        rw [insUpd_R hRP]
        refine ⟨_, hPmem, rfl, hRh.symm, ?_⟩
        show (P.edges.insertIdx (i + 1) m.a)[i + 1]? = some m.a
        rw [List.getElem?_insertIdx_self]
        simp [hi]
      · rw [insUpd_other h1 h2] at hp0 ⊢
        by_cases hc : m.p = P.a ∧ i + 1 ≤ m.pi
        · simp only [hc.1, hc.2, and_self, ↓reduceIte] at hp0 ⊢
          obtain ⟨hmp, hmi⟩ := hc
          obtain ⟨q, hq, hqa, hqh, hqe⟩ := hl.up m hm (by rw [hmp]; exact hP0)
          obtain rfl := eqP q hq (hqa.trans hmp)
          refine ⟨_, hPmem, rfl, hqh, ?_⟩
          show (q.edges.insertIdx (i + 1) Rn.a)[m.pi + 1]? = some m.a
          rw [List.getElem?_insertIdx_of_gt (by omega), show m.pi + 1 - 1 = m.pi by omega]
          exact hqe
        · simp only [hc, ↓reduceIte] at hp0 ⊢
          obtain ⟨q, hq, hqa, hqh, hqe⟩ := hl.up m hm hp0
          by_cases hqP : q.a = P.a
          · obtain rfl := eqP q hq hqP
            have hlt : m.pi < i + 1 := by
              by_contra hc'
              exact hc ⟨hqa.symm, by omega⟩
            refine ⟨_, hPmem, hqa, hqh, ?_⟩
            show (q.edges.insertIdx (i + 1) Rn.a)[m.pi]? = some m.a
            rw [List.getElem?_insertIdx_of_lt hlt]
            exact hqe
          · obtain ⟨q', hq', e1, e2, e3⟩ := other q hq hqP hqe
            exact ⟨q', hq', e1.trans hqa, by rw [e2, hqh], e3⟩
  · intro m' hm' j hj
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hm'
    by_cases hmP : m.a = P.a
    · obtain rfl := eqP m hm hmP
      revert hj
      rw [insUpd_P]
      intro hj
      change j < (m.edges.insertIdx (i + 1) Rn.a).length at hj
      rw [hel] at hj
      -- a child of `P` at edge `j`
      have child : ∀ j' (hj' : j' < m.edges.length), ∃ c ∈ ns, c.a = m.edges[j'] ∧ c.p = m.a ∧
          c.pi = j' ∧ c.h + 1 = m.h ∧ c.a ≠ m.a ∧ c.a ≠ Rn.a := fun j' hj' => by
        obtain ⟨c, hc, hca, hcp, hcpi, hch⟩ := hl.down m hm j' hj'
        refine ⟨c, hc, hca, hcp, hcpi, hch, fun he => by rw [eqP c hc he] at hch; omega,
          fun he => ?_⟩
        rw [eqR c hc he, hRp] at hcp
        exact hP0 hcp.symm
      rcases Nat.lt_trichotomy j (i + 1) with hlt | rfl | hgt
      · obtain ⟨c, hc, hca, hcp, hcpi, hch, hcm, hcR⟩ := child j (by omega)
        have hfc : insUpd m i e Rn.a c = c := by
          rw [insUpd_other hcm hcR]
          exact ite_eq_right_of_eq_false _ _ (eq_false fun h => by omega)
        refine ⟨c, hfc ▸ hmem c hc, ?_, hcp, hcpi, hch⟩
        show c.a = (m.edges.insertIdx (i + 1) Rn.a)[j]
        rw [List.getElem_insertIdx_of_lt hlt]
        exact hca
      · refine ⟨_, hRmem, ?_, rfl, rfl, hRh⟩
        show Rn.a = (m.edges.insertIdx (i + 1) Rn.a)[i + 1]
        rw [List.getElem_insertIdx_self]
      · obtain ⟨k, rfl⟩ : ∃ k, j = (i + 1) + k + 1 := ⟨j - (i + 2), by omega⟩
        obtain ⟨c, hc, hca, hcp, hcpi, hch, hcm, hcR⟩ := child (i + 1 + k) (by omega)
        have hfc : insUpd m i e Rn.a c = { c with pi := c.pi + 1 } := by
          rw [insUpd_other hcm hcR]
          exact ite_eq_left_of_eq_true _ _ (eq_true ⟨hcp, by omega⟩)
        have hca' : c.a = (m.edges.insertIdx (i + 1) Rn.a)[i + 1 + k + 1] := by
          rw [List.getElem_insertIdx_of_gt (by omega)]
          exact hca
        refine ⟨insUpd m i e Rn.a c, hmem c hc, ?_, ?_, ?_, ?_⟩ <;> rw [hfc]
        · exact hca'
        · exact hcp
        · show c.pi + 1 = _
          omega
        · exact hch
    · obtain ⟨he1, he2⟩ := insUpd_edges (i := i) (e := e) (Rn := Rn) hmP
      revert hj
      rw [he2]
      intro hj
      obtain ⟨c, hc, hca, hcp, hcpi, hch⟩ := hl.down m hm j hj
      have hcR : c.a ≠ Rn.a := fun he => by
        rw [eqR c hc he, hRp] at hcp
        exact hl.ne0 m hm hcp.symm
      have hcp' : c.p ≠ P.a := fun he => hmP (hcp.symm.trans he)
      obtain ⟨k1, k2, k3⟩ := insUpd_keep (i := i) (e := e) (eqP c hc) hcR hcp'
      exact ⟨_, hmem c hc, (insUpd_a c).trans hca, by rw [k1, hcp, insUpd_a], k2.trans hcpi,
        by rw [k3, he1]; exact hch⟩

/-- The insert adds the entry. -/
theorem entries_insCfg (hl : LinksD ns root H D) (hP : P ∈ ns) (hi : i ≤ P.vals.length) :
    entries (insCfg ns P i e Rn.a) = entries ns + 1 := by
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hP
  have hnd := hl.nodup
  simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons, List.mem_map,
    List.mem_cons] at hnd
  have h1 : ∀ m ∈ l1, (insUpd P i e Rn.a m).vals = m.vals := fun m hm => by
    have : m.a ≠ P.a := fun he => hnd.2.2 m.a ⟨m, hm, rfl⟩ P.a (.inl rfl) he
    unfold insUpd; simp only [this, ↓reduceIte]; split
    · rfl
    · split <;> rfl
  have h2 : ∀ m ∈ l2, (insUpd P i e Rn.a m).vals = m.vals := fun m hm => by
    have : m.a ≠ P.a := fun he => hnd.2.1.1 ⟨m, hm, he⟩
    unfold insUpd; simp only [this, ↓reduceIte]; split
    · rfl
    · split <;> rfl
  have hPv : (insUpd P i e Rn.a P).vals = P.vals.insertIdx i e := by
    unfold insUpd; simp only [↓reduceIte]; rfl
  unfold entries insCfg
  simp only [List.map_append, List.map_cons, List.map_map, List.sum_append, List.sum_cons]
  rw [show (List.map ((·.vals.length) ∘ insUpd P i e Rn.a) l1) = l1.map (·.vals.length) from
      List.map_congr_left fun m hm => by simp only [Function.comp, h1 m hm],
    show (List.map ((·.vals.length) ∘ insUpd P i e Rn.a) l2) = l2.map (·.vals.length) from
      List.map_congr_left fun m hm => by simp only [Function.comp, h2 m hm]]
  simp only [hPv, List.length_insertIdx_of_le_length hi]
  omega

/-- The insert adds the entry's blocks. -/
theorem flatBlocks_insCfg (hl : LinksD ns root H D) (hP : P ∈ ns) (hi : i ≤ P.vals.length) :
    (flatBlocks (insCfg ns P i e Rn.a)).Perm (vecBlock 2 e.2.1 e.2.2.1 ++ flatBlocks ns) := by
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hP
  have hnd := hl.nodup
  simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons, List.mem_map,
    List.mem_cons] at hnd
  have hb : ∀ m, m.a ≠ P.a → (insUpd P i e Rn.a m).blocks = m.blocks := fun m hm => by
    unfold insUpd; simp only [hm, ↓reduceIte]; split
    · rfl
    · split <;> rfl
  have h1 : l1.flatMap (fun m ↦ (insUpd P i e Rn.a m).blocks) = l1.flatMap FNode.blocks :=
    List.flatMap_congr fun m hm => hb m fun he => hnd.2.2 m.a ⟨m, hm, rfl⟩ P.a (.inl rfl) he
  have h2 : l2.flatMap (fun m ↦ (insUpd P i e Rn.a m).blocks) = l2.flatMap FNode.blocks :=
    List.flatMap_congr fun m hm => hb m fun he => hnd.2.1.1 ⟨m, hm, he⟩
  have hPb : (insUpd P i e Rn.a P).blocks.Perm (vecBlock 2 e.2.1 e.2.2.1 ++ P.blocks) := by
    have hPv : insUpd P i e Rn.a P = P.ins i e Rn.a := by unfold insUpd; simp only [↓reduceIte]
    rw [hPv]
    simp only [FNode.blocks, FNode.ins, FNode.size, FNode.vblocks]
    have := ((List.perm_insertIdx e P.vals hi).flatMap_right
      (fun v : Nat × Nat × Nat × Nat ↦ vecBlock 2 v.2.1 v.2.2.1))
    rw [List.flatMap_cons] at this
    exact (this.cons _).trans List.perm_middle.symm
  unfold flatBlocks insCfg
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_map]
  rw [h1, h2]
  refine ((hPb.append_right _).append_left _).trans ?_
  simpa only [List.append_assoc] using perm_mid3 (l1.flatMap FNode.blocks)
    (vecBlock 2 e.2.1 e.2.2.1) (P.blocks ++ l2.flatMap FNode.blocks)

end

/-! ## A new root -/

/-- The new root at `N`: height `H + 1`, `parent` `0`, the entry `e`, the old root `L` and the right
half `R` its children. -/
def rootNode (N : BitVec 64) (H : Nat) (e : Nat × Nat × Nat × Nat) (L R : BitVec 64) : FNode :=
  ⟨N, H + 1, 0, 0, [e], [L, R]⟩

/-- A node under the new root `N`: the old root `L` its child `0`, the right half `R` its child
`1`. -/
def nrUpd (L R N : BitVec 64) (m : FNode) : FNode :=
  if m.a = L then { m with p := N, pi := 0 } else if m.a = R then { m with p := N, pi := 1 } else m

/-- The nodes under a new root. -/
def nrCfg (ns : List FNode) (N : BitVec 64) (H : Nat) (e : Nat × Nat × Nat × Nat) (L R : BitVec 64) :
    List FNode :=
  rootNode N H e L R :: ns.map (nrUpd L R N)

section
variable {ns : List FNode} {root x N : BitVec 64} {H : Nat} {e : Nat × Nat × Nat × Nat}

theorem nrUpd_a (m : FNode) : (nrUpd root x N m).a = m.a := by
  unfold nrUpd; split
  · rfl
  · split <;> rfl

theorem nrUpd_keep (m : FNode) : (nrUpd root x N m).h = m.h ∧ (nrUpd root x N m).edges = m.edges ∧
    (nrUpd root x N m).vals = m.vals := by
  unfold nrUpd; split
  · exact ⟨rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl⟩

theorem nrUpd_other {m : FNode} (h1 : m.a ≠ root) (h2 : m.a ≠ x) : nrUpd root x N m = m := by
  unfold nrUpd; simp only [h1, h2, ↓reduceIte]

/-- **The links under a new root**: the old root and the detached right half at its height become
the new root's children. -/
theorem nrCfg_links (hl : LinksX ns root H x) {nR : FNode} (hR : nR ∈ ns) (hRa : nR.a = x)
    (hRh : nR.h = H) (hxr : x ≠ root) (hN : ∀ m ∈ ns, m.a ≠ N) (hN0 : N ≠ 0) :
    Links (nrCfg ns N H e root x) N (H + 1) := by
  obtain ⟨nL, hL, hLa, hLh, hLp⟩ := hl.hroot
  have hd := hl.toD
  have hRp : nR.p = 0 := by
    by_contra hp
    obtain ⟨t, ht, htp, -, hlt⟩ := hl.top_above nR hR
    have := hlt hp
    rcases hl.top t ht htp with h | h
    · rw [hl.root_h ht h] at this; omega
    · rw [hd.eq_of_a ht hR (h.trans hRa.symm)] at this; omega
  have hmem : ∀ m ∈ ns, nrUpd root x N m ∈ nrCfg ns N H e root x := fun m hm =>
    List.mem_cons_of_mem _ (List.mem_map_of_mem hm)
  have hLu : nrUpd root x N nL = { nL with p := N, pi := 0 } := by
    unfold nrUpd; simp only [hLa, ↓reduceIte]
  have hRu : nrUpd root x N nR = { nR with p := N, pi := 1 } := by
    unfold nrUpd; simp only [hRa, hxr, ↓reduceIte]
  -- a node of `parent` other than `0` is neither
  have hother : ∀ m ∈ ns, m.p ≠ 0 → nrUpd root x N m = m := fun m hm hp =>
    nrUpd_other (fun h => hp (by rw [hd.eq_of_a hm hL (h.trans hLa.symm)]; exact hLp))
      (fun h => hp (by rw [hd.eq_of_a hm hR (h.trans hRa.symm)]; exact hRp))
  refine ⟨?_, ⟨_, List.mem_cons_self, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
  · have e1 : (nrCfg ns N H e root x).map (·.a) = N :: ns.map (·.a) := by
      simp only [nrCfg, List.map_cons, List.map_map]
      rw [show ((·.a) ∘ nrUpd root x N) = (·.a) from funext fun m => nrUpd_a m]
      rfl
    rw [e1, List.nodup_cons]
    exact ⟨fun h => by
      obtain ⟨m, hm, he⟩ := List.mem_map.mp h
      exact hN m hm he, hl.nodup⟩
  · intro m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hN0
    · obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
      rw [nrUpd_a]; exact hl.ne0 m0 hm0
  · intro m hm hp
    rcases List.mem_cons.mp hm with rfl | hm
    · rfl
    · obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
      exfalso
      unfold nrUpd at hp
      split at hp
      · exact hN0 hp
      · split at hp
        · exact hN0 hp
        · rcases hl.top m0 hm0 hp with h | h
          · contradiction
          · contradiction
  · intro m hm hp
    rcases List.mem_cons.mp hm with rfl | hm
    · exact absurd rfl hp
    · obtain ⟨m, hm0, rfl⟩ := List.mem_map.mp hm
      replace hm := hm0
      by_cases h1 : m.a = root
      · have := hd.eq_of_a hm hL (h1.trans hLa.symm)
        subst this
        rw [hLu]
        exact ⟨_, List.mem_cons_self, rfl, by simp [rootNode, hLh], by simp [rootNode, hLa]⟩
      · by_cases h2 : m.a = x
        · have := hd.eq_of_a hm hR (h2.trans hRa.symm)
          subst this
          rw [hRu]
          exact ⟨_, List.mem_cons_self, rfl, by simp [rootNode, hRh], by simp [rootNode, hRa]⟩
        · rw [nrUpd_other h1 h2] at hp ⊢
          obtain ⟨q, hq, hqa, hqh, hqe⟩ := hl.up m hm hp
          obtain ⟨k1, k2, -⟩ := nrUpd_keep (root := root) (x := x) (N := N) q
          exact ⟨_, hmem q hq, by rw [nrUpd_a]; exact hqa, by rw [k1]; exact hqh,
            by rw [k2]; exact hqe⟩
  · intro m hm j hj
    rcases List.mem_cons.mp hm with rfl | hm
    · simp only [rootNode, List.length_cons, List.length_nil] at hj
      match j, hj with
      | 0, _ =>
        refine ⟨_, hmem nL hL, by rw [nrUpd_a, hLa]; rfl, by simp [hLu, rootNode], by simp [hLu], ?_⟩
        rw [hLu]; show nL.h + 1 = H + 1; rw [hLh]
      | 1, _ =>
        refine ⟨_, hmem nR hR, by rw [nrUpd_a, hRa]; rfl, by simp [hRu, rootNode], by simp [hRu], ?_⟩
        rw [hRu]; show nR.h + 1 = H + 1; rw [hRh]
    · obtain ⟨m, hm0, rfl⟩ := List.mem_map.mp hm
      replace hm := hm0
      obtain ⟨k1, k2, -⟩ := nrUpd_keep (root := root) (x := x) (N := N) m
      revert hj
      rw [k2]
      intro hj
      obtain ⟨c, hc, hca, hcp, hcpi, hch⟩ := hl.down m hm j hj
      have hcp0 : c.p ≠ 0 := by rw [hcp]; exact hl.ne0 m hm
      refine ⟨c, ?_, hca, by rw [hcp, nrUpd_a], hcpi, by rw [k1]; exact hch⟩
      rw [← hother c hc hcp0]
      exact hmem c hc

theorem entries_nrCfg (L R : BitVec 64) : entries (nrCfg ns N H e L R) = entries ns + 1 := by
  unfold entries nrCfg
  simp only [List.map_cons, List.map_map, List.sum_cons, rootNode, List.length_singleton]
  rw [show ((·.vals.length) ∘ nrUpd L R N) = (·.vals.length) from funext fun m => by
    simp only [Function.comp, (nrUpd_keep (root := L) (x := R) (N := N) m).2.2]]
  omega

theorem flatBlocks_nrCfg (L R : BitVec 64) :
    flatBlocks (nrCfg ns N H e L R) = (N, 464) :: vecBlock 2 e.2.1 e.2.2.1 ++ flatBlocks ns := by
  have : ∀ m : FNode, (nrUpd L R N m).blocks = m.blocks := fun m => by
    unfold nrUpd; split
    · rfl
    · split <;> rfl
  have hr : (rootNode N H e L R).blocks = (N, 464) :: vecBlock 2 e.2.1 e.2.2.1 := by
    simp [FNode.blocks, FNode.size, FNode.vblocks, rootNode]
  unfold flatBlocks nrCfg
  rw [List.flatMap_cons, List.flatMap_map]
  simp only [this]
  rw [hr]

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins
