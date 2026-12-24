module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.Links

/-!
# An internal node's split

`splitCfg ns P m N`: the node `P` (internal, `11` entries) split at its entry `m`: `P` keeps the
entries before `m` and the edges up to `m` (`splitL`), a new node at `N` (detached, `parent` `0`)
takes the entries after `m` and the edges after `m` (`splitR`), `P`'s children past edge `m` its,
their `parent_idx` less `m + 1`. Entry `m` leaves the nodes.

`splitCfg_links` keeps `LinksD`, the new node detached; `entries_splitCfg`, `flatBlocks_splitCfg`.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins

open NativeRustcX64 ProverAsm.Model.End

set_option Elab.async false

@[expose] public section

/-- The split node's left half. -/
def splitL (P : FNode) (m : Nat) : FNode :=
  { P with vals := P.vals.take m, edges := P.edges.take (m + 1) }

/-- The split node's right half, at `N`. -/
def splitR (P : FNode) (m : Nat) (N : BitVec 64) : FNode :=
  ⟨N, P.h, 0, 0, P.vals.drop (m + 1), P.edges.drop (m + 1)⟩

/-- A node after `P`'s split at `m`. -/
def splitUpd (P : FNode) (m : Nat) (N : BitVec 64) (c : FNode) : FNode :=
  if c.a = P.a then splitL P m
  else if c.p = P.a ∧ m + 1 ≤ c.pi then { c with p := N, pi := c.pi - (m + 1) } else c

/-- The nodes after `P`'s split at `m`, the right half at `N`. -/
def splitCfg (ns : List FNode) (P : FNode) (m : Nat) (N : BitVec 64) : List FNode :=
  splitR P m N :: ns.map (splitUpd P m N)

section
variable {ns : List FNode} {root : BitVec 64} {H : Nat} {D : BitVec 64 → Prop} {P : FNode}
  {m : Nat} {N : BitVec 64}

theorem splitUpd_a (c : FNode) : (splitUpd P m N c).a = c.a := by
  unfold splitUpd
  split
  · rename_i h; exact h.symm
  · split <;> rfl

theorem splitUpd_P : splitUpd P m N P = splitL P m := by
  unfold splitUpd; simp

theorem splitUpd_other {c : FNode} (h : c.a ≠ P.a) :
    splitUpd P m N c = if c.p = P.a ∧ m + 1 ≤ c.pi then { c with p := N, pi := c.pi - (m + 1) }
      else c := by
  unfold splitUpd; exact ite_eq_right_of_eq_false _ _ (eq_false h) ▸ rfl

theorem splitUpd_keep {c : FNode} (h : c.a ≠ P.a) :
    (splitUpd P m N c).h = c.h ∧ (splitUpd P m N c).edges = c.edges ∧
      (splitUpd P m N c).vals = c.vals := by
  rw [splitUpd_other h]
  split <;> exact ⟨rfl, rfl, rfl⟩

/-- **The split keeps the links**, the right half detached: `P` internal with `L + 1` edges,
`m < L`, `N` a new nonzero address. -/
theorem splitCfg_links (hl : LinksD ns root H D) (hP : P ∈ ns) (hh : 0 < P.h)
    (hel : P.edges.length = P.vals.length + 1) (hm : m < P.vals.length)
    (hN : ∀ c ∈ ns, c.a ≠ N) (hN0 : N ≠ 0) :
    LinksD (splitCfg ns P m N) root H (fun a ↦ D a ∨ a = N) := by
  have hP0 : P.a ≠ 0 := hl.ne0 P hP
  have hNP : N ≠ P.a := fun h => hN P hP h.symm
  have eqP : ∀ c ∈ ns, c.a = P.a → c = P := fun c hc h => hl.eq_of_a hc hP h
  have hmem : ∀ c ∈ ns, splitUpd P m N c ∈ splitCfg ns P m N := fun c hc =>
    List.mem_cons_of_mem _ (List.mem_map_of_mem hc)
  have hRmem : splitR P m N ∈ splitCfg ns P m N := List.mem_cons_self
  have hLmem : splitL P m ∈ splitCfg ns P m N := splitUpd_P ▸ hmem P hP
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e1 : (splitCfg ns P m N).map (·.a) = N :: ns.map (·.a) := by
      simp only [splitCfg, List.map_cons, List.map_map]
      rw [show ((·.a) ∘ splitUpd P m N) = (·.a) from funext fun c => splitUpd_a c]
      rfl
    rw [e1, List.nodup_cons]
    exact ⟨fun h => by
      obtain ⟨c, hc, he⟩ := List.mem_map.mp h
      exact hN c hc he, hl.nodup⟩
  · obtain ⟨r, hr, hra, hrh, hrp⟩ := hl.hroot
    refine ⟨splitUpd P m N r, hmem r hr, by rw [splitUpd_a, hra], ?_, ?_⟩
    · by_cases h1 : r.a = P.a
      · rw [eqP r hr h1, splitUpd_P]; rw [eqP r hr h1] at hrh; exact hrh
      · rw [(splitUpd_keep h1).1, hrh]
    · by_cases h1 : r.a = P.a
      · rw [eqP r hr h1, splitUpd_P]; rw [eqP r hr h1] at hrp; exact hrp
      · rw [splitUpd_other h1]
        simp only [hrp, show ¬(0 = P.a) from fun h => hP0 h.symm, false_and, ↓reduceIte]
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hN0
    · obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hc
      rw [splitUpd_a]; exact hl.ne0 c hc'
  · intro c hc hp
    rcases List.mem_cons.mp hc with rfl | hc
    · exact .inr (.inr rfl)
    · obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hc
      rw [splitUpd_a]
      by_cases h1 : c.a = P.a
      · rw [eqP c hc' h1, splitUpd_P] at hp
        rw [eqP c hc' h1]
        exact (hl.top P hP hp).imp_right Or.inl
      · rw [splitUpd_other h1] at hp
        split at hp
        · exact absurd hp hN0
        · exact (hl.top c hc' hp).imp_right .inl
  · intro c hc hp
    rcases List.mem_cons.mp hc with rfl | hc
    · exact absurd rfl hp
    · obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hc
      by_cases h1 : c.a = P.a
      · obtain rfl := eqP c hc' h1
        rw [splitUpd_P] at hp ⊢
        obtain ⟨q, hq, hqa, hqh, hqe⟩ := hl.up c hc' hp
        have hqP : q.a ≠ c.a := fun he => by rw [eqP q hq he] at hqh; omega
        obtain ⟨k1, k2, -⟩ := splitUpd_keep (m := m) (N := N) hqP
        exact ⟨_, hmem q hq, by rw [splitUpd_a]; exact hqa, by rw [k1, hqh]; rfl,
          by rw [k2]; exact hqe⟩
      · rw [splitUpd_other h1] at hp ⊢
        by_cases hc2 : c.p = P.a ∧ m + 1 ≤ c.pi
        · simp only [hc2.1, hc2.2, and_self, ↓reduceIte] at hp ⊢
          obtain ⟨q, hq, hqa, hqh, hqe⟩ := hl.up c hc' (by rw [hc2.1]; exact hP0)
          obtain rfl := eqP q hq (hqa.trans hc2.1)
          refine ⟨_, hRmem, rfl, hqh, ?_⟩
          show (q.edges.drop (m + 1))[c.pi - (m + 1)]? = some c.a
          rw [List.getElem?_drop, show m + 1 + (c.pi - (m + 1)) = c.pi by omega]
          exact hqe
        · simp only [hc2, ↓reduceIte] at hp ⊢
          obtain ⟨q, hq, hqa, hqh, hqe⟩ := hl.up c hc' hp
          by_cases hqP : q.a = P.a
          · obtain rfl := eqP q hq hqP
            have hlt : c.pi < m + 1 := by
              by_contra hcc
              exact hc2 ⟨hqa.symm, by omega⟩
            refine ⟨_, hLmem, hqa, hqh, ?_⟩
            show (q.edges.take (m + 1))[c.pi]? = some c.a
            rw [List.getElem?_take_of_lt hlt]
            exact hqe
          · obtain ⟨k1, k2, -⟩ := splitUpd_keep (m := m) (N := N) hqP
            exact ⟨_, hmem q hq, by rw [splitUpd_a]; exact hqa, by rw [k1, hqh],
              by rw [k2]; exact hqe⟩
  · intro c hc j hj
    -- a child of `P` at edge `k`
    have child : ∀ k (hk : k < P.edges.length), ∃ x ∈ ns, x.a = P.edges[k] ∧ x.p = P.a ∧
        x.pi = k ∧ x.h + 1 = P.h ∧ x.a ≠ P.a := fun k hk => by
      obtain ⟨x, hx, hxa, hxp, hxpi, hxh⟩ := hl.down P hP k hk
      exact ⟨x, hx, hxa, hxp, hxpi, hxh, fun he => by rw [eqP x hx he] at hxh; omega⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · change j < (P.edges.drop (m + 1)).length at hj
      rw [List.length_drop] at hj
      obtain ⟨x, hx, hxa, hxp, hxpi, hxh, hxP⟩ := child (m + 1 + j) (by omega)
      have hfx : splitUpd P m N x = { x with p := N, pi := x.pi - (m + 1) } := by
        rw [splitUpd_other hxP]
        exact ite_eq_left_of_eq_true _ _ (eq_true ⟨hxp, by omega⟩)
      refine ⟨_, hmem x hx, ?_, ?_, ?_, ?_⟩ <;> rw [hfx]
      · show x.a = (P.edges.drop (m + 1))[j]
        rw [List.getElem_drop]; exact hxa
      · rfl
      · show x.pi - (m + 1) = j; omega
      · exact hxh
    · obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hc
      by_cases h1 : c.a = P.a
      · obtain rfl := eqP c hc' h1
        revert hj
        rw [splitUpd_P]
        intro hj
        change j < (c.edges.take (m + 1)).length at hj
        rw [List.length_take] at hj
        obtain ⟨x, hx, hxa, hxp, hxpi, hxh, hxP⟩ := child j (by omega)
        have hfx : splitUpd c m N x = x := by
          rw [splitUpd_other hxP]
          exact ite_eq_right_of_eq_false _ _ (eq_false fun h => by omega)
        refine ⟨x, hfx ▸ hmem x hx, ?_, hxp, hxpi, hxh⟩
        show x.a = (c.edges.take (m + 1))[j]
        rw [List.getElem_take]; exact hxa
      · obtain ⟨k1, k2, -⟩ := splitUpd_keep (m := m) (N := N) h1
        revert hj
        rw [k2]
        intro hj
        obtain ⟨x, hx, hxa, hxp, hxpi, hxh⟩ := hl.down c hc' j hj
        have hxP : x.p ≠ P.a := fun he => h1 (hxp.symm.trans he)
        have hfx : (splitUpd P m N x).a = x.a ∧ (splitUpd P m N x).p = x.p ∧
            (splitUpd P m N x).pi = x.pi ∧ (splitUpd P m N x).h = x.h := by
          by_cases hxa' : x.a = P.a
          · obtain rfl := eqP x hx hxa'
            rw [splitUpd_P]; exact ⟨rfl, rfl, rfl, rfl⟩
          · rw [splitUpd_other hxa', ite_eq_right_of_eq_false _ _ (eq_false fun h => hxP h.1)]
            exact ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨_, hmem x hx, by rw [hfx.1, hxa], by rw [hfx.2.1, hxp, splitUpd_a], by rw [hfx.2.2.1, hxpi],
          by rw [hfx.2.2.2, k1]; exact hxh⟩

/-- The split takes entry `m` out. -/
theorem entries_splitCfg (hl : LinksD ns root H D) (hP : P ∈ ns) (hm : m < P.vals.length) :
    entries (splitCfg ns P m N) + 1 = entries ns := by
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hP
  have hnd := hl.nodup
  simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons, List.mem_map,
    List.mem_cons] at hnd
  have h1 : ∀ c ∈ l1, (splitUpd P m N c).vals = c.vals := fun c hc =>
    (splitUpd_keep fun he => hnd.2.2 c.a ⟨c, hc, rfl⟩ P.a (.inl rfl) he).2.2
  have h2 : ∀ c ∈ l2, (splitUpd P m N c).vals = c.vals := fun c hc =>
    (splitUpd_keep fun he => hnd.2.1.1 ⟨c, hc, he⟩).2.2
  unfold entries splitCfg
  simp only [List.map_cons, List.map_append, List.map_map, List.sum_cons, List.sum_append]
  rw [show (List.map ((·.vals.length) ∘ splitUpd P m N) l1) = l1.map (·.vals.length) from
      List.map_congr_left fun c hc => by simp only [Function.comp, h1 c hc],
    show (List.map ((·.vals.length) ∘ splitUpd P m N) l2) = l2.map (·.vals.length) from
      List.map_congr_left fun c hc => by simp only [Function.comp, h2 c hc]]
  simp only [splitUpd_P, splitL, splitR, List.length_take, List.length_drop]
  have : min m P.vals.length = m := Nat.min_eq_left hm.le
  omega

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins
