module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Flat

/-!
# A node of the map replaced

`setN ns n'` replaces the node at `n'`'s address by `n'`. With distinct addresses the list splits
around the old node (`setN_split`): the entries and the blocks change by the old node's and the new
one's (`entries_setN`, `flatBlocks_setN_perm`), and a replacement that keeps the links (`SameLinks`:
the height, `parent`, `parent_idx` and edges) keeps `Links` (`Links.setN`). `setVal` replaces one
entry of a node.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Model.End

set_option Elab.async false

@[expose] public section

/-- The nodes with the one at `n'`'s address replaced by `n'`. -/
def setN (ns : List FNode) (n' : FNode) : List FNode :=
  ns.map fun m ↦ if m.a = n'.a then n' else m

/-- Node `n`'s entry `i` replaced by `v`. -/
def FNode.setVal (n : FNode) (i : Nat) (v : Nat × Nat × Nat × Nat) : FNode :=
  { n with vals := n.vals.set i v }

/-- Two nodes with the same address, height, `parent`, `parent_idx` and edges. -/
def SameLinks (n n' : FNode) : Prop :=
  n'.a = n.a ∧ n'.h = n.h ∧ n'.p = n.p ∧ n'.pi = n.pi ∧ n'.edges = n.edges

theorem sameLinks_setVal (n : FNode) (i : Nat) (v : Nat × Nat × Nat × Nat) :
    SameLinks n (n.setVal i v) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem perm_mid3 {α : Type} (a b c : List α) : (a ++ b ++ c).Perm (b ++ (a ++ c)) := by
  rw [← List.append_assoc]
  exact List.perm_append_comm.append_right c

theorem perm_cons_mid3 {α : Type} (x : α) (a b c : List α) :
    (x :: (a ++ b ++ c)).Perm (b ++ x :: (a ++ c)) :=
  ((perm_mid3 a b c).cons x).trans List.perm_middle.symm

section
variable {ns : List FNode} {n n' : FNode}

theorem setN_eq_self (h : ∀ m ∈ ns, m.a ≠ n'.a) : setN ns n' = ns := by
  unfold setN
  conv => rhs; rw [← List.map_id ns]
  exact List.map_congr_left fun m hm => by simp [h m hm]

/-- **The nodes around the replaced one**: distinct addresses, `n` the node at `n'`'s address. -/
theorem setN_split (hnd : (ns.map (·.a)).Nodup) (hn : n ∈ ns) (ha : n'.a = n.a) :
    ∃ l1 l2, ns = l1 ++ n :: l2 ∧ setN ns n' = l1 ++ n' :: l2 ∧ (∀ m ∈ l1, m.a ≠ n.a) ∧
      ∀ m ∈ l2, m.a ≠ n.a := by
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hn
  have hnd' := hnd
  simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons, List.mem_map,
    List.mem_cons] at hnd'
  have h1 : ∀ m ∈ l1, m.a ≠ n.a := fun m hm he =>
    hnd'.2.2 m.a ⟨m, hm, rfl⟩ n.a (.inl rfl) he
  have h2 : ∀ m ∈ l2, m.a ≠ n.a := fun m hm he => hnd'.2.1.1 ⟨m, hm, he⟩
  refine ⟨l1, l2, rfl, ?_, h1, h2⟩
  unfold setN
  rw [List.map_append, List.map_cons, show (if n.a = n'.a then n' else n) = n' by simp [ha]]
  rw [show l1.map (fun m ↦ if m.a = n'.a then n' else m) = l1 from by
      conv => rhs; rw [← List.map_id l1]
      exact List.map_congr_left fun m hm => by simp [ha, h1 m hm],
    show l2.map (fun m ↦ if m.a = n'.a then n' else m) = l2 from by
      conv => rhs; rw [← List.map_id l2]
      exact List.map_congr_left fun m hm => by simp [ha, h2 m hm]]

theorem mem_setN {m : FNode} (h : m ∈ setN ns n') : m = n' ∨ (m ∈ ns ∧ m.a ≠ n'.a) := by
  unfold setN at h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  by_cases hxa : x.a = n'.a
  · exact .inl (by simp [hxa])
  · exact .inr ⟨by simp only [hxa, ↓reduceIte]; exact hx, by simp only [hxa, ↓reduceIte]; exact hxa⟩

theorem setN_mem (hn : n ∈ ns) (ha : n'.a = n.a) : n' ∈ setN ns n' :=
  List.mem_map.mpr ⟨n, hn, by simp [ha]⟩

theorem setN_mem_of {m : FNode} (hm : m ∈ ns) (ha : m.a ≠ n'.a) : m ∈ setN ns n' :=
  List.mem_map.mpr ⟨m, hm, by simp [ha]⟩

theorem setN_addrs (ha : n'.a = n.a) (hn : n ∈ ns) (hnd : (ns.map (·.a)).Nodup) :
    (setN ns n').map (·.a) = ns.map (·.a) := by
  obtain ⟨l1, l2, h1, h2, -, -⟩ := setN_split hnd hn ha
  rw [h2, h1]
  simp [ha]

/-- The entries after the replacement. -/
theorem entries_setN (hnd : (ns.map (·.a)).Nodup) (hn : n ∈ ns) (ha : n'.a = n.a) :
    entries (setN ns n') + n.vals.length = entries ns + n'.vals.length := by
  obtain ⟨l1, l2, h1, h2, -, -⟩ := setN_split hnd hn ha
  rw [h2, h1]
  simp only [entries, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  omega

/-- The blocks after the replacement: the new node's, and the others'. -/
theorem flatBlocks_setN_perm (hnd : (ns.map (·.a)).Nodup) (hn : n ∈ ns) (ha : n'.a = n.a) :
    ∃ rest, (flatBlocks ns).Perm (n.blocks ++ rest) ∧
      (flatBlocks (setN ns n')).Perm (n'.blocks ++ rest) ∧
      ∀ m ∈ ns, m.a ≠ n.a → ∀ b ∈ m.blocks, b ∈ rest := by
  obtain ⟨l1, l2, h1, h2, -, -⟩ := setN_split hnd hn ha
  refine ⟨flatBlocks l1 ++ flatBlocks l2, ?_, ?_, fun m hm hma b hb => ?_⟩
  rotate_left 2
  · rw [h1] at hm
    simp only [List.mem_append, List.mem_cons] at hm
    simp only [flatBlocks, List.mem_append, List.mem_flatMap]
    rcases hm with hm | rfl | hm
    · exact .inl ⟨m, hm, hb⟩
    · exact absurd rfl hma
    · exact .inr ⟨m, hm, hb⟩
  · rw [h1]
    simpa only [flatBlocks, List.flatMap_append, List.flatMap_cons, List.append_assoc] using
      perm_mid3 (l1.flatMap FNode.blocks) n.blocks (l2.flatMap FNode.blocks)
  · rw [h2]
    simpa only [flatBlocks, List.flatMap_append, List.flatMap_cons, List.append_assoc] using
      perm_mid3 (l1.flatMap FNode.blocks) n'.blocks (l2.flatMap FNode.blocks)

/-- The blocks after a replacement of the same blocks. -/
theorem flatBlocks_setN_eq (hnd : (ns.map (·.a)).Nodup) (hn : n ∈ ns) (ha : n'.a = n.a)
    (hb : n'.blocks = n.blocks) : flatBlocks (setN ns n') = flatBlocks ns := by
  obtain ⟨l1, l2, h1, h2, -, -⟩ := setN_split hnd hn ha
  rw [h2, h1]
  simp only [flatBlocks, List.flatMap_append, List.flatMap_cons, hb]

/-- **A replacement that keeps the links keeps `Links`.** -/
theorem links_setN {root : BitVec 64} {H : Nat} (hl : Links ns root H) (hn : n ∈ ns)
    (hs : SameLinks n n') : Links (setN ns n') root H := by
  obtain ⟨ha, hh, hp, hpi, he⟩ := hs
  -- the replaced nodes, as `ns`'s
  have back : ∀ m ∈ setN ns n', ∃ x ∈ ns, x.a = m.a ∧ x.h = m.h ∧ x.p = m.p ∧ x.pi = m.pi ∧
      x.edges = m.edges := by
    intro m hm
    rcases mem_setN hm with rfl | ⟨hm, -⟩
    · exact ⟨n, hn, ha.symm, hh.symm, hp.symm, hpi.symm, he.symm⟩
    · exact ⟨m, hm, rfl, rfl, rfl, rfl, rfl⟩
  have fwd : ∀ x ∈ ns, ∃ m ∈ setN ns n', m.a = x.a ∧ m.h = x.h ∧ m.p = x.p ∧ m.pi = x.pi ∧
      m.edges = x.edges := by
    intro x hx
    by_cases hxa : x.a = n'.a
    · have hxn : x = n := by
        have := hl.nodup
        exact List.inj_on_of_nodup_map this hx hn (hxa.trans ha)
      subst hxn
      exact ⟨n', setN_mem hn ha, ha, hh, hp, hpi, he⟩
    · exact ⟨x, setN_mem_of hx hxa, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨by rw [setN_addrs ha hn hl.nodup]; exact hl.nodup, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨x, hx, h1, h2, h3⟩ := hl.hroot
    obtain ⟨m, hm, e1, e2, e3, -, -⟩ := fwd x hx
    exact ⟨m, hm, e1.trans h1, e2.trans h2, e3.trans h3⟩
  · intro m hm
    obtain ⟨x, hx, e1, -⟩ := back m hm
    exact e1 ▸ hl.ne0 x hx
  · intro m hm hp0
    obtain ⟨x, hx, e1, -, e3, -⟩ := back m hm
    exact e1 ▸ hl.top x hx (e3.trans hp0)
  · intro m hm hp0
    obtain ⟨x, hx, e1, e2, e3, e4, -⟩ := back m hm
    obtain ⟨y, hy, hya, hyh, hye⟩ := hl.up x hx (e3 ▸ hp0)
    obtain ⟨z, hz, f1, f2, -, -, f5⟩ := fwd y hy
    exact ⟨z, hz, f1.trans (hya.trans e3), by rw [f2, hyh, e2], by rw [f5, ← e4, hye, e1]⟩
  · intro m hm j hj
    obtain ⟨x, hx, e1, e2, -, -, e5⟩ := back m hm
    obtain ⟨c, hc, hca, hcp, hcpi, hch⟩ := hl.down x hx j (by rw [e5]; exact hj)
    obtain ⟨z, hz, f1, f2, f3, f4, -⟩ := fwd c hc
    refine ⟨z, hz, ?_, by rw [f3, hcp, e1], by rw [f4, hcpi], by rw [f2, hch, e2]⟩
    rw [f1, hca]
    simp only [e5]

end

/-! ## An entry replaced -/

theorem vblocks_set (vals : List (Nat × Nat × Nat × Nat)) (i : Nat) (hi : i < vals.length)
    (v : Nat × Nat × Nat × Nat) :
    FNode.vblocks (vals.set i v) = FNode.vblocks (vals.take i) ++ vecBlock 2 v.2.1 v.2.2.1 ++
      FNode.vblocks (vals.drop (i + 1)) := by
  rw [List.set_eq_take_append_cons_drop]
  simp only [hi, ↓reduceIte]
  simp [FNode.vblocks, List.flatMap_append, List.append_assoc]

theorem vblocks_split (vals : List (Nat × Nat × Nat × Nat)) (i : Nat) (hi : i < vals.length) :
    FNode.vblocks vals = FNode.vblocks (vals.take i) ++ vecBlock 2 vals[i].2.1 vals[i].2.2.1 ++
      FNode.vblocks (vals.drop (i + 1)) := by
  conv => lhs; rw [← List.set_getElem_self hi]
  exact vblocks_set vals i hi _

/-- An entry replaced by one of the same buffer: the node's blocks unchanged. -/
theorem blocks_setVal_same (n : FNode) (i : Nat) (hi : i < n.vals.length) (v : Nat × Nat × Nat × Nat)
    (hv : v.2.1 = n.vals[i].2.1 ∧ v.2.2.1 = n.vals[i].2.2.1) : (n.setVal i v).blocks = n.blocks := by
  simp only [FNode.blocks, FNode.setVal, FNode.size]
  conv => rhs; rw [vblocks_split n.vals i hi]
  rw [vblocks_set _ i hi, hv.1, hv.2]
  rfl

/-- An entry replaced by one of another buffer: the node's blocks, the old buffer's for the new. -/
theorem blocks_setVal_perm (n : FNode) (i : Nat) (hi : i < n.vals.length)
    (v : Nat × Nat × Nat × Nat) :
    ∃ rest, n.blocks.Perm (vecBlock 2 n.vals[i].2.1 n.vals[i].2.2.1 ++ rest) ∧
      (n.setVal i v).blocks.Perm (vecBlock 2 v.2.1 v.2.2.1 ++ rest) := by
  refine ⟨(n.a, n.size) :: (FNode.vblocks (n.vals.take i) ++ FNode.vblocks (n.vals.drop (i + 1))),
    ?_, ?_⟩
  · simp only [FNode.blocks]
    rw [vblocks_split _ i hi]
    exact perm_cons_mid3 _ _ _ _
  · simp only [FNode.blocks, FNode.setVal, FNode.size]
    rw [vblocks_set _ i hi]
    exact perm_cons_mid3 _ _ _ _

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk
