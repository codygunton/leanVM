module

public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Live
public import ProverAsm.Bus.X64.LayoutTables.Clone.Tree

/-!
# `drop_glue::<Form>`: a tree's keys in entry order

`dying_next` hands out the tree's entries in order (`kvAt`); the drop frees the key of each. The
keys in entry order are `keyList` (the tree's entries are their monomials and coefficients,
`entries_keyList`). The `k`th entry's handle points at a node that holds the `k`th key (`kv_key`)
and that is still live after the step (`kv_live`). A tree's blocks are its nodes' and its keys'
buffers (`blocks_perm`).
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutTables.DropForm

open NativeRustcX64 ProverAsm.Statement.Commit LeanVM.Parameters
open ProverAsm.Bus.X64.LayoutTables
open ProverAsm.Bus.X64.LayoutOf.DyingNext (count pick kvAt climbed restBlocks pathBlocks nodeBlocks
  FrontAt path Step Step.blk kvAt_mk count_mk pick_lt pick_le lt_total_iff getD_count path_split
  pathBlocks_eq pathBlocks_subperm rest_perm restBlocks_mk nodeBlocks_mk size_ge nodup_of_apart
  restBlocks_pos PwApart entries_mk ShapeAt HeadAt shapeAt_mk)

/-! ## `weave` -/

theorem weave_map {α β : Type} (f : α → β) :
    ∀ (cs : List (List α)) (ks : List α), Node.weave (cs.map (·.map f)) (ks.map f) = (Node.weave cs ks).map f
  | c :: cs, k :: ks => by simp [Node.weave, weave_map f cs ks]
  | [], ks => by simp [Node.weave]
  | c :: cs, [] => by simp [Node.weave, List.map_flatten]

/-- `weave` puts the children's entries around the keys: a permutation of all of them. -/
theorem weave_perm {α : Type} : ∀ (cs : List (List α)) (ks : List α), (Node.weave cs ks).Perm (cs.flatten ++ ks)
  | c :: cs, k :: ks => by
    simp only [Node.weave, List.flatten_cons, List.append_assoc]
    refine List.Perm.append_left c ?_
    refine (List.Perm.cons k (weave_perm cs ks)).trans ?_
    exact List.perm_middle.symm
  | [], ks => by simp [Node.weave]
  | c :: cs, [] => by simp [Node.weave]

/-- **Entry `k` of a weave inside a child**: where `pick` puts it, before the child's key. -/
theorem weave_child {α : Type} : ∀ (cs : List (List α)) (ks : List α) (k : Nat),
    cs.length = ks.length + 1 →
    (pick (cs.map List.length) k).2 < (cs.getD (pick (cs.map List.length) k).1 []).length →
    (Node.weave cs ks)[k]? = (cs.getD (pick (cs.map List.length) k).1 [])[(pick (cs.map List.length) k).2]?
  | [c], [], k, _, h => by
    simp only [List.map_cons, List.map_nil, LayoutOf.DyingNext.pick_one] at h ⊢
    simp [Node.weave]
  | c :: c' :: cs, k0 :: ks, k, hl, h => by
    simp only [List.map_cons, LayoutOf.DyingNext.pick_cons_cons] at h ⊢
    simp only [Node.weave]
    by_cases hk : k ≤ c.length
    · simp only [hk, ↓reduceIte, List.getD_cons_zero] at h ⊢
      rw [List.getElem?_append_left h]
    · simp only [hk, ↓reduceIte, List.getD_cons_succ] at h ⊢
      have := weave_child (c' :: cs) ks (k - c.length - 1) (by simpa using hl) (by simpa using h)
      simp only [List.map_cons] at this
      rw [List.getElem?_append_right (by omega), show k - c.length = (k - c.length - 1) + 1 by omega,
        List.getElem?_cons_succ, this, Nat.add_sub_cancel]
  | [], _, _, hl, _ => by simp at hl
  | [_], _ :: _, _, hl, _ => by simp at hl
  | _ :: _ :: _, [], _, hl, _ => by simp at hl

/-- **Entry `k` of a weave at a key**: past the child `pick` names, the key after it. -/
theorem weave_key {α : Type} : ∀ (cs : List (List α)) (ks : List α) (k : Nat),
    cs.length = ks.length + 1 → (pick (cs.map List.length) k).1 + 1 < cs.length →
    (pick (cs.map List.length) k).2 = (cs.getD (pick (cs.map List.length) k).1 []).length →
    (Node.weave cs ks)[k]? = ks[(pick (cs.map List.length) k).1]?
  | [c], [], k, _, h, _ => by simp [LayoutOf.DyingNext.pick_one] at h
  | c :: c' :: cs, k0 :: ks, k, hl, h1, h2 => by
    simp only [List.map_cons, LayoutOf.DyingNext.pick_cons_cons] at h1 h2 ⊢
    simp only [Node.weave]
    by_cases hk : k ≤ c.length
    · simp only [hk, ↓reduceIte, List.getD_cons_zero] at h2 ⊢
      subst h2
      simp
    · simp only [hk, ↓reduceIte, List.getD_cons_succ, List.length_cons] at h1 h2 ⊢
      have := weave_key (c' :: cs) ks (k - c.length - 1) (by simpa using hl) (by simpa using h1)
        (by simpa using h2)
      simp only [List.map_cons] at this
      rw [List.getElem?_append_right (by omega), show k - c.length = (k - c.length - 1) + 1 by omega,
        List.getElem?_cons_succ, this, List.getElem?_cons_succ, Nat.add_sub_cancel]
  | [], _, _, hl, _, _ => by simp at hl
  | [_], _ :: _, _, hl, _, _ => by simp at hl
  | _ :: _ :: _, [], _, hl, _, _ => by simp at hl

/-! ## The keys in entry order -/

/-- **The tree's keys in entry order**: each its buffer, its monomial and its coefficient. -/
def keyList : Node → List (Buf × List Nat × E)
  | .mk _ keys edges => Node.weave (edges.attach.map fun ⟨c, _⟩ ↦ keyList c) keys

theorem keyList_mk (a : BitVec 64) (keys : List (Buf × List Nat × E)) (edges : List Node) :
    keyList (.mk a keys edges) = Node.weave (edges.map keyList) keys := by
  rw [keyList]
  congr 1
  simp

/-- The tree's entries are its keys' monomials and coefficients. -/
theorem entries_keyList : ∀ n : Node, n.entries = (keyList n).map (·.2)
  | .mk a keys edges => by
    rw [entries_mk, keyList_mk, ← weave_map]
    congr 1
    rw [List.map_map]
    exact List.map_congr_left fun c hc ↦ entries_keyList c
termination_by n => n
decreasing_by
  have := List.sizeOf_lt_of_mem hc
  simp only [Node.mk.sizeOf_spec]
  omega

theorem count_eq (n : Node) : count n = (keyList n).length := by
  unfold count; rw [entries_keyList, List.length_map]

/-- The blocks of the tree's keys, in entry order, from entry `k` on. -/
def keysFrom (n : Node) (k : Nat) : List (BitVec 64 × Nat) := ((keyList n).drop k).flatMap (·.1.block 8)

/-- The keys from `k` on: entry `k`'s, then those from `k + 1`. -/
theorem keysFrom_succ {n : Node} {k : Nat} {x : Buf × List Nat × E} (hx : (keyList n)[k]? = some x) :
    keysFrom n k = x.1.block 8 ++ keysFrom n (k + 1) := by
  unfold keysFrom
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hx
  rw [List.drop_eq_getElem_cons hk, List.flatMap_cons]

theorem keysFrom_count (n : Node) : keysFrom n (count n) = [] := by
  unfold keysFrom; rw [count_eq, List.drop_length]; rfl

/-- Children's blocks: their nodes', then their keys'. -/
theorem children_perm : ∀ es : List Node, (∀ c ∈ es, c.blocks.Perm (nodeBlocks c ++ keysFrom c 0)) →
    (es.map Node.blocks).flatten.Perm (es.flatMap nodeBlocks ++ es.flatMap fun c ↦ keysFrom c 0)
  | [], _ => by simp
  | c :: es, ih => by
    simp only [List.map_cons, List.flatten_cons, List.flatMap_cons, List.append_assoc]
    refine (List.Perm.append (ih c List.mem_cons_self)
      (children_perm es fun c hc ↦ ih c (List.mem_cons_of_mem _ hc))).trans ?_
    simp only [List.append_assoc]
    refine List.Perm.append_left _ ?_
    simp only [← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm

/-- **A tree's blocks are its nodes' and its keys' buffers.** -/
theorem blocks_perm : ∀ n : Node, n.blocks.Perm (nodeBlocks n ++ keysFrom n 0)
  | .mk a keys edges => by
    have hc := children_perm edges fun c hc ↦ blocks_perm c
    rw [Clone.blocks_mk, nodeBlocks_mk]
    unfold keysFrom at hc ⊢
    rw [List.drop_zero, keyList_mk]
    simp only [List.drop_zero] at hc
    simp only [List.cons_append, List.perm_cons]
    refine List.Perm.trans ?_ (List.Perm.append_left _
      (List.Perm.flatMap_right (fun x : Buf × List Nat × E ↦ x.1.block 8) (weave_perm _ _)).symm)
    have he : ∀ es : List Node, (es.map keyList).flatten.flatMap (fun x : Buf × List Nat × E ↦ x.1.block 8) =
        es.flatMap fun c ↦ (keyList c).flatMap fun x ↦ x.1.block 8 := by
      intro es; induction es with
      | nil => rfl
      | cons c es ih => simp [List.flatMap_append, ih]
    rw [List.flatMap_append, he]
    refine (List.Perm.append_left _ hc).trans ?_
    refine List.perm_append_comm.trans ?_
    simp only [List.append_assoc]
    exact List.Perm.refl _
termination_by n => n
decreasing_by
  have := List.sizeOf_lt_of_mem hc
  simp only [Node.mk.sizeOf_spec]
  omega

/-- **A tree's shape** from its bytes: its links. -/
theorem shapeAt_of_nodeAt {d : DataMem} : ∀ (n : Node) (h : Nat) (par : Option (BitVec 64 × Nat)),
    NodeAt d h par n → ShapeAt d h par n
  | .mk a keys edges, h, par, hn => by
    rw [NodeAt.eq_def] at hn
    dsimp only at hn
    obtain ⟨hk11, hlen, hpar, -, hleaf, hint⟩ := hn
    rw [shapeAt_mk]
    refine ⟨⟨hk11, hlen, hpar⟩, hleaf, fun hh => ⟨(hint hh).1, fun j hj => ⟨((hint hh).2 j hj).1,
      shapeAt_of_nodeAt edges[j] (h - 1) (some (a, j)) ((hint hh).2 j hj).2⟩⟩⟩
termination_by n => n
decreasing_by
  refine Nat.lt_of_lt_of_le (List.sizeOf_lt_of_mem (List.getElem_mem _)) ?_
  simp only [Node.mk.sizeOf_spec]
  omega

/-! ## The entry a step hands out -/

/-- **Entry `k`'s key**: the node of its handle holds it, at its index (below `11`). -/
theorem kv_key {d : DataMem} : ∀ (n : Node) (h k : Nat) (par : Option (BitVec 64 × Nat)),
    NodeAt d h par n → k < count n →
    (kvAt n h k).2.2 < 11 ∧ ∃ x, (keyList n)[k]? = some x ∧
      UsizesAt d (off (kvAt n h k).1 (8 + 24 * (kvAt n h k).2.2)) x.1 x.2.1
  | .mk a keys edges, h, k, par, hn, hk => by
    rw [NodeAt.eq_def] at hn
    dsimp only at hn
    obtain ⟨hk11, -, -, hkeys, hleaf, hint⟩ := hn
    by_cases he : edges = []
    · subst he
      rw [count_mk (.inl rfl)] at hk
      simp only [↓reduceIte] at hk
      have hkv : kvAt (.mk a keys []) h k = (a, h, k) := by rw [kvAt_mk]; simp
      rw [hkv, keyList_mk]
      refine ⟨show k < 11 by omega, keys[k], ?_, (hkeys k hk).1⟩
      simp [Node.weave, hk]
    · have hh : 0 < h := by
        rcases Nat.eq_zero_or_pos h with h0 | h0
        · exact absurd (hleaf h0) he
        · exact h0
      obtain ⟨hlen, hj⟩ := hint hh
      have hne : edges.map count ≠ [] := by simpa using he
      rw [count_mk (.inr hlen)] at hk
      simp only [he, ↓reduceIte] at hk
      have ht0 := (lt_total_iff hne k).mp (by rw [List.length_map]; omega)
      have hp0 := pick_lt hne k
      have hcs : (edges.map keyList).map List.length = edges.map count := by
        rw [List.map_map]; exact List.map_congr_left fun c _ ↦ (count_eq c).symm
      rcases hpk : pick (edges.map count) k with ⟨i, r⟩
      have hp : i < edges.length := by simpa only [hpk, List.length_map] using hp0
      have hgd : (edges.map keyList).getD i [] = keyList edges[i] := by simp [hp]
      rw [hpk, getD_count hp] at ht0
      by_cases hr : r < count edges[i]
      · have hkv : kvAt (.mk a keys edges) h k = kvAt edges[i] (h - 1) r := by
          rw [kvAt_mk]; simp only [hpk, hp, ↓reduceDIte, hr, ↓reduceIte]
        obtain ⟨h1, x, hx, h2⟩ := kv_key edges[i] (h - 1) r (some (a, i)) (hj i hp).2 hr
        refine ⟨by rw [hkv]; exact h1, x, ?_, by rw [hkv]; exact h2⟩
        rw [keyList_mk, weave_child _ _ _ (by simpa using hlen) (by rw [hcs, hpk, hgd, ← count_eq]; exact hr),
          hcs, hpk, hgd]
        exact hx
      · have hi1 : i + 1 < edges.length := by simpa using ht0.resolve_left hr
        have hrle := pick_le (cs := edges.map count) k (by rw [List.length_map, hpk]; exact hi1)
        simp only [hpk, List.getElem_map] at hrle
        have hreq : r = count edges[i] := by omega
        have hkv : kvAt (.mk a keys edges) h k = (a, h, i) := by
          rw [kvAt_mk]; simp only [hpk, hp, ↓reduceDIte, hr, ↓reduceIte]
        have hik : i < keys.length := by omega
        rw [hkv]
        refine ⟨show i < 11 by omega, keys[i], ?_, (hkeys i hik).1⟩
        rw [keyList_mk, weave_key _ _ _ (by simpa using hlen) (by rw [hcs, hpk]; simpa using hi1)
          (by rw [hcs, hpk, hgd, ← count_eq]; exact hreq), hcs, hpk]
        simp [hik]
termination_by n => n
decreasing_by
  refine Nat.lt_of_lt_of_le (List.sizeOf_lt_of_mem (List.getElem_mem _)) ?_
  simp only [Node.mk.sizeOf_spec]
  omega

/-- A subtree's nodes are at least a leaf's 544 bytes. -/
theorem nodeBlocks_ge : ∀ (c : Node), ∀ b ∈ nodeBlocks c, 544 ≤ b.2
  | .mk a keys edges, b, hb => by
    rw [nodeBlocks_mk] at hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact size_ge edges
    · obtain ⟨c, hc, hb⟩ := List.mem_flatMap.mp hb
      exact nodeBlocks_ge c b hb
termination_by c => c
decreasing_by
  have := List.sizeOf_lt_of_mem hc
  simp only [Node.mk.sizeOf_spec]
  omega

/-- The live nodes are at least a leaf's 544 bytes. -/
theorem restBlocks_ge : ∀ (c : Node) (k : Nat), ∀ b ∈ restBlocks c k, 544 ≤ b.2
  | .mk a keys edges, k, b, hb => by
    rw [restBlocks_mk] at hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact size_ge edges
    · split at hb
      · rcases List.mem_append.mp hb with hb | hb
        · exact restBlocks_ge _ _ b hb
        · obtain ⟨c, hc, hb⟩ := List.mem_flatMap.mp hb
          exact nodeBlocks_ge c b hb
      · cases hb
termination_by c => c
decreasing_by
  refine Nat.lt_of_lt_of_le (List.sizeOf_lt_of_mem (List.getElem_mem _)) ?_
  simp only [Node.mk.sizeOf_spec]
  omega

/-- **The node of entry `k`'s handle is live after the step**: a block of at least 544 bytes among
the nodes live after `k + 1` entries. -/
theorem kv_live {d : DataMem} {n : Node} {h k : Nat} (hF : FrontAt d h none n k) (hk : k < count n)
    (hpw : PwApart (restBlocks n k)) :
    ∃ sz, ((kvAt n h k).1, sz) ∈ restBlocks n (k + 1) ∧ 544 ≤ sz := by
  obtain ⟨pre, s, post, hpath, -, -, hkv, hcl, -⟩ := path_split n h k none hF hk
  have hnd : (restBlocks n k).Nodup := nodup_of_apart hpw (restBlocks_pos n k)
  have hpnd : (pathBlocks n k).Nodup := by
    obtain ⟨l, hperm, hsub⟩ := pathBlocks_subperm n k
    exact hperm.nodup_iff.mp (hnd.sublist hsub)
  have hpb : pathBlocks n k = pre.map Step.blk ++ s.blk :: post.map Step.blk := by
    rw [pathBlocks_eq, hpath]; simp
  have hsr : s.blk ∈ restBlocks n k :=
    (pathBlocks_subperm n k).subset (by rw [hpb]; simp)
  have hncl : s.blk ∉ climbed n k := by
    rw [hcl]
    rw [hpb] at hpnd
    exact fun h ↦ (List.nodup_append.mp hpnd).2.2 _ h _ List.mem_cons_self rfl
  have hin : s.blk ∈ restBlocks n (k + 1) := by
    rcases List.mem_append.mp ((rest_perm n h k none hF hk).subset hsr) with h | h
    · exact absurd h hncl
    · exact h
  refine ⟨s.size, ?_, restBlocks_ge n (k + 1) _ hin⟩
  rw [hkv]
  exact hin

end ProverAsm.Bus.X64.LayoutTables.DropForm

end
