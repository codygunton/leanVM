module

public import ProverX64V3Clmul.Shim.ProgramNew.Iface

/-!
# A block's map, node by node

While the blocks loop inserts a word, the map is not a tree for a while: a split node's right half
is detached, the climb has not yet put it in its parent. So the loop's invariant states the map node
by node (`FNode`): each node's memory (`FNode.At`) and the links between the nodes (`Links`), every
child's `parent` and `parent_idx` naming the edge that holds it. At the block's end (`coll`), the
nodes are the tree `TreeAt` asks for (`treeAt_of_flat`), its count the nodes' entries, its blocks a
permutation of the nodes' blocks.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Model.End

set_option Elab.async false

@[expose] public section

/-- **A node of the map**: its address, its height, its `parent` (`0` at the root) and
`parent_idx`, its entries (the key, its `Vec<u16>`'s capacity, buffer and length) and its
children's addresses. -/
structure FNode where
  a : BitVec 64
  h : Nat
  p : BitVec 64
  pi : Nat
  vals : List (Nat × Nat × Nat × Nat)
  edges : List (BitVec 64)

namespace FNode

/-- The node's bytes: a leaf's 368, an internal node's 464. -/
def size (n : FNode) : Nat := if n.h = 0 then 368 else 464

/-- The entries' blocks: each `Vec<u16>`'s buffer. -/
def vblocks (vals : List (Nat × Nat × Nat × Nat)) : List HeapBlock :=
  vals.flatMap fun v ↦ vecBlock 2 v.2.1 v.2.2.1

/-- The node's blocks: its own, then its entries'. -/
def blocks (n : FNode) : List HeapBlock := (n.a, n.size) :: vblocks n.vals

/-- The entries at `a`, as `PShape` lays them out: key `i` at `8 + 8 i`, its `Vec<u16>` at
`96 + 24 i`, within its capacity, below `2^63`. -/
def ValsAt (d : DataMem) (a : BitVec 64) (vals : List (Nat × Nat × Nat × Nat)) : Prop :=
  ∀ i (hi : i < vals.length), UsizeAt d (off a (8 + 8 * i)) vals[i].1 ∧
    UsizeAt d (off a (96 + 24 * i)) vals[i].2.1 ∧
    UsizeAt d (off a (104 + 24 * i)) vals[i].2.2.1 ∧
    UsizeAt d (off a (112 + 24 * i)) vals[i].2.2.2 ∧
    vals[i].2.2.2 ≤ vals[i].2.1 ∧ vals[i].2.1 < 2 ^ 63

/-- The children's addresses at `a`: edge `j` at `368 + 8 j`. -/
def EdgesAt (d : DataMem) (a : BitVec 64) (edges : List (BitVec 64)) : Prop :=
  ∀ j (hj : j < edges.length), UsizeAt d (off a (368 + 8 * j)) edges[j].toNat

/-- **The node's memory**: at most eleven entries, `len`, `parent`, below the root `parent_idx`,
the entries; no child at height `0`, else one more child than entries, each at its edge. -/
def At (d : DataMem) (n : FNode) : Prop :=
  n.vals.length ≤ 11 ∧ WordAt d (off n.a 362) 2 n.vals.length ∧ UsizeAt d n.a n.p.toNat ∧
    (n.p ≠ 0 → WordAt d (off n.a 360) 2 n.pi) ∧ ValsAt d n.a n.vals ∧
    (n.h = 0 → n.edges = []) ∧ (0 < n.h → n.edges.length = n.vals.length + 1 ∧ EdgesAt d n.a n.edges)

end FNode

/-- **The nodes' links**, `root` the root of height `H`: the addresses distinct and not `0`; the
root's `parent` `0`, no other's; each other node at its parent's edge `parent_idx`, one lower; each
edge a node whose `parent` and `parent_idx` name it, one lower. -/
structure Links (ns : List FNode) (root : BitVec 64) (H : Nat) : Prop where
  nodup : (ns.map (·.a)).Nodup
  hroot : ∃ r ∈ ns, r.a = root ∧ r.h = H ∧ r.p = 0
  ne0 : ∀ n ∈ ns, n.a ≠ 0
  top : ∀ n ∈ ns, n.p = 0 → n.a = root
  up : ∀ n ∈ ns, n.p ≠ 0 → ∃ m ∈ ns, m.a = n.p ∧ m.h = n.h + 1 ∧ m.edges[n.pi]? = some n.a
  down : ∀ m ∈ ns, ∀ j (hj : j < m.edges.length), ∃ c ∈ ns, c.a = m.edges[j] ∧ c.p = m.a ∧
    c.pi = j ∧ c.h + 1 = m.h

/-- The nodes' entries. -/
def entries (ns : List FNode) : Nat := (ns.map (·.vals.length)).sum

/-- The nodes' blocks. -/
def flatBlocks (ns : List FNode) : List HeapBlock := ns.flatMap FNode.blocks

/-! ## The tree of the nodes -/

/-- The node at `a`. -/
def findN (ns : List FNode) (a : BitVec 64) : Option FNode := ns.find? (·.a == a)

/-- The subtree at `a`, `k` levels deep. -/
def build (ns : List FNode) : Nat → BitVec 64 → PNode
  | 0, a => .mk a (((findN ns a).map (·.vals)).getD []) []
  | k + 1, a => .mk a (((findN ns a).map (·.vals)).getD [])
      ((((findN ns a).map (·.edges)).getD []).map (build ns k))

/-- The subtree's nodes, `k` levels deep, in preorder. -/
def pre (ns : List FNode) : Nat → BitVec 64 → List FNode
  | 0, a => (findN ns a).toList
  | k + 1, a => (findN ns a).toList ++
      (((findN ns a).map (·.edges)).getD []).flatMap (pre ns k)

/-- `t` steps up the `parent` links from `x`. -/
def ancN (ns : List FNode) : Nat → FNode → Option FNode
  | 0, x => some x
  | t + 1, x => (ancN ns t x).bind fun y ↦ findN ns y.p

section
variable {ns : List FNode} {root : BitVec 64} {H : Nat} {d : DataMem}

theorem findN_of_mem (hnd : (ns.map (·.a)).Nodup) {n : FNode} (hn : n ∈ ns) :
    findN ns n.a = some n := by
  induction ns with
  | nil => cases hn
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    unfold findN
    rw [List.find?_cons]
    rcases List.mem_cons.mp hn with rfl | hn
    · simp
    · have hne : x.a ≠ n.a := fun h => hnd.1 n hn h.symm
      rw [beq_false_of_ne hne]
      exact ih hnd.2 hn

theorem mem_of_findN {a : BitVec 64} {n : FNode} (h : findN ns a = some n) : n ∈ ns ∧ n.a = a := by
  unfold findN at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem build_addr (k : Nat) (a : BitVec 64) : (build ns k a).addr = a := by
  cases k <;> rfl

theorem pShape_unfold (h : Nat) (par : Option (BitVec 64 × Nat)) (a : BitVec 64)
    (vals : List (Nat × Nat × Nat × Nat)) (edges : List PNode) :
    PShape d h par (.mk a vals edges) ↔
      vals.length ≤ 11 ∧ WordAt d (off a 362) 2 vals.length ∧
      (match par with
        | none => UsizeAt d a 0
        | some (p, j) => UsizeAt d a p.toNat ∧ WordAt d (off a 360) 2 j) ∧
      (∀ i (hi : i < vals.length), UsizeAt d (off a (8 + 8 * i)) vals[i].1 ∧
        UsizeAt d (off a (96 + 24 * i)) vals[i].2.1 ∧
        UsizeAt d (off a (104 + 24 * i)) vals[i].2.2.1 ∧
        UsizeAt d (off a (112 + 24 * i)) vals[i].2.2.2 ∧
        vals[i].2.2.2 ≤ vals[i].2.1 ∧ vals[i].2.1 < 2 ^ 63) ∧
      (h = 0 → edges = []) ∧
      (0 < h → edges.length = vals.length + 1 ∧
        ∀ j (hj : j < edges.length), UsizeAt d (off a (368 + 8 * j)) edges[j].addr.toNat ∧
          PShape d (h - 1) (some (a, j)) edges[j]) := by
  rw [PShape.eq_def]
  exact Iff.rfl

/-- The parent `PShape` names for a node. -/
def parOf (n : FNode) : Option (BitVec 64 × Nat) := if n.p = 0 then none else some (n.p, n.pi)

theorem par_ok {m : FNode} (hpar : UsizeAt d m.a m.p.toNat)
    (hpi : m.p ≠ 0 → WordAt d (off m.a 360) 2 m.pi) :
    match parOf m with
    | none => UsizeAt d m.a 0
    | some (p, j) => UsizeAt d m.a p.toNat ∧ WordAt d (off m.a 360) 2 j := by
  unfold parOf
  by_cases hp : m.p = 0
  · simp only [hp, ↓reduceIte]
    rw [hp] at hpar
    simpa using hpar
  · simp only [hp, ↓reduceIte]
    exact ⟨hpar, hpi hp⟩

/-- **Each node's subtree has `PShape`'s shape**, at its height. -/
theorem shape_build (hl : Links ns root H) (hat : ∀ n ∈ ns, n.At d) :
    ∀ k, ∀ m ∈ ns, m.h = k → PShape d k (parOf m) (build ns k m.a) := by
  intro k
  induction k with
  | zero =>
    intro m hm hk
    obtain ⟨h11, hlen, hpar, hpi, hvals, h0, -⟩ := hat m hm
    rw [build, findN_of_mem hl.nodup hm]
    simp only [Option.map_some, Option.getD_some]
    rw [pShape_unfold]
    exact ⟨h11, hlen, par_ok hpar hpi, hvals, fun _ => rfl, fun h => absurd h (Nat.lt_irrefl 0)⟩
  | succ k ih =>
    intro m hm hk
    obtain ⟨h11, hlen, hpar, hpi, hvals, -, hint⟩ := hat m hm
    obtain ⟨hel, hedges⟩ := hint (by omega)
    rw [build, findN_of_mem hl.nodup hm]
    simp only [Option.map_some, Option.getD_some]
    rw [pShape_unfold]
    refine ⟨h11, hlen, par_ok hpar hpi, hvals, fun h => absurd h (Nat.succ_ne_zero k), fun _ => ?_⟩
    · refine ⟨by rw [List.length_map, hel], fun j hj => ?_⟩
      have hj' : j < m.edges.length := by simpa using hj
      obtain ⟨c, hc, hca, hcp, hcpi, hch⟩ := hl.down m hm j hj'
      simp only [List.getElem_map, build_addr, Nat.add_sub_cancel]
      refine ⟨hedges j hj', ?_⟩
      have hp0 : c.p ≠ 0 := by rw [hcp]; exact hl.ne0 m hm
      have := ih c hc (by omega)
      rw [hca] at this
      unfold parOf at this
      simp only [hcp, hcpi, hl.ne0 m hm, ↓reduceIte] at this
      exact this

/-! ## The tree's count and blocks -/

theorem pNode_count_mk (a : BitVec 64) (vals : List (Nat × Nat × Nat × Nat)) (es : List PNode) :
    (PNode.mk a vals es).count = vals.length + (es.map PNode.count).sum := by
  have h : (es.attach.map fun x ↦ x.1.count) = es.map PNode.count := by
    show es.attach.map (PNode.count ∘ Subtype.val) = _
    rw [← List.map_map, List.attach_map_subtype_val]
  rw [PNode.count]
  exact congrArg _ (congrArg _ h)

theorem pNode_blocks_mk (a : BitVec 64) (vals : List (Nat × Nat × Nat × Nat)) (es : List PNode) :
    (PNode.mk a vals es).blocks = (a, if es.isEmpty then 368 else 464) ::
      (vals.flatMap fun v ↦ vecBlock 2 v.2.1 v.2.2.1) ++ (es.map PNode.blocks).flatten := by
  have h : (es.attach.map fun x ↦ x.1.blocks) = es.map PNode.blocks := by
    show es.attach.map (PNode.blocks ∘ Subtype.val) = _
    rw [← List.map_map, List.attach_map_subtype_val]
  rw [PNode.blocks, h]

theorem entries_flatMap {α : Type} (l : List α) (f : α → List FNode) :
    entries (l.flatMap f) = (l.map fun x ↦ entries (f x)).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.map_cons, List.sum_cons, ← ih]
    unfold entries
    rw [List.map_append, List.sum_append]

theorem flatBlocks_flatMap {α : Type} (l : List α) (f : α → List FNode) :
    flatBlocks (l.flatMap f) = (l.map fun x ↦ flatBlocks (f x)).flatten := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.map_cons, List.flatten_cons, ← ih]
    unfold flatBlocks
    rw [List.flatMap_append]

/-- A child of a node: an edge's node, one lower, its links naming the edge. -/
theorem child_of_mem (hl : Links ns root H) {m : FNode} (hm : m ∈ ns) {e : BitVec 64}
    (he : e ∈ m.edges) : ∃ c ∈ ns, c.a = e ∧ c.p = m.a ∧ c.h + 1 = m.h := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
  obtain ⟨c, hc, hca, hcp, -, hch⟩ := hl.down m hm j hj
  exact ⟨c, hc, hca, hcp, hch⟩

theorem count_build (hl : Links ns root H) :
    ∀ k, ∀ m ∈ ns, m.h = k → (build ns k m.a).count = entries (pre ns k m.a) := by
  intro k
  induction k with
  | zero =>
    intro m hm _
    simp only [build, pre, findN_of_mem hl.nodup hm, Option.map_some, Option.getD_some,
      pNode_count_mk, List.map_nil, List.sum_nil, Option.toList_some, entries, List.map_cons,
      List.sum_cons]
  | succ k ih =>
    intro m hm hk
    simp only [build, pre, findN_of_mem hl.nodup hm, Option.map_some, Option.getD_some,
      pNode_count_mk, Option.toList_some]
    rw [show entries ([m] ++ m.edges.flatMap (pre ns k)) =
      m.vals.length + entries (m.edges.flatMap (pre ns k)) by
        simp [entries], entries_flatMap, List.map_map]
    congr 2
    apply List.map_congr_left
    intro e he
    obtain ⟨c, hc, rfl, -, hch⟩ := child_of_mem hl hm he
    exact ih c hc (by omega)

theorem blocks_build (hl : Links ns root H) (hat : ∀ n ∈ ns, n.At d) :
    ∀ k, ∀ m ∈ ns, m.h = k → (build ns k m.a).blocks = flatBlocks (pre ns k m.a) := by
  intro k
  induction k with
  | zero =>
    intro m hm hk
    simp only [build, pre, findN_of_mem hl.nodup hm, Option.map_some, Option.getD_some,
      pNode_blocks_mk, List.map_nil, List.flatten_nil, List.append_nil, Option.toList_some,
      flatBlocks, List.flatMap_cons, List.flatMap_nil, FNode.blocks, FNode.size, hk,
      List.isEmpty_nil, ↓reduceIte, FNode.vblocks]
  | succ k ih =>
    intro m hm hk
    obtain ⟨-, -, -, -, -, -, hint⟩ := hat m hm
    obtain ⟨hel, -⟩ := hint (by omega)
    have hne : (m.edges.map (build ns k)).isEmpty = false := by
      rw [List.isEmpty_eq_false_iff_exists_mem]
      obtain ⟨e, he⟩ := List.exists_mem_of_length_pos (l := m.edges) (by omega)
      exact ⟨_, List.mem_map_of_mem he⟩
    simp only [build, pre, findN_of_mem hl.nodup hm, Option.map_some, Option.getD_some,
      pNode_blocks_mk, hne, Bool.false_eq_true, ↓reduceIte, Option.toList_some]
    rw [show flatBlocks ([m] ++ m.edges.flatMap (pre ns k)) =
      m.blocks ++ flatBlocks (m.edges.flatMap (pre ns k)) by
        simp [flatBlocks], flatBlocks_flatMap, List.map_map]
    simp only [FNode.blocks, FNode.size, hk, Nat.add_one_ne_zero, ↓reduceIte, FNode.vblocks,
      List.cons_append]
    congr 2
    refine congrArg _ (List.map_congr_left fun e he => ?_)
    obtain ⟨c, hc, rfl, -, hch⟩ := child_of_mem hl hm he
    exact ih c hc (by omega)

theorem pre_sub {k : Nat} {a : BitVec 64} {x : FNode} (hx : x ∈ pre ns k a) : x ∈ ns := by
  induction k generalizing a with
  | zero =>
    simp only [pre] at hx
    cases h : findN ns a with
    | none => rw [h] at hx; cases hx
    | some n => rw [h] at hx; simp at hx; subst hx; exact (mem_of_findN h).1
  | succ k ih =>
    simp only [pre, List.mem_append, List.mem_flatMap] at hx
    rcases hx with hx | ⟨e, -, hx⟩
    · cases h : findN ns a with
      | none => rw [h] at hx; cases hx
      | some n => rw [h] at hx; simp at hx; subst hx; exact (mem_of_findN h).1
    · exact ih hx

theorem pre_anc (hl : Links ns root H) :
    ∀ k, ∀ m ∈ ns, m.h = k → ∀ x ∈ pre ns k m.a, x.h ≤ k ∧ ancN ns (k - x.h) x = some m := by
  intro k
  induction k with
  | zero =>
    intro m hm hk x hx
    simp only [pre, findN_of_mem hl.nodup hm, Option.toList_some, List.mem_singleton] at hx
    subst hx
    exact ⟨by omega, by rw [hk]; rfl⟩
  | succ k ih =>
    intro m hm hk x hx
    simp only [pre, findN_of_mem hl.nodup hm, Option.toList_some, Option.map_some,
      Option.getD_some, List.mem_append, List.mem_singleton, List.mem_flatMap] at hx
    rcases hx with rfl | ⟨e, he, hx⟩
    · exact ⟨by omega, by rw [hk, Nat.sub_self]; rfl⟩
    · obtain ⟨c, hc, rfl, hcp, hch⟩ := child_of_mem hl hm he
      obtain ⟨hxh, hanc⟩ := ih c hc (by omega) x hx
      refine ⟨by omega, ?_⟩
      rw [show k + 1 - x.h = (k - x.h) + 1 by omega, ancN, hanc]
      show findN ns c.p = some m
      rw [hcp]
      exact findN_of_mem hl.nodup hm

theorem pre_nodup (hl : Links ns root H) :
    ∀ k, ∀ m ∈ ns, m.h = k → (pre ns k m.a).Nodup := by
  intro k
  induction k with
  | zero =>
    intro m hm _
    simp [pre, findN_of_mem hl.nodup hm]
  | succ k ih =>
    intro m hm hk
    simp only [pre, findN_of_mem hl.nodup hm, Option.toList_some, Option.map_some,
      Option.getD_some, List.singleton_append]
    refine List.nodup_cons.mpr ⟨fun hmem => ?_, List.nodup_flatMap.mpr ⟨fun e he => ?_, ?_⟩⟩
    · obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hmem
      obtain ⟨c, hc, rfl, -, hch⟩ := child_of_mem hl hm he
      have := (pre_anc hl k c hc (by omega) m hx).1
      omega
    · obtain ⟨c, hc, rfl, -, hch⟩ := child_of_mem hl hm he
      exact ih c hc (by omega)
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij x hxi hxj
      obtain ⟨ci, hci, hcia, hcip, hcipi, hcih⟩ := hl.down m hm i hi
      obtain ⟨cj, hcj, hcja, hcjp, hcjpi, hcjh⟩ := hl.down m hm j hj
      rw [← hcia] at hxi
      rw [← hcja] at hxj
      have h1 := (pre_anc hl k ci hci (by omega) x hxi).2
      have h2 := (pre_anc hl k cj hcj (by omega) x hxj).2
      rw [h1] at h2
      cases h2
      omega

theorem pre_mono (hl : Links ns root H) :
    ∀ k, ∀ m ∈ ns, m.h = k → ∀ x ∈ pre ns k m.a, ∀ y ∈ pre ns x.h x.a, y ∈ pre ns k m.a := by
  intro k
  induction k with
  | zero =>
    intro m hm hk x hx y hy
    simp only [pre, findN_of_mem hl.nodup hm, Option.toList_some, List.mem_singleton] at hx
    subst hx
    rwa [hk] at hy
  | succ k ih =>
    intro m hm hk x hx y hy
    have hx' := hx
    simp only [pre, findN_of_mem hl.nodup hm, Option.toList_some, Option.map_some,
      Option.getD_some, List.mem_append, List.mem_singleton, List.mem_flatMap] at hx
    rcases hx with rfl | ⟨e, he, hx⟩
    · rwa [hk] at hy
    · obtain ⟨c, hc, rfl, -, hch⟩ := child_of_mem hl hm he
      have := ih c hc (by omega) x hx y hy
      simp only [pre, findN_of_mem hl.nodup hm, Option.toList_some, Option.map_some,
        Option.getD_some, List.mem_append, List.mem_singleton, List.mem_flatMap]
      exact .inr ⟨c.a, he, this⟩

/-- The largest height. -/
def maxH (ns : List FNode) : Nat := ns.foldr (fun n acc ↦ max n.h acc) 0

theorem le_maxH {n : FNode} (hn : n ∈ ns) : n.h ≤ maxH ns := by
  induction ns with
  | nil => cases hn
  | cons x xs ih =>
    simp only [maxH, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.mp hn with rfl | hn
    · exact Nat.le_max_left _ _
    · exact (ih hn).trans (Nat.le_max_right _ _)

theorem mem_pre_root (hl : Links ns root H) : ∀ n ∈ ns, n ∈ pre ns H root := by
  obtain ⟨r, hr, hra, hrh, -⟩ := hl.hroot
  suffices h : ∀ t, ∀ n ∈ ns, maxH ns - n.h = t → n ∈ pre ns H root from
    fun n hn => h _ n hn rfl
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro n hn ht
    by_cases hp : n.p = 0
    · have hna := hl.top n hn hp
      have : n = r := by
        have h1 := findN_of_mem hl.nodup hn
        have h2 := findN_of_mem hl.nodup hr
        rw [hna, ← hra, h2] at h1
        exact (Option.some.inj h1).symm
      subst this
      have := (pre_anc hl _ n hn rfl)
      rw [← hra, ← hrh]
      cases hk : n.h with
      | zero => simp [pre, findN_of_mem hl.nodup hn]
      | succ k => simp [pre, findN_of_mem hl.nodup hn]
    · obtain ⟨m, hm, hma, hmh, hme⟩ := hl.up n hn hp
      have hmle := le_maxH hm
      have hmin := ih (maxH ns - m.h) (by omega) m hm rfl
      have key := pre_mono hl H r hr hrh m (by rw [hra]; exact hmin)
      suffices hn' : n ∈ pre ns m.h m.a by
        have := key n hn'
        rwa [hra] at this
      rw [hmh]
      simp only [pre, findN_of_mem hl.nodup hm, Option.toList_some, Option.map_some,
        Option.getD_some, List.mem_append, List.mem_singleton, List.mem_flatMap]
      refine .inr ⟨n.a, List.mem_of_getElem? hme, ?_⟩
      cases hk : n.h with
      | zero => simp [pre, findN_of_mem hl.nodup hn]
      | succ k => simp [pre, findN_of_mem hl.nodup hn]

/-- **The nodes are a tree** of root `root`, height `H`: of `PShape`'s shape, its count their
entries, its blocks a permutation of theirs. -/
theorem treeAt_of_flat (hl : Links ns root H) (hat : ∀ n ∈ ns, n.At d) :
    ∃ t : PNode, t.addr = root ∧ PShape d H none t ∧ t.count = entries ns ∧
      t.blocks.Perm (flatBlocks ns) := by
  obtain ⟨r, hr, hra, hrh, hrp⟩ := hl.hroot
  have hperm : (pre ns H root).Perm ns := by
    rw [← hra]
    refine (List.perm_ext_iff_of_nodup (pre_nodup hl H r hr hrh) (List.Nodup.of_map _ hl.nodup)).mpr
      fun x => ⟨pre_sub, fun hx => ?_⟩
    rw [hra]; exact mem_pre_root hl x hx
  refine ⟨build ns H root, build_addr _ _, ?_, ?_, ?_⟩
  · have := shape_build hl hat H r hr hrh
    simp only [parOf, hrp, ↓reduceIte, hra] at this
    exact this
  · rw [← hra, count_build hl H r hr hrh, hra]
    exact (hperm.map _).sum_eq
  · rw [← hra, blocks_build hl hat H r hr hrh, hra]
    exact hperm.flatMap_right _

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk
