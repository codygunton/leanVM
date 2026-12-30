module

public import ProverAsm.Bus.X64.BTree.Tree
public import ProverAsm.Runtime.Bytes
public import ProverAsm.Bus.X64.LayoutTables.Kit

/-!
# A `BTreeMap`'s front: the live blocks in memory

The tree's links are read in the entry's memory; at the return the live shape must hold in the
memory then, which agrees with the entry's on the live blocks (`Agree`): `shapeAt_congr`,
`frontAt_congr`. The live blocks are pairwise apart, so no two are equal and no two nodes share an
address (`nodup_of_apart`, `fst_inj`), and there are at most `2^64` of them (`length_le`); the
path's blocks are among them (`pathBlocks_subperm`). The blocks not freed are as at the entry
(`Keep`); a block's bytes are in its range (`inRange_off`, `inRange_nat`).
-/

@[expose] public section

namespace ProverAsm.Bus.X64.BTree

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Statement.Commit ProverAsm.Bus.X64.LayoutTables
open BNode
open ProverAsm.Bus.X64.LayoutOf.DyingNext (pick pick_lt)

/-! ## Blocks and ranges -/

/-- The blocks of `bs` not freed (`F`) are as at the entry. -/
def Keep (m0 : MachineData) (bs F : List (BitVec 64 × Nat)) (d : MachineData) : Prop :=
  ∀ b ∈ bs, b ∉ F → ∀ i < b.2, d.dmem.get? (b.1 + BitVec.ofNat 64 i) = m0.dmem.get? (b.1 + BitVec.ofNat 64 i)

/-- An address in a range that does not wrap. -/
theorem inRange_nat {b a : BitVec 64} {n : Nat} (hnw : NoWrap b n) (h : InRange b n a) :
    b.toNat ≤ a.toNat ∧ a.toNat < b.toNat + n :=
  (inRange_iff hnw).mp h

/-- A block's byte is in the block. -/
theorem inRange_off {b : BitVec 64} {n i : Nat} (hi : i < n) (hn : n < 2 ^ 64) :
    InRange b n (b + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [LayoutTables.add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]
  exact hi

/-- Two different blocks of a list of pairwise apart blocks are apart. -/
theorem apart_of_mem {l : List (BitVec 64 × Nat)} (h : l.Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2)
    {x y : BitVec 64 × Nat} (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) : Apart x.1 x.2 y.1 y.2 := by
  induction l with
  | nil => cases hx
  | cons z t ih =>
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · exact absurd rfl hne
    · exact h.1 y hy'
    · have := h.1 x hx'; unfold Apart at this ⊢; omega
    · exact ih h.2 hx' hy'

/-! ## Agreeing memory -/

/-- `d'` agrees with `d` on the blocks `bs`. -/
def Agree (bs : List (BitVec 64 × Nat)) (d d' : DataMem) : Prop :=
  ∀ b ∈ bs, ∀ i < b.2, d'.get? (b.1 + BitVec.ofNat 64 i) = d.get? (b.1 + BitVec.ofNat 64 i)

variable {T : Type} [SizeOf T] [BNode T] {G : NodeGeom} {d d' : DataMem}

/-- **A node's links** in memory that agrees on a leaf's bytes. -/
theorem headAt_congr {par : Option (BitVec 64 × Nat)} {a : BitVec 64} {len : Nat}
    (h : HeadAt G d par a len)
    (hag : ∀ i < G.leafSize, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    HeadAt G d' par a len := by
  obtain ⟨hl, hw, hp⟩ := h
  have hoff : ∀ o n, o + n ≤ G.leafSize → ∀ i < n,
      d'.get? (off a o + BitVec.ofNat 64 i) = d.get? (off a o + BitVec.ofNat 64 i) :=
    fun o n hon i hi => by rw [off, addr_add]; exact hag _ (by omega)
  refine ⟨hl, ProverAsm.Runtime.WordAt.of_agree hw (hoff _ 2 G.len_le), ?_⟩
  cases par with
  | none => exact UsizeAt.of_eq hp (hoff _ 8 G.parent_le)
  | some q =>
    exact ⟨UsizeAt.of_eq hp.1 (hoff _ 8 G.parent_le),
      ProverAsm.Runtime.WordAt.of_agree hp.2 (hoff _ 2 G.parentIdx_le)⟩

/-- An edge's word of an internal node with at most eleven keys. -/
theorem edge_congr {t : T} (hk : len t ≤ 11) (hlen : (edges t).length = len t + 1)
    (hag : ∀ i < size G t,
      d'.get? (addr t + BitVec.ofNat 64 i) = d.get? (addr t + BitVec.ofNat 64 i))
    {j : Nat} (hj : j < (edges t).length) {v : Nat}
    (h : UsizeAt d (off (addr t) (G.edges + 8 * j)) v) :
    UsizeAt d' (off (addr t) (G.edges + 8 * j)) v := by
  have hz : size G t = G.internalSize :=
    size_internal (List.ne_nil_of_length_pos (show 0 < (edges t).length by omega))
  have := G.edges_le
  exact UsizeAt.of_eq h fun i hi => by rw [off, addr_add]; exact hag _ (by omega)

/-- **A subtree's shape** in memory that agrees on its nodes. -/
theorem shapeAt_congr (c : T) {h : Nat} {par : Option (BitVec 64 × Nat)}
    (hS : ShapeAt G d h par c) (hag : Agree (nodeBlocks G c) d d') : ShapeAt G d' h par c := by
  rw [shapeAt_unfold] at hS ⊢
  rw [nodeBlocks_unfold] at hag
  have h0 : ∀ i < size G c,
      d'.get? (addr c + BitVec.ofNat 64 i) = d.get? (addr c + BitVec.ofNat 64 i) :=
    hag _ List.mem_cons_self
  have hs := size_ge (G := G) c
  refine ⟨headAt_congr hS.1 fun i hi => h0 i (by omega), hS.2.1, fun hh => ?_⟩
  obtain ⟨hlen, hj⟩ := hS.2.2 hh
  refine ⟨hlen, fun j hj' => ⟨edge_congr hS.1.1 hlen h0 hj' (hj j hj').1,
    shapeAt_congr _ (hj j hj').2 fun b hb i hi => hag b
      (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem hj', hb⟩)) i hi⟩⟩
termination_by sizeOf c
decreasing_by exact sizeOf_lt _ _ (List.getElem_mem hj')

/-- **The live shape after `k` entries** in memory that agrees on the live blocks. -/
theorem frontAt_congr (c : T) {h k : Nat} {par : Option (BitVec 64 × Nat)}
    (hF : FrontAt G d h par c k) (hag : Agree (restBlocks G c k) d d') :
    FrontAt G d' h par c k := by
  rw [frontAt_unfold] at hF ⊢
  rw [restBlocks_unfold] at hag
  have h0 : ∀ i < size G c,
      d'.get? (addr c + BitVec.ofNat 64 i) = d.get? (addr c + BitVec.ofNat 64 i) :=
    hag _ List.mem_cons_self
  have hs := size_ge (G := G) c
  refine ⟨headAt_congr hF.1 fun i hi => h0 i (by omega), hF.2.1, fun hh => ?_⟩
  obtain ⟨hlen, hj⟩ := hF.2.2 hh
  have hp : (pick ((edges c).map count) k).1 < (edges c).length := by
    have hne : (edges c).map count ≠ [] := fun he => by
      have := congrArg List.length he
      simp only [List.length_map, List.length_nil] at this; omega
    simpa using pick_lt hne k
  have hrest : ∀ b ∈ restBlocks G (edges c)[(pick ((edges c).map count) k).1]
        (pick ((edges c).map count) k).2 ++
        ((edges c).drop ((pick ((edges c).map count) k).1 + 1)).flatMap (nodeBlocks G),
      ∀ i < b.2, d'.get? (b.1 + BitVec.ofNat 64 i) = d.get? (b.1 + BitVec.ofNat 64 i) :=
    fun b hb => hag b (List.mem_cons_of_mem _ (by simpa only [hp, ↓reduceDIte] using hb))
  refine ⟨hlen, fun j hj' => ⟨edge_congr hF.1.1 hlen h0 hj' (hj j hj').1, fun hje => ?_,
    fun hlt => ?_⟩⟩
  · subst hje
    exact frontAt_congr _ ((hj _ hj').2.1 rfl) fun b hb => hrest b (List.mem_append_left _ hb)
  · refine shapeAt_congr _ ((hj j hj').2.2 hlt) fun b hb => hrest b (List.mem_append_right _ ?_)
    refine List.mem_flatMap.mpr ⟨(edges c)[j], List.mem_drop_iff_getElem.mpr
      ⟨j - ((pick ((edges c).map count) k).1 + 1), by omega, by congr 1; omega⟩, hb⟩
termination_by sizeOf c
decreasing_by exact sizeOf_lt _ _ (List.getElem_mem hj')

/-! ## Pairwise apart blocks -/

/-- Two ranges apart, either way round. -/
theorem apart_symm {a b : BitVec 64} {n m : Nat} (h : Apart a n b m) : Apart b m a n := by
  unfold Apart at h ⊢; omega

/-- Pairwise apart, for a list of blocks. -/
abbrev PwApart (l : List (BitVec 64 × Nat)) : Prop := l.Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2

/-- Fewer blocks are still pairwise apart. -/
theorem PwApart.subperm {l l' : List (BitVec 64 × Nat)} (h : l.Subperm l') (hp : PwApart l') :
    PwApart l := by
  obtain ⟨l'', hperm, hsub⟩ := h
  exact (hperm.pairwise_iff fun h => apart_symm h).mp (hp.sublist hsub)

/-- Pairwise apart blocks of positive sizes are pairwise at different addresses. -/
theorem PwApart.ne {l : List (BitVec 64 × Nat)} (hp : PwApart l) (hpos : ∀ b ∈ l, 0 < b.2) :
    l.Pairwise fun b b' => b.1.toNat ≠ b'.1.toNat :=
  List.Pairwise.imp_of_mem (fun {b b'} hb hb' h => by
    have := hpos b hb; have := hpos b' hb'; unfold Apart at h; omega) hp

/-- **No two of them are equal.** -/
theorem nodup_of_apart {l : List (BitVec 64 × Nat)} (hp : PwApart l) (hpos : ∀ b ∈ l, 0 < b.2) :
    l.Nodup :=
  (hp.ne hpos).imp fun h he => h (by rw [he])

/-- **No two share an address.** -/
theorem fst_inj {l : List (BitVec 64 × Nat)} (hp : PwApart l) (hpos : ∀ b ∈ l, 0 < b.2) {i j : Nat}
    (hi : i < l.length) (hj : j < l.length) (he : l[i].1 = l[j].1) : i = j := by
  have hne := List.pairwise_iff_getElem.mp (hp.ne hpos)
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact absurd (by rw [he]) (hne i j hi hj h)
  · exact h
  · exact absurd (by rw [he]) (hne j i hj hi h)

/-- **At most `2^64` of them.** -/
theorem length_le {l : List (BitVec 64 × Nat)} (hp : PwApart l) (hpos : ∀ b ∈ l, 0 < b.2) :
    l.length ≤ 2 ^ 64 := by
  have hnd : (l.map fun b => b.1.toNat).Nodup := List.pairwise_map.mpr (hp.ne hpos)
  have hsub : (l.map fun b => b.1.toNat).Subperm (List.range (2 ^ 64)) :=
    List.subperm_of_subset hnd fun x hx => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx
      exact List.mem_range.mpr b.1.isLt
  simpa using hsub.length_le

/-! ## The path among the live blocks -/

/-- The path's blocks are among the live ones, each once. -/
theorem pathBlocks_subperm (t : T) (k : Nat) : (pathBlocks G t k).Subperm (restBlocks G t k) := by
  rw [pathBlocks_unfold, restBlocks_unfold]
  split
  · have h1 := (pathBlocks_subperm (edges t)[(pick ((edges t).map count) k).1]
      (pick ((edges t).map count) k).2).trans (List.sublist_append_left
        (restBlocks G (edges t)[(pick ((edges t).map count) k).1] (pick ((edges t).map count) k).2)
        (((edges t).drop ((pick ((edges t).map count) k).1 + 1)).flatMap (nodeBlocks G))).subperm
    exact List.perm_append_comm.subperm_right.mpr ((List.subperm_cons _).mpr h1)
  · simp
termination_by sizeOf t
decreasing_by exact sizeOf_lt _ _ (List.getElem_mem _)

/-- A node's blocks have positive sizes. -/
theorem nodeBlocks_pos (c : T) : ∀ b ∈ nodeBlocks G c, 0 < b.2 := by
  intro b hb
  rw [nodeBlocks_unfold] at hb
  rcases List.mem_cons.mp hb with rfl | hb
  · have := size_ge (G := G) c; have := G.len_le; simp only; omega
  · obtain ⟨c', hc, hb⟩ := List.mem_flatMap.mp hb
    exact nodeBlocks_pos c' b hb
termination_by sizeOf c
decreasing_by exact sizeOf_lt _ _ hc

/-- The live blocks have positive sizes. -/
theorem restBlocks_pos (c : T) (k : Nat) : ∀ b ∈ restBlocks G c k, 0 < b.2 := by
  intro b hb
  rw [restBlocks_unfold] at hb
  rcases List.mem_cons.mp hb with rfl | hb
  · have := size_ge (G := G) c; have := G.len_le; simp only; omega
  · split at hb
    · rcases List.mem_append.mp hb with hb | hb
      · exact restBlocks_pos _ _ b hb
      · obtain ⟨c', hc, hb⟩ := List.mem_flatMap.mp hb
        exact nodeBlocks_pos c' b hb
    · cases hb
termination_by sizeOf c
decreasing_by exact sizeOf_lt _ _ (List.getElem_mem _)

end ProverAsm.Bus.X64.BTree

end
