module

public import ProverAsm.Bus.X64.Products.Frame
public import ProverAsm.Bus.X64.Products.Kit.Entry
import ProverAsm.Bus.X64.Products.Keep
import ProverAsm.Bus.X64.Products.Kit.Scalar
import ProverAsm.Heavy

/-!
# A tree's levels: what the loop has

The `Vec` of `D + 1` levels at `P`, level `i` the buffer `lv i` with the scalars `xs i` (`Lev`), and its blocks (`lvOwn`). A level that is not made is an empty `Vec` (`noBuf`), which has no block. `Has n` says which levels are made:
the even ones below `n`, each the specification's (`StoresLevel`).

- `Lev.empty`, `Lev.keep`, `Lev.change`, `lvOwn_set`: the levels at the start, across a step, and across one that makes some.
- `bufs_blocks`, `blocksAt_split`, `blocksAt_next`: the blocks of the head before and after a tree.
- `treeAt_of`: the made levels are the head's.
-/

namespace ProverAsm.Bus.X64.Products.Build

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- An empty `Vec`'s buffer. -/
def noBuf : Buf := ⟨8#64, 0⟩

/-- **The levels at `P`.** -/
structure Lev (D : Nat) (d : DataMem) (P : BitVec 64) (lv : Nat → Buf) (xs : Nat → List E) : Prop where
  hdr : ∀ i ≤ D, (lv i).At d (off P (24 * i)) (xs i).length
  val : ∀ i ≤ D, EsAt d (lv i).ptr (xs i)

/-- The blocks of the levels, and with them that of their `Vec`. -/
def lvBlocks (D : Nat) (lv : Nat → Buf) : List (BitVec 64 × Nat) := (List.range (D + 1)).flatMap fun i ↦ (lv i).block 24
@[inherit_doc lvBlocks] def lvOwn (D : Nat) (P : BitVec 64) (lv : Nat → Buf) : List (BitVec 64 × Nat) := (P, 24 * (D + 1)) :: lvBlocks D lv

/-- **Which levels are made**: those with `p`, each the tree's. -/
def Has (g : ProductsArgs) (u : Fin 3) (p : Nat → Prop) (lv : Nat → Buf) (xs : Nat → List E) : Prop :=
  ∀ i ≤ g.D, (p i → StoresLevel (xs i) ((layersOf g u).getD i #[])) ∧ (¬ p i → lv i = noBuf ∧ xs i = [])

/-- The blocks of the head besides those of the tree `u`: the copies of the runs, the other trees', the proof's. -/
def rest (B : Bufs) (g : ProductsArgs) (u : Fin 3) : List (BitVec 64 × Nat) :=
  B.runBlocks g ++ ((List.finRange 3).flatMap fun v ↦ if v = u then [] else if v.val < u.val then B.treeBlocks g v else (g.bufs v).blocks) ++ B.proof.block 1

/-- A `Vec` of the tree's `Leaves`, as a buffer. -/
abbrev bufOf (b : BitVec 64 × Nat) : Buf := ⟨b.1, b.2⟩

/-- The buffers with the tree `u` built. -/
def setTree (B : Bufs) (u : Fin 3) (D : Nat) (P : BitVec 64) (lv : Nat → Buf) : Bufs :=
  { B with outer := Function.update B.outer u ⟨P, D + 1⟩, level := Function.update B.level u lv }

end

public section

section
variable {D j : Nat} {d d' : DataMem} {P : BitVec 64} {lv : Nat → Buf} {xs : Nat → List E}

/-- An address in a range of `n` bytes at `a`, as an offset. -/
theorem inr_off {a q : BitVec 64} {n : Nat} (h : InRange a n q) : ∃ k < n, q = a + BitVec.ofNat 64 k :=
  ⟨(q - a).toNat, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

theorem noBuf_block (z : Nat) : noBuf.block z = [] := rfl

/-- An empty `Vec` from its words. -/
theorem noBuf_at {a : BitVec 64} (h1 : WordAt d a 8 0) (h2 : WordAt d (off a 8) 8 8) (h3 : WordAt d (off a 16) 8 0) : noBuf.At d a 0 :=
  ⟨usizeAt_of_wordAt h1 (by decide), usizeAt_of_wordAt h2 (by decide), usizeAt_of_wordAt h3 (by decide), le_rfl, by decide, by decide, by decide⟩

theorem es_nil (a : BitVec 64) : EsAt d a [] := ⟨by show a.toNat + 0 ≤ 2 ^ 64; exact Nat.le_of_lt a.isLt, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩

/-- **No level is made.** -/
theorem Lev.empty (h : ∀ i ≤ D, WordAt d (P + BitVec.ofNat 64 (24 * i)) 8 0 ∧ WordAt d (P + BitVec.ofNat 64 (24 * i + 8)) 8 8 ∧ WordAt d (P + BitVec.ofNat 64 (24 * i + 16)) 8 0) : Lev D d P (fun _ ↦ noBuf) fun _ ↦ [] := by
  refine ⟨fun i hi ↦ ?_, fun _ _ ↦ es_nil _⟩
  obtain ⟨h1, h2, h3⟩ := h i hi
  exact noBuf_at h1 (by rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact h2) (by rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact h3)

theorem lv_mem {i : Nat} (hi : i ≤ D) {x : BitVec 64 × Nat} (hx : x ∈ (lv i).block 24) : x ∈ lvOwn D P lv :=
  List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (by omega), hx⟩)

/-- **The levels across a step** that leaves their blocks alone. -/
theorem Lev.keep (h : Lev D d P lv xs) (ho : OwnSame (lvOwn D P lv) d d') : Lev D d' P lv xs := by
  refine ⟨fun i hi ↦ (h.hdr i hi).keep ?_, fun i hi ↦ Ag.es (h.val i hi) (Buf.ag ho (fun x hx ↦ lv_mem hi hx) (h.hdr i hi).le)⟩
  exact (ho.ag (b := (P, 24 * (D + 1))) List.mem_cons_self (n := 24 * (D + 1)) le_rfl).part (by omega)

/-- Bytes of a part of a block, as numbers. -/
theorem part_iff {q : BitVec 64} {N o n : Nat} (ho : o + n ≤ N) (hl : P.toNat + N < 2 ^ 64) : InRange (off P o) n q ↔ P.toNat + o ≤ q.toNat ∧ q.toNat < P.toNat + o + n := by
  have e1 : (off P o).toNat = P.toNat + o := NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
  constructor
  · intro h
    obtain ⟨r, hr, rfl⟩ := inr_off h
    have e2 : (off P o + BitVec.ofNat 64 r).toNat = P.toNat + (o + r) := by rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
    omega
  · intro h
    have e : q = off P o + BitVec.ofNat 64 (q.toNat - (P.toNat + o)) := BitVec.eq_of_toNat_eq (by rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]; omega)
    rw [e]
    exact inRange_lt' (by omega)

/-- **The levels across a step that makes those of the list `J`**: of the levels' bytes it changes those levels' `Vec`s alone. -/
theorem Lev.change (h : Lev D d P lv xs) (hl : P.toNat + 24 * (D + 1) < 2 ^ 64) {J : List Nat} (hJ : ∀ j ∈ J, j ≤ D) {lv' : Nat → Buf} {xs' : Nat → List E} (he : ∀ i, i ∉ J → lv' i = lv i ∧ xs' i = xs i)
    (hj : ∀ j ∈ J, (lv' j).At d' (off P (24 * j)) (xs' j).length ∧ EsAt d' (lv' j).ptr (xs' j))
    (hs : ∀ q, InRegions (lvOwn D P lv) q → (∀ j ∈ J, ¬ (P.toNat + 24 * j ≤ q.toNat ∧ q.toNat < P.toNat + 24 * j + 24)) → d'.get? q = d.get? q)
    (ha : ∀ x ∈ lvBlocks D lv, ∀ q, InRange x.1 x.2 q → ¬ InRange P (24 * (D + 1)) q) : Lev D d' P lv' xs' := by
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩ <;> by_cases e : i ∈ J
  · exact (hj i e).1
  · rw [(he i e).1, (he i e).2]
    refine (h.hdr i hi).keep fun k hk ↦ ?_
    have e2 : (off P (24 * i) + BitVec.ofNat 64 k).toNat = P.toNat + (24 * i + k) := by rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
    refine hs _ ⟨_, List.mem_cons_self, ?_⟩ fun j hjm hx ↦ ?_
    · rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact inRange_lt' (by omega)
    · rw [e2] at hx
      have : i ≠ j := fun h ↦ e (h ▸ hjm)
      omega
  · exact (hj i e).2
  · rw [(he i e).1, (he i e).2]
    refine Ag.es (h.val i hi) fun k hk ↦ ?_
    have hc := (h.hdr i hi).le
    have hm : ((lv i).ptr, 24 * (lv i).cap) ∈ lvBlocks D lv := List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (by omega), by rw [Buf.block, ite_eq_right (by omega)]; exact List.mem_cons_self⟩
    have hq : InRange (lv i).ptr (24 * (lv i).cap) ((lv i).ptr + BitVec.ofNat 64 k) := inRange_lt' (by omega)
    refine hs _ ⟨_, List.mem_cons_of_mem _ hm, hq⟩ fun j hjm hx ↦ ha _ hm _ hq ?_
    have hjD := hJ j hjm
    have := (part_iff (o := 24 * j) (n := 24) (q := (lv i).ptr + BitVec.ofNat 64 k) (by omega) hl).mpr hx
    obtain ⟨r, hr, e⟩ := inr_off this
    rw [e, off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_lt' (by omega)

theorem blocks_count (x : BitVec 64 × Nat) (lv : Nat → Buf) {b : Buf} (h0 : (lv j).block 24 = []) : ∀ n, List.count x ((List.range n).flatMap fun i ↦ (Function.update lv j b i).block 24) =
    List.count x ((List.range n).flatMap fun i ↦ (lv i).block 24) + if j < n then List.count x (b.block 24) else 0
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_append, List.count_append, List.count_append, blocks_count x lv h0 n]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    by_cases e : n = j
    · subst e; rw [Function.update_self, h0, ite_eq_right (Nat.lt_irrefl _), ite_eq_left (Nat.lt_succ_self _)]; simp
    · rw [Function.update_of_ne e]
      by_cases hl : j < n
      · rw [ite_eq_left hl, ite_eq_left (by omega)]; omega
      · rw [ite_eq_right hl, ite_eq_right (by omega), Nat.add_zero, Nat.add_zero]

/-- **The blocks with one more level.** -/
theorem lvOwn_set (hj : j ≤ D) (h0 : lv j = noBuf) (b : Buf) : (lvOwn D P (Function.update lv j b)).Perm (b.block 24 ++ lvOwn D P lv) := by
  rw [List.perm_iff_count]
  intro x
  have := blocks_count x lv (b := b) (by rw [h0]; rfl) (D + 1)
  rw [ite_eq_left (by omega)] at this
  simp only [lvOwn, lvBlocks, List.count_cons, List.count_append]
  omega

theorem lvOwn_empty : lvOwn D P (fun _ ↦ noBuf) = [(P, 24 * (D + 1))] := by
  have : lvBlocks D (fun _ ↦ noBuf) = [] := List.flatMap_eq_nil_iff.mpr fun _ _ ↦ rfl
  rw [lvOwn, this]

end

section
variable {g : ProductsArgs} {u : Fin 3} {p p' : Nat → Prop} {lv : Nat → Buf} {xs : Nat → List E}

/-- One more level is made. -/
theorem Has.set (h : Has g u p lv xs) {j : Nat} {b : Buf} {ys : List E} (hy : StoresLevel ys ((layersOf g u).getD j #[])) (hp : ∀ i ≤ g.D, p' i ↔ p i ∨ i = j) : Has g u p' (Function.update lv j b) (Function.update xs j ys) := fun i hi ↦ by
  by_cases e : i = j
  · subst e
    rw [Function.update_self, Function.update_self]
    exact ⟨fun _ ↦ hy, fun hn ↦ absurd ((hp i hi).mpr (.inr rfl)) hn⟩
  · rw [Function.update_of_ne e, Function.update_of_ne e]
    have := h i hi
    exact ⟨fun hx ↦ this.1 (((hp i hi).mp hx).resolve_right e), fun hx ↦ this.2 fun h ↦ hx ((hp i hi).mpr (.inl h))⟩

theorem Has.congr (h : Has g u p lv xs) (hp : ∀ i ≤ g.D, p' i ↔ p i) : Has g u p' lv xs := fun i hi ↦ ⟨fun hx ↦ (h i hi).1 ((hp i hi).mp hx), fun hx ↦ (h i hi).2 fun h ↦ hx ((hp i hi).mpr h)⟩

/-- **The blocks of a `Leaves`.** -/
theorem bufs_blocks (b : LeavesBufs) : b.blocks = (bufOf b.values).block 24 ++ ((bufOf b.fours).block 24 ++ ((bufOf b.sixteens).block 24 ++ (bufOf b.ones).block 16)) := by
  have key : ∀ (c : BitVec 64 × Nat) (z : Nat), 0 < z → ∀ l : List (BitVec 64 × Nat), List.filter (fun r ↦ decide (0 < r.2)) ((c.1, z * c.2) :: l) = (bufOf c).block z ++ List.filter (fun r ↦ decide (0 < r.2)) l := fun c z hz l ↦ by
    rw [List.filter_cons, Buf.block]
    by_cases h : c.2 = 0
    · simp [h]
    · have : 0 < z * c.2 := Nat.mul_pos hz (Nat.pos_of_ne_zero h)
      simp [h, this]
  unfold LeavesBufs.blocks
  rw [key _ 24 (by decide), key _ 24 (by decide), key _ 24 (by decide), key _ 16 (by decide), List.filter_nil, List.append_nil]

/-- **The blocks of the head**: the tree's `Leaves` and the rest. -/
theorem blocksAt_split (B : Bufs) (g : ProductsArgs) (u : Fin 3) : (B.blocksAt g u.val).Perm ((g.bufs u).blocks ++ rest B g u) := by
  rw [List.perm_iff_count]
  intro x
  have e : List.finRange 3 = [0, 1, 2] := rfl
  fin_cases u <;> simp [Bufs.blocksAt, rest, e, List.count_append] <;> omega

/-- **The blocks of the next head**: the tree's levels and the rest. -/
theorem blocksAt_next (B : Bufs) (g : ProductsArgs) (u : Fin 3) (P : BitVec 64) (lv : Nat → Buf) : ((setTree B u g.D P lv).blocksAt g (u.val + 1)).Perm (lvOwn g.D P lv ++ rest B g u) := by
  rw [List.perm_iff_count]
  intro x
  have e : List.finRange 3 = [0, 1, 2] := rfl
  fin_cases u <;> simp [Bufs.blocksAt, Bufs.treeBlocks, Bufs.runBlocks, setTree, rest, e, List.count_append, lvOwn, lvBlocks, Buf.block, List.count_cons] <;> omega

/-- The blocks when the last tree is built. -/
theorem blocksAt_three (B : Bufs) (g : ProductsArgs) : B.blocksAt g 3 = B.blocks g := by
  unfold Bufs.blocksAt Bufs.blocks
  congr 2

/-- A built tree's levels and blocks are as they were. -/
theorem setTree_ne (B : Bufs) {u v : Fin 3} (h : v ≠ u) (D : Nat) (P : BitVec 64) (lv : Nat → Buf) : (setTree B u D P lv).outer v = B.outer v ∧ (setTree B u D P lv).level v = B.level v :=
  ⟨Function.update_of_ne h _ _, Function.update_of_ne h _ _⟩

/-- **The made levels are the head's.** -/
theorem treeAt_of {m0 m : MachineData} {B : Bufs} {P : BitVec 64} {o : Nat} (h : Lev g.D m.dmem P lv xs) (hh : Has g u (fun i ↦ i % 2 = 0 ∨ i = g.D) lv xs) (ho : (Buf.mk P (g.D + 1)).At m.dmem (gf m0 o) (g.D + 1)) :
    TreeAt g m0 (setTree B u g.D P lv) o (g.D + 1) u m := by
  have e1 : (setTree B u g.D P lv).outer u = ⟨P, g.D + 1⟩ := Function.update_self _ _ _
  have e2 : (setTree B u g.D P lv).level u = lv := Function.update_self _ _ _
  refine ⟨by rw [e1]; exact ho, fun i hi ↦ ⟨xs i, ?_, ?_, fun _ hp ↦ (hh i hi).1 hp⟩⟩
  · rw [e1, e2]; exact h.hdr i hi
  · rw [e2]; exact h.val i hi

end

end

end ProverAsm.Bus.X64.Products.Build

#guard_axioms ProverAsm.Bus.X64.Products.Build.Lev.change
#guard_axioms ProverAsm.Bus.X64.Products.Build.blocksAt_split
#guard_axioms ProverAsm.Bus.X64.Products.Build.blocksAt_next
#guard_axioms ProverAsm.Bus.X64.Products.Build.treeAt_of
