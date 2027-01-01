module

public import ProverAsm.Bus.X64.Table.Prove.CutState
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# What is in memory stays where the bytes stay (`table_sumcheck::prove`)

`Same d d' p n`: the `n` bytes at `p` are the same. From it, each object of a cut of `table_sumcheck::prove` is the same: the elements (`EsAt.keep`), a `Vec` (`BufAt.keep`), and the tables (`TablesAt.keep`) when
the bytes of their blocks (`Ptrs.tabs`) are.
-/

namespace ProverAsm.Bus.X64.Table.Prove

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Contract.Bus.Callees ProverAsm.Model.Table
open ProverX64V3Clmul.Mle.EqEval (EAt)
open LeanVM.Parameters

@[expose] public section

/-- The `n` bytes at `p` are the same in `d'` as in `d`. -/
def Same (d d' : DataMem) (p : BitVec 64) (n : Nat) : Prop := ∀ i < n, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)

end

public section

variable {d d' : DataMem} {p : BitVec 64} {n : Nat}

theorem Same.of_range (h : ∀ q, InRange p n q → d'.get? q = d.get? q) : Same d d' p n := fun i hi ↦ h _ (by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi)

theorem Same.part (h : Same d d' p n) (o k : Nat) (ho : o + k ≤ n) : Same d d' (off p o) k := fun i hi ↦ by
  have := h (o + i) (by omega)
  rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this

theorem Same.head (h : Same d d' p n) {k : Nat} (hk : k ≤ n) : Same d d' p k := fun i hi ↦ h i (by omega)

theorem _root_.NativeRustcX64.BytesAt.keep {bs : List UInt8} (h : BytesAt d p bs) (hs : Same d d' p bs.length) : BytesAt d' p bs := fun i hi ↦ (hs i hi).trans (h i hi)

theorem usize_keep {v : Nat} (h : UsizeAt d p v) (hs : Same d d' p 8) : UsizeAt d' p v := ⟨h.1, h.2.keep hs⟩

theorem word_same {k v : Nat} (h : WordAt d p k v) (hs : Same d d' p k) : WordAt d' p k v := h.of_agree hs

theorem ea_keep {x : E} (h : EAt d p x) (hs : Same d d' p 24) : EAt d' p x :=
  ⟨word_same h.1 (hs.part 0 8 (by omega) |> fun h ↦ by rwa [off, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h), word_same h.2.1 (hs.part 8 8 (by omega)), word_same h.2.2 (hs.part 16 8 (by omega))⟩

theorem low_keep {x : E} (h : LowAt d p x) (hs : Same d d' p 16) : LowAt d' p x := ⟨word_same h.1 (hs.head (by omega)), word_same h.2 (hs.part 8 8 (by omega))⟩

theorem es_len (xs : List E) : (xs.flatMap E.toBytes).length = 24 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.mul_succ, Nat.add_comm]; rfl

theorem es_keep {xs : List E} (h : Statement.Bus.EsAt d p xs) (hs : Same d d' p (24 * xs.length)) : Statement.Bus.EsAt d' p xs := ⟨h.1, h.2.keep (by rw [es_len]; exact hs)⟩

theorem vec_keep {q : BitVec 64} {k : Nat} (h : VecAt d p q k) (hs : Same d d' p 24) : VecAt d' p q k := by
  obtain ⟨cap, h1, h2, h3, h4⟩ := h
  exact ⟨cap, usize_keep h1 (hs.head (by omega)), usize_keep h2 (hs.part 8 8 (by omega)), usize_keep h3 (hs.part 16 8 (by omega)), h4⟩

theorem BufAt.keep {v : BitVec 64 × Nat} {k : Nat} (h : BufAt d p v k) (hs : Same d d' p 24) : BufAt d' p v k := ⟨vec_keep h.1 hs, usize_keep h.2 (hs.head (by omega))⟩

/-- A `usize` in memory is one number. -/
theorem usize_one {x y : Nat} (hx : UsizeAt d p x) (hy : UsizeAt d p y) : x = y := (wordAt_of_usizeAt hx).2.symm.trans (wordAt_of_usizeAt hy).2

/-- The elements are within the capacity. -/
theorem BufAt.le {v : BitVec 64 × Nat} {k : Nat} (h : BufAt d p v k) : k ≤ v.2 := by
  obtain ⟨⟨cap, h1, -, -, h4, -⟩, h2⟩ := h
  rwa [← usize_one h1 h2]

/-- The bytes of blocks are the same: so are those of a block that the filter left out for its size. -/
theorem same_filter {l : List (BitVec 64 × Nat)} (h : ∀ b ∈ l.filter fun r ↦ 0 < r.2, Same d d' b.1 b.2) {b : BitVec 64 × Nat} (hb : b ∈ l) : Same d d' b.1 b.2 := by
  by_cases h0 : 0 < b.2
  · exact h b (List.mem_filter.mpr ⟨hb, by simpa using h0⟩)
  · intro i hi
    omega

theorem lin_keep {l : Lin} (h : LinAt d p l) (hs : Same d d' p (32 * l.length)) : LinAt d' p l := fun i hi ↦
  ⟨usize_keep (h i hi).1 (hs.part _ _ (by omega)), (h i hi).2.keep (hs.part _ _ (by show _ + 24 ≤ _; omega))⟩

/-- **A `Form` stays**, with the 96 bytes of the record and its blocks. -/
theorem FormAt.keep {b : TableBufs} {s : Summand} (h : FormAt d p b s) (hs : Same d d' p 96) (hb : ∀ r ∈ b.blocks, Same d d' r.1 r.2) : FormAt d' p b s := by
  have h1 := same_filter hb (b := (b.lin.1, 32 * b.lin.2)) (by simp)
  have h2 := same_filter hb (b := (b.groups.1, 32 * b.groups.2)) (by simp)
  have h3 := same_filter hb (b := (b.used.1, 8 * b.used.2)) (by simp)
  have h4 : ∀ g < b.rights.length, Same d d' (b.rights.getD g default).1 (32 * (b.rights.getD g default).2) := fun g hg ↦
    same_filter hb (b := ((b.rights.getD g default).1, 32 * (b.rights.getD g default).2)) (by
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, ?_, rfl⟩)))
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg]
      exact List.getElem_mem hg)
  have l1 := h.lin.1.le
  have l2 := h.groups.1.le
  have l3 := h.used.1.le
  refine ⟨⟨h.lin.1.keep (hs.head (by omega)), lin_keep h.lin.2 (h1.head (by omega))⟩, ⟨h.groups.1.keep (hs.part _ _ (by omega)), h.groups.2⟩, fun g hg ↦ ?_,
    ⟨h.used.1.keep (hs.part _ _ (by omega)), fun i hi ↦ usize_keep (h.used.2 i hi) (h3.part _ _ (by omega))⟩, h.constant.keep (hs.part _ _ (by show _ + 24 ≤ _; omega))⟩
  obtain ⟨a1, a2, a3⟩ := h.rights g hg
  have l4 := a2.le
  exact ⟨usize_keep a1 (h2.part _ _ (by omega)), a2.keep (h2.part _ _ (by omega)), lin_keep a3 ((h4 g (by rw [h.groups.2]; exact hg)).head (by omega))⟩

theorem x8_keep {v : Nat → E} (h : X8At d p v) (hs : Same d d' p 192) : X8At d' p v := by
  obtain ⟨hx, hy⟩ := h
  unfold X4At at hx hy
  obtain ⟨x, h1, h2⟩ := hx
  obtain ⟨y, h3, h4⟩ := hy
  exact ⟨⟨x, h1.keep (by rw [regBytes_length]; exact hs.head (by omega)), h2⟩, y, h3.keep (by rw [regBytes_length]; exact hs.part _ _ (by omega)), h4⟩

theorem StateAt.keep {w rows : Nat} {v : Option (BitVec 64 × Nat)} {X : Option State} (h : StateAt d p w rows v X) (hs : Same d d' p 24) (hb : ∀ b ∈ v, Same d d' b.1 (192 * b.2)) : StateAt d' p w rows v X := by
  cases v <;> cases X
  · exact usize_keep h (hs.head (by omega))
  · exact h
  · exact h
  · obtain ⟨h1, h2, h3, h4⟩ := h
    have := h1.le
    exact ⟨h1.keep hs, h2, h3, fun i hi ↦ x8_keep (h4 i hi) ((hb _ rfl).part _ _ (by omega))⟩

theorem NextAt.keep {x : Option (E × E)} (h : NextAt d p x) (hs : Same d d' p 56) : NextAt d' p x := by
  cases x
  · exact usize_keep h (hs.head (by omega))
  · exact ⟨usize_keep h.1 (hs.head (by omega)), ea_keep h.2.1 (hs.part _ _ (by omega)), ea_keep h.2.2 (hs.part _ _ (by omega))⟩

/-- **A `Table` stays**, with the 224 bytes of the record and its blocks. -/
theorem TableAt.keep {b : TableBufs} {slice : BitVec 64} {rows : Nat} {t : Table} (h : TableAt d p b slice rows t) (hs : Same d d' p tableBytes) (hb : ∀ r ∈ b.blocks, Same d d' r.1 r.2) :
    TableAt d' p b slice rows t where
  next := h.next.keep (hs.head (by decide))
  form := h.form.keep (hs.part _ _ (by decide)) hb
  state := h.state.keep (hs.part _ _ (by decide)) fun v hv ↦ same_filter hb (b := (v.1, 192 * v.2)) (List.mem_append_right _ (List.mem_map.mpr ⟨v, Option.mem_toList.mpr hv, rfl⟩))
  cols := ⟨usize_keep h.cols.1 (hs.part _ _ (by decide)), usize_keep h.cols.2 (hs.part _ _ (by decide))⟩
  tau := usize_keep h.tau (hs.part _ _ (by decide))
  weight := ea_keep h.weight (hs.part _ _ (by decide))

/-- **The tables stay**, with the bytes of their blocks. -/
theorem TablesAt.keep {P : Ptrs} {a : TableArgs} {rows : Nat → Nat} {ts : List Table} (h : TablesAt d P.tables a P.bufs rows ts) (h6 : ts.length ≤ 6) (hb : ∀ r ∈ P.tabs, Same d d' r.1 r.2) :
    TablesAt d' P.tables a P.bufs rows ts := by
  refine ⟨h.1, fun i hi ↦ (h.2 i hi).keep ((hb _ List.mem_cons_self).part _ _ (by unfold tableBytes; omega)) fun r hr ↦ hb r (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_, ?_, hr⟩))⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [h.1]; exact hi)]
  exact List.getElem_mem _

end

#guard_axioms TablesAt.keep

end ProverAsm.Bus.X64.Table.Prove
