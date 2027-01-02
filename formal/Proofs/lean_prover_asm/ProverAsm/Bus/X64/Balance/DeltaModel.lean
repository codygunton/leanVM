module

public import ProverAsm.Contract.Bus.Callees
public import ProverAsm.Model.Bus.Leaves.Build
import ProverAsm.Bus.X64.LayoutTables.Kit
import ProverAsm.Heavy

/-!
# `prove_balance`'s groups: the model's side

- `filledOf`: a group as the code builds it from the shape's blocks sorted by offset: the first block, then per window of two `nextOf`, the pair's delta or its second block, whichever has fewer terms.
- `dts`: a delta's terms after `t` of the second block's, `add_term` folded over them; `addTerm_push`, `addTerm_found`, `swapRemove_get`: what one `add_term` does.
- `limbW`: an `E`'s three 64-bit limbs; the sum's are the XOR of the summands' (`limbW_add`). `SrcW`, `term_of_words`: a term in memory from its words.
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus.Callees (TermAt TermsAt LeafBlockAt)
open ProverAsm.Model.Bus.Leaves (LeafBlock Term Source addTerm swapRemove)

private theorem nat_inj {u v : Nat} (hu : u < 2 ^ 64) (hv : v < 2 ^ 64) (h : BitVec.ofNat 64 u = BitVec.ofNat 64 v) : u = v := by
  have := congrArg BitVec.toNat h
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] using this

private theorem toNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem off_two (a : BitVec 64) (x y : Nat) : off (off a x) y = off a (x + y) := by rw [off, off, off, BitVec.add_assoc, BitVec.ofNat_add]

@[expose] public section

/-! ## An `E`'s limbs -/

/-- The word of limb `k` (`0`, `1`, `2`) of `x`. -/
def limbW (x : LeanVM.Parameters.E) : Nat → Nat
  | 0 => x.c0.lane.toNat
  | 1 => x.c1.lane.toNat
  | _ => x.c2.lane.toNat

theorem wordBytes_len (u : UInt64) : (LeanVM.Protocol.KeccakHash.wordBytes u).length = 8 := by
  simp [LeanVM.Protocol.KeccakHash.wordBytes]

theorem limbW_lt (x : LeanVM.Parameters.E) (k : Nat) : limbW x k < 2 ^ 64 := by
  unfold limbW
  split <;> exact UInt64.toNat_lt _

/-- Byte `t` of limb `k` of `x`'s bytes. -/
theorem limb_bytes (x : LeanVM.Parameters.E) {k t : Nat} (hk : k < 3) (ht : t < 8) :
    x.toBytes[8 * k + t]? = (LeanVM.Protocol.KeccakHash.wordBytes (limbW x k).toUInt64)[t]? := by
  have e : x.toBytes = LeanVM.Protocol.KeccakHash.wordBytes x.c0.lane ++
      LeanVM.Protocol.KeccakHash.wordBytes x.c1.lane ++ LeanVM.Protocol.KeccakHash.wordBytes x.c2.lane := rfl
  rw [e]
  have l0 := wordBytes_len x.c0.lane
  have l1 := wordBytes_len x.c1.lane
  interval_cases k
  · rw [List.getElem?_append_left (by simp only [List.length_append]; omega),
      List.getElem?_append_left (by omega)]
    simp [limbW, UInt64.ofNat_toNat]
  · rw [List.getElem?_append_left (by simp only [List.length_append]; omega),
      List.getElem?_append_right (by omega), l0]
    simp [limbW, UInt64.ofNat_toNat]
  · rw [List.getElem?_append_right (by simp only [List.length_append]; omega)]
    simp [limbW, UInt64.ofNat_toNat, l0, l1]

/-- An `E`'s bytes are its three limbs' words. -/
theorem e_usize {d : DataMem} {a : BitVec 64} {x : LeanVM.Parameters.E} (h : BytesAt d a x.toBytes) {k : Nat}
    (hk : k < 3) : UsizeAt d (off a (8 * k)) (limbW x k) := by
  refine ⟨limbW_lt x k, fun t ht => ?_⟩
  have hl : t < 8 := by rw [wordBytes_len] at ht; exact ht
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, h (8 * k + t) (by rw [LayoutTables.E_toBytes_length]; omega),
    ← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, limb_bytes x hk hl]

/-- An `E`'s bytes, from its three limbs' words. -/
theorem usize_e {d : DataMem} {a : BitVec 64} {x : LeanVM.Parameters.E}
    (h : ∀ k < 3, UsizeAt d (off a (8 * k)) (limbW x k)) : BytesAt d a x.toBytes := fun t ht => by
  rw [LayoutTables.E_toBytes_length] at ht
  have hk := (h (t / 8) (by omega)).2 (t % 8) (by rw [wordBytes_len]; omega)
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (t / 8) + t % 8 = t by omega,
    ← List.getElem?_eq_getElem] at hk
  rw [hk, ← List.getElem?_eq_getElem, ← limb_bytes x (by omega) (by omega), show 8 * (t / 8) + t % 8 = t by omega]


/-! ## The model's group -/

/-- **`filled`, as the model builds it**: the first block, then per window of two the pair's delta or its second
block, whichever has fewer terms. -/
def filledOf : List LeafBlock → List LeafBlock
  | [] => []
  | b :: bs => b :: ((b :: bs).zip bs).map fun p =>
      let d := p.1.delta p.2
      if d.terms.size < p.2.terms.size then d else p.2

/-- **The model's group** is `filledOf` of the shape's blocks sorted by offset. -/
theorem group_eq (blocks : List LeafBlock) (shape : Nat × Nat) :
    ProverAsm.Model.Bus.Leaves.group blocks shape = filledOf ((blocks.filter fun b ↦ (b.kappa, b.rows) = shape).mergeSort
      fun a b ↦ decide (a.offset ≤ b.offset)) := by
  unfold ProverAsm.Model.Bus.Leaves.group
  generalize List.mergeSort _ _ = l
  cases l <;> rfl

theorem filledOf_length (bs : List LeafBlock) : (filledOf bs).length = bs.length := by
  cases bs with
  | nil => rfl
  | cons b bs => simp [filledOf]

/-- `filled`'s first block is the group's first. -/
theorem filledOf_take_one {bs : List LeafBlock} (h : 0 < bs.length) :
    (filledOf bs).take 1 = [bs.getD 0 default] := by
  cases bs with
  | nil => exact absurd h (Nat.lt_irrefl 0)
  | cons b bs => rfl

/-! ## The delta's terms -/

/-- **Limb `k` of a sum** is the XOR of the summands' limbs `k`. -/
theorem limbW_add (x y : LeanVM.Parameters.E) (k : Nat) : limbW (x + y) k = limbW x k ^^^ limbW y k := by
  unfold limbW
  split <;> exact UInt64.toNat_xor _ _

/-- **An `E` is zero** when its three limbs are. -/
theorem eq_zero_iff (x : LeanVM.Parameters.E) : x = 0 ↔ ∀ k < 3, limbW x k = 0 := by
  obtain ⟨⟨a⟩, ⟨b⟩, ⟨c⟩⟩ := x
  have e : ∀ u : UInt64, u.toNat = 0 ↔ u = 0 := fun u => by
    rw [← UInt64.toNat_inj]
    rfl
  show LeanVM.Parameters.E.ofLimbs ⟨a⟩ ⟨b⟩ ⟨c⟩ = LeanVM.Parameters.E.ofLimbs ⟨0⟩ ⟨0⟩ ⟨0⟩ ↔ _
  simp only [LeanVM.Parameters.E.ofLimbs.injEq, LeanVM.Parameters.K.ofLane.injEq]
  constructor
  · rintro ⟨rfl, rfl, rfl⟩ k hk
    interval_cases k <;> rfl
  · intro h
    exact ⟨(e a).mp (h 0 (by decide)), (e b).mp (h 1 (by decide)), (e c).mp (h 2 (by decide))⟩

/-- **The delta's terms after `t` of `group[j + 1]`'s**: `add_term` folded over them from `group[j]`'s. -/
def dts (bs : List LeafBlock) (j t : Nat) : Array Term :=
  ((bs.getD (j + 1) default).terms.toList.take t).foldl addTerm (bs.getD j default).terms

/-- Term `t` of `group[j + 1]`. -/
def uT (bs : List LeafBlock) (j t : Nat) : Term := (bs.getD (j + 1) default).terms.getD t default

theorem dts_zero (bs : List LeafBlock) (j : Nat) : dts bs j 0 = (bs.getD j default).terms := by
  simp [dts]

theorem dts_succ {bs : List LeafBlock} {j t : Nat} (ht : t < (bs.getD (j + 1) default).terms.size) :
    dts bs j (t + 1) = addTerm (dts bs j t) (uT bs j t) := by
  unfold dts uT
  rw [List.take_add_one, List.foldl_append, List.getElem?_eq_getElem (by simpa using ht)]
  rw [List.getD_eq_getElem?_getD] at ht
  simp [Array.getD, ht]

/-- After all of `group[j + 1]`'s terms, the delta's. -/
theorem dts_all (bs : List LeafBlock) (j : Nat) :
    dts bs j (bs.getD (j + 1) default).terms.size =
      ((bs.getD j default).delta (bs.getD (j + 1) default)).terms := by
  unfold dts LeafBlock.delta
  rw [List.take_of_length_le (by simp), Array.foldl_toList]

/-- **`add_term` of a new source** pushes the term. -/
theorem addTerm_push {ts : Array Term} {u : Term} (h : ∀ k (hk : k < ts.size), ts[k].1 ≠ u.1) :
    addTerm ts u = ts.push u := by
  unfold addTerm
  rw [Array.findIdx?_eq_none_iff.mpr fun v hv => by
    obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hv
    simpa using h k hk]

/-- **`add_term` of a source at `i`** (its first): the coefficients summed there, the entry dropped when zero. -/
theorem addTerm_found {ts : Array Term} {u : Term} {i : Nat} (hi : i < ts.size) (hs : ts[i].1 = u.1)
    (hf : ∀ k (hk : k < ts.size), k < i → ts[k].1 ≠ u.1) :
    addTerm ts u = if ts[i].2 + u.2 = 0 then swapRemove (ts.setIfInBounds i (u.1, ts[i].2 + u.2)) i
      else ts.setIfInBounds i (u.1, ts[i].2 + u.2) := by
  unfold addTerm
  rw [Array.findIdx?_eq_some_iff_getElem.mpr ⟨hi, by simpa using hs, fun k hk => by
    simpa using hf k (by omega) hk⟩]
  simp only [getElem!_pos ts i hi, Array.set!_eq_setIfInBounds]

/-- The entries of `swap_remove(i)` of `a`: entry `i` the last, the others kept. -/
theorem swapRemove_get {α : Type} [Inhabited α] {a : Array α} {i k : Nat} (hi : i < a.size)
    (hk : k + 1 < a.size) :
    (swapRemove a i).getD k default = if k = i then a.getD (a.size - 1) default else a.getD k default := by
  unfold swapRemove
  split
  · rename_i hlt
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_pop, Array.set!_eq_setIfInBounds,
      Array.getElem?_setIfInBounds]
    simp only [Array.size_setIfInBounds, show k < a.size - 1 by omega, ↓reduceIte]
    split
    · rename_i h
      subst h
      simp [Array.back!, getElem!_pos a (a.size - 1) (by omega),
        Array.getElem?_eq_getElem (by omega : a.size - 1 < a.size)]
    · rename_i h
      simp [Ne.symm h]
  · rename_i hge
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_pop]
    simp only [show k < a.size - 1 by omega, ↓reduceIte, show k ≠ i by omega]

theorem swapRemove_size {α : Type} [Inhabited α] (a : Array α) (i : Nat) :
    (swapRemove a i).size = a.size - 1 := by
  unfold swapRemove
  split <;> simp

/-- `add_term` adds at most one entry. -/
theorem addTerm_size_le (ts : Array Term) (u : Term) : (addTerm ts u).size ≤ ts.size + 1 := by
  unfold addTerm
  split
  · dsimp only
    split
    · rw [swapRemove_size, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
      omega
    · rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
      omega
  · simp

/-- Terms added one by one: at most one entry each. -/
theorem foldl_addTerm_size_le : ∀ (l : List Term) (a : Array Term), (l.foldl addTerm a).size ≤ a.size + l.length
  | [], a => by simp
  | u :: l, a => by
    have h1 := foldl_addTerm_size_le l (addTerm a u)
    have h2 := addTerm_size_le a u
    simp only [List.foldl_cons, List.length_cons]
    omega

/-- The delta after `t` of `group[j + 1]`'s terms: at most `group[j]`'s terms and `t` more. -/
theorem dts_size_le (bs : List LeafBlock) (j t : Nat) :
    (dts bs j t).size ≤ (bs.getD j default).terms.size + t := by
  have h1 := foldl_addTerm_size_le ((bs.getD (j + 1) default).terms.toList.take t) (bs.getD j default).terms
  have h2 := List.length_take_le t (bs.getD (j + 1) default).terms.toList
  unfold dts
  omega

/-! ## A term in memory -/

/-- **A source's words**: the tag at `0`, then its fields at `8` and `16` as the kind has them. -/
def SrcW (tag f8 f16 : BitVec 64) : Source → Prop
  | .col c => tag = BitVec.ofNat 64 0 ∧ f8 = BitVec.ofNat 64 c ∧ c < 2 ^ 64
  | .prod a b => tag = BitVec.ofNat 64 1 ∧ f8 = BitVec.ofNat 64 a ∧ f16 = BitVec.ofNat 64 b ∧ a < 2 ^ 64 ∧ b < 2 ^ 64
  | .index => tag = BitVec.ofNat 64 2

/-- A source's tag. -/
def tagOf : Source → Nat
  | .col _ => 0
  | .prod _ _ => 1
  | .index => 2

/-- A source's tag, from its words' tag. -/
theorem tag_of_srcW {tag f8 f16 : BitVec 64} {s : Source} (hs : SrcW tag f8 f16 s) {τ : Nat}
    (ht : tag = BitVec.ofNat 64 τ) (hτ : τ < 3) : tagOf s = τ := by
  rcases s with _ | _ | _ <;> dsimp only [SrcW] at hs <;> dsimp only [tagOf]
  · exact nat_inj (by decide) (by omega) (hs.1.symm.trans ht)
  · exact nat_inj (by decide) (by omega) (hs.1.symm.trans ht)
  · exact nat_inj (by decide) (by omega) (hs.symm.trans ht)

/-- A source's words' tag is below 3. -/
theorem srcW_tag {tag f8 f16 : BitVec 64} {s : Source} (hs : SrcW tag f8 f16 s) :
    tag = BitVec.ofNat 64 0 ∨ tag = BitVec.ofNat 64 1 ∨ tag = BitVec.ofNat 64 2 := by
  rcases s with _ | _ | _ <;> dsimp only [SrcW] at hs
  · exact .inl hs.1
  · exact .inr (.inl hs.1)
  · exact .inr (.inr hs)

/-- **A term from its words**: the source's words and the coefficient's limbs at `a`. -/
theorem term_of_words {d : DataMem} {a tag f8 f16 : BitVec 64} {s : Source} {c : LeanVM.Parameters.E}
    (hs : SrcW tag f8 f16 s) (h0 : UsizeAt d a tag.toNat) (h8 : UsizeAt d (off a 8) f8.toNat)
    (h16 : UsizeAt d (off a 16) f16.toNat) (hc : ∀ k < 3, UsizeAt d (off a (24 + 8 * k)) (limbW c k)) :
    TermAt d a (s, c) := by
  refine ⟨?_, usize_e fun k hk => by rw [off_two]; exact hc k hk⟩
  rcases s with _ | _ | _ <;> dsimp only [SrcW] at hs ⊢
  · obtain ⟨rfl, rfl, hc⟩ := hs
    rw [toNat_lt hc] at h8
    exact ⟨h0, h8⟩
  · obtain ⟨rfl, rfl, rfl, ha, hb⟩ := hs
    rw [toNat_lt ha] at h8
    rw [toNat_lt hb] at h16
    exact ⟨h0, h8, h16⟩
  · subst hs
    exact h0

/-! ## A window's block -/

/-- **Window `j`'s delta**: `group[j]`'s delta onto `group[j + 1]`. -/
abbrev deltaOf (bs : List LeafBlock) (j : Nat) : LeafBlock := (bs.getD j default).delta (bs.getD (j + 1) default)

/-- **`filled`'s block of window `j`**: the delta, when it has fewer terms than `group[j + 1]`, else `group[j + 1]`. -/
def nextOf (bs : List LeafBlock) (j : Nat) : LeafBlock :=
  if (deltaOf bs j).terms.size < (bs.getD (j + 1) default).terms.size then deltaOf bs j else bs.getD (j + 1) default

/-- `filled`'s block `j + 1` is window `j`'s. -/
theorem filledOf_getElem? {bs : List LeafBlock} {j : Nat} (hj : j + 1 < bs.length) :
    (filledOf bs)[j + 1]? = some (nextOf bs j) := by
  obtain ⟨b, bs', rfl⟩ : ∃ b bs', bs = b :: bs' := ⟨bs.head (by rintro rfl; simp at hj), bs.tail, by simp⟩
  have hj' : j < bs'.length := by simpa using hj
  have hz : j < ((b :: bs').zip bs').length := by simp; omega
  have hb : j < (b :: bs').length := by simp; omega
  simp only [filledOf, List.getElem?_cons_succ, List.getElem?_map, List.getElem?_eq_getElem hz, List.getElem_zip,
    Option.map_some, nextOf, deltaOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb,
    List.getElem?_eq_getElem hj', Option.getD_some]

/-- `filled` past window `j`: the blocks before and window `j`'s. -/
theorem filledOf_take_succ {bs : List LeafBlock} {j : Nat} (hj : j + 1 < bs.length) :
    (filledOf bs).take (j + 2) = (filledOf bs).take (j + 1) ++ [nextOf bs j] := by
  rw [List.take_add_one, filledOf_getElem? hj]
  rfl

end

end ProverAsm.Bus.X64.Balance.Steps
