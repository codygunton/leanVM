module

public import ProverAsm.Contract.Bus.Callees
public import ProverAsm.Bus.X64.Kit

/-!
# `leaf::push_terms`: the model and the coordinate in memory

- `pushTerms_sum`: a `Sum`'s terms are its children's, one after the other;
- `height_lt`, `publics_sub`: a child's height is below its `Sum`'s, its publics among the `Sum`'s;
- `mul_limb`: `w.mul_base(c)`'s limbs are `w`'s times `c` in `K`;
- `TCoordAt.mono`: the coordinate's predicate holds in a memory that has at least its bytes;
- `TCoordAt.mapped`, `inputs_of_needed`: the coordinate's `size` bytes are data memory and among the inputs;
- `TCoordAt.child`: a `Sum`'s child `j` at its buffer plus `32 j`.
-/

namespace ProverAsm.Bus.X64.BalanceCallees.PushTerms.Push

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Statement.Commit ProverAsm.Contract.Bus.Callees
open ProverAsm.Model.Bus.Leaves

@[expose] public section

/-! ## The model -/

/-- **A `Sum`'s terms** are its children's, one after the other. -/
theorem pushTerms_sum (pub : Nat) (w : E) (cs : List Coord) (st : Array Term × E) :
    pushTerms pub w (.sum cs) st = cs.foldl (fun st c => pushTerms pub w c st) st := by
  show List.foldl (pushPiece w) st (Coord.piecesList pub cs) = _
  induction cs generalizing st with
  | nil => rfl
  | cons c cs ih =>
    show List.foldl (pushPiece w) st (Coord.pieces pub c ++ Coord.piecesList pub cs) = _
    rw [List.foldl_append, ih]
    rfl

/-- The `Sum`s' fold over a prefix one longer. -/
theorem foldl_take_succ (pub : Nat) (w : E) (cs : List Coord) (st : Array Term × E) {j : Nat}
    (hj : j < cs.length) :
    (cs.take (j + 1)).foldl (fun st c => pushTerms pub w c st) st =
      pushTerms pub w cs[j] ((cs.take j).foldl (fun st c => pushTerms pub w c st) st) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.foldl_append]
  rfl

theorem heightList_ge {c : Coord} {cs : List Coord} (h : c ∈ cs) : c.height ≤ Coord.heightList cs := by
  induction cs with
  | nil => cases h
  | cons c' cs ih =>
    show c.height ≤ max c'.height (Coord.heightList cs)
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

/-- **A child is lower than its `Sum`.** -/
theorem height_lt {c : Coord} {cs : List Coord} (h : c ∈ cs) : c.height < (Coord.sum cs).height := by
  show c.height < Coord.heightList cs + 1
  exact Nat.lt_succ_of_le (heightList_ge h)

theorem publicsList_sub {c : Coord} {cs : List Coord} (h : c ∈ cs) {s : Nat} (hs : s ∈ c.publics) :
    s ∈ Coord.publicsList cs := by
  induction cs with
  | nil => cases h
  | cons c' cs ih =>
    show s ∈ Coord.publics c' ++ Coord.publicsList cs
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_append_left _ hs
    · exact List.mem_append_right _ (ih h)

/-- A child's publics are its `Sum`'s. -/
theorem publics_sub {c : Coord} {cs : List Coord} (h : c ∈ cs) {s : Nat} (hs : s ∈ c.publics) :
    s ∈ (Coord.sum cs).publics := publicsList_sub h hs

/-- **`mul_base`'s limbs**: `w`'s times `c` in `K`. -/
theorem mul_limb (w : E) (c : K) :
    (w * ofK c).c0 = w.c0 * c ∧ (w * ofK c).c1 = w.c1 * c ∧ (w * ofK c).c2 = w.c2 * c := by
  refine ⟨?_, ?_, ?_⟩
  · show w.c0 * c + (w.c1 * 0 + w.c2 * 0) = _; simp
  · show w.c0 * 0 + w.c1 * c + (w.c1 * 0 + w.c2 * 0) + w.c2 * 0 = _; simp
  · show w.c0 * 0 + w.c1 * 0 + w.c2 * c + w.c2 * 0 = _; simp

/-! ## The coordinate in memory -/

/-- `d'`'s bytes are `d`'s where `d` has them. -/
def Sub (d d' : DataMem) : Prop := ∀ p v, d.get? p = some v → d'.get? p = some v

theorem BytesAt.mono {d d' : DataMem} (h : Sub d d') {a : BitVec 64} {bs : List UInt8}
    (hb : BytesAt d a bs) : BytesAt d' a bs := fun i hi => h _ _ (hb i hi)

theorem UsizeAt.mono {d d' : DataMem} (h : Sub d d') {a : BitVec 64} {v : Nat} (hu : UsizeAt d a v) :
    UsizeAt d' a v := ⟨hu.1, BytesAt.mono h hu.2⟩

theorem VecAt.mono {d d' : DataMem} (h : Sub d d') {a p : BitVec 64} {n : Nat} (hv : VecAt d a p n) :
    VecAt d' a p n := by
  obtain ⟨c, h0, h8, h16, h1, h2, h3, h4⟩ := hv
  exact ⟨c, UsizeAt.mono h h0, UsizeAt.mono h h8, UsizeAt.mono h h16, h1, h2, h3, h4⟩

mutual
/-- **The coordinate's predicate in a memory with at least its bytes.** -/
theorem TCoordAt.mono {d d' : DataMem} (h : Sub d d') :
    ∀ (a : BitVec 64) (c : Coord), TCoordAt d a c → TCoordAt d' a c
  | _, .const _, hc => ⟨UsizeAt.mono h hc.1, BytesAt.mono h hc.2⟩
  | _, .col _, hc => ⟨UsizeAt.mono h hc.1, UsizeAt.mono h hc.2⟩
  | _, .scaled _ _, hc => ⟨UsizeAt.mono h hc.1, UsizeAt.mono h hc.2.1, BytesAt.mono h hc.2.2⟩
  | _, .prod _ _ _, hc =>
    ⟨UsizeAt.mono h hc.1, UsizeAt.mono h hc.2.1, UsizeAt.mono h hc.2.2.1, BytesAt.mono h hc.2.2.2⟩
  | _, .index, hc => UsizeAt.mono h hc
  | _, .publicCol _, hc => ⟨UsizeAt.mono h hc.1, UsizeAt.mono h hc.2⟩
  | _, .sum cs, hc => by
    obtain ⟨h6, p, hv, hnw, hcs⟩ := hc
    exact ⟨UsizeAt.mono h h6, p, VecAt.mono h hv, hnw, TCoordsAt.mono h p cs hcs⟩

theorem TCoordsAt.mono {d d' : DataMem} (h : Sub d d') :
    ∀ (p : BitVec 64) (cs : List Coord), TCoordsAt d p cs → TCoordsAt d' p cs
  | _, [], _ => trivial
  | p, c :: cs, hc => ⟨TCoordAt.mono h p c hc.1, TCoordsAt.mono h (off p 32) cs hc.2⟩
end

theorem off_off (a : BitVec 64) (i j : Nat) : off (off a i) j = off a (i + j) := addr_add a i j

/-- The bytes of a coordinate the code reads: its tag and fields. -/
def csize : Coord → Nat
  | .const _ => 16
  | .col _ => 16
  | .scaled _ _ => 24
  | .prod _ _ _ => 32
  | .index => 8
  | .publicCol _ => 16
  | .sum _ => 32

theorem UsizeAt.mapped' {d : DataMem} {a : BitVec 64} {v : Nat} (h : UsizeAt d a v) {i : Nat}
    (hi : i < 8) : (d.get? (a + BitVec.ofNat 64 i)).isSome := by
  rw [h.2 i (by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hi)]; rfl

theorem eBytes_length (x : E) : x.toBytes.length = 24 := by
  simp [E.toBytes, K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]

theorem K_toBytes_length (x : K) : x.toBytes.length = 8 := by
  simp [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]

theorem bytesK_mapped {d : DataMem} {a : BitVec 64} {x : K} (h : BytesAt d a x.toBytes) {i : Nat}
    (hi : i < 8) : (d.get? (a + BitVec.ofNat 64 i)).isSome := by
  rw [h i (by rw [K_toBytes_length]; exact hi)]; rfl

/-- A byte of a field at offset `o`. -/
theorem field_mapped {d : DataMem} {a : BitVec 64} {o i : Nat} (hi : o ≤ i) (hi' : i < o + 8)
    (h : ∀ j < 8, (d.get? (off a o + BitVec.ofNat 64 j)).isSome) :
    (d.get? (a + BitVec.ofNat 64 i)).isSome := by
  have := h (i - o) (by omega)
  rwa [off, addr_add, show o + (i - o) = i by omega] at this

/-- **The coordinate's bytes are data memory.** -/
theorem TCoordAt.mapped {d : DataMem} {a : BitVec 64} {c : Coord} (h : TCoordAt d a c) :
    Mapped d a (csize c) := by
  have u0 : ∀ {v}, UsizeAt d a v → ∀ i < 8, (d.get? (a + BitVec.ofNat 64 i)).isSome :=
    fun hu i hi => UsizeAt.mapped' hu hi
  have uo : ∀ {o v}, UsizeAt d (off a o) v → ∀ i, o ≤ i → i < o + 8 → (d.get? (a + BitVec.ofNat 64 i)).isSome :=
    fun hu i h1 h2 => field_mapped h1 h2 fun j hj => UsizeAt.mapped' hu hj
  have ko : ∀ {o} {x : K}, BytesAt d (off a o) x.toBytes → ∀ i, o ≤ i → i < o + 8 →
      (d.get? (a + BitVec.ofNat 64 i)).isSome :=
    fun hb i h1 h2 => field_mapped h1 h2 fun j hj => bytesK_mapped hb hj
  intro i hi
  match c, h with
  | .const _, ⟨h0, h1⟩ =>
    simp only [csize] at hi
    rcases Nat.lt_or_ge i 8 with h | h
    · exact u0 h0 i h
    · exact ko h1 i h (by omega)
  | .col _, ⟨h0, h1⟩ =>
    simp only [csize] at hi
    rcases Nat.lt_or_ge i 8 with h | h
    · exact u0 h0 i h
    · exact uo h1 i h (by omega)
  | .scaled _ _, ⟨h0, h1, h2⟩ =>
    simp only [csize] at hi
    rcases Nat.lt_or_ge i 8 with h | h
    · exact u0 h0 i h
    rcases Nat.lt_or_ge i 16 with h' | h'
    · exact uo h1 i h h'
    · exact ko h2 i h' (by omega)
  | .prod _ _ _, ⟨h0, h1, h2, h3⟩ =>
    simp only [csize] at hi
    rcases Nat.lt_or_ge i 8 with h | h
    · exact u0 h0 i h
    rcases Nat.lt_or_ge i 16 with h' | h'
    · exact uo h1 i h h'
    rcases Nat.lt_or_ge i 24 with h'' | h''
    · exact uo h2 i h' h''
    · exact ko h3 i h'' (by omega)
  | .index, h0 =>
    simp only [csize] at hi
    exact u0 h0 i hi
  | .publicCol _, ⟨h0, h1⟩ =>
    simp only [csize] at hi
    rcases Nat.lt_or_ge i 8 with h | h
    · exact u0 h0 i h
    · exact uo h1 i h (by omega)
  | .sum _, ⟨h0, p, ⟨cp, h8, h16, h24, _⟩, _, _⟩ =>
    simp only [csize] at hi
    rw [off_off] at h16 h24
    rcases Nat.lt_or_ge i 8 with h | h
    · exact u0 h0 i h
    rcases Nat.lt_or_ge i 16 with h' | h'
    · exact uo h8 i h h'
    rcases Nat.lt_or_ge i 24 with h'' | h''
    · exact uo h16 i h' h''
    · exact uo h24 i h'' (by omega)

/-- **A byte the inputs' predicate needs is an input**: else a memory without it, agreeing on the inputs,
would satisfy it. -/
theorem inputs_of_needed {inputs : BitVec 64 → Prop} {m : DataMem} {Q : DataMem → Prop}
    (hQ : ∀ d, (∀ p, inputs p → d.get? p = m.get? p) → Q d) {a : BitVec 64}
    (hneed : ∀ d, Q d → (d.get? a).isSome) : inputs a := by
  classical
  by_contra hn
  have := hneed (m.erase a) (hQ _ fun p hp => by
    rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_erase]
    have : (a == p) = false := by
      rw [beq_eq_false_iff_ne]; rintro rfl; exact hn hp
    rw [this]; rfl)
  rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_erase_self] at this
  cases this

/-- `d` without the bytes of `U`. -/
noncomputable def without (d : DataMem) (U : BitVec 64 → Prop) : DataMem :=
  d.filter fun p _ => !(@decide (U p) (Classical.propDecidable _))

open Classical in
theorem without_get {d : DataMem} {U : BitVec 64 → Prop} {p : BitVec 64} :
    (without d U).get? p = if U p then none else d.get? p := by
  unfold without
  rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_filter', Std.ExtHashMap.get?_eq_getElem?]
  by_cases h : U p
  · simp only [h, ite_true]; cases d[p]? <;> simp
  · simp only [h, ite_false]; cases d[p]? <;> simp

theorem without_sub (d : DataMem) (U : BitVec 64 → Prop) : Sub (without d U) d := fun p v h => by
  rw [without_get] at h
  split at h
  · cases h
  · exact h

/-- A `usize`'s value is its bytes'. -/
theorem usize_unique' {d : DataMem} {a : BitVec 64} {v w : Nat} (hv : UsizeAt d a v) (hw : UsizeAt d a w) :
    v = w := by
  have h1 := ProverAsm.Bus.X64.word_of_usizeAt hv
  have h2 := ProverAsm.Bus.X64.word_of_usizeAt hw
  have := congrArg BitVec.toNat (h1.symm.trans h2)
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv.1, Nat.mod_eq_of_lt hw.1] at this

theorem TCoordsAt.get {d : DataMem} : ∀ {p : BitVec 64} {cs : List Coord}, TCoordsAt d p cs →
    ∀ {j : Nat} (hj : j < cs.length), TCoordAt d (off p (32 * j)) cs[j]
  | p, c :: cs, h, 0, _ => by simpa [off] using h.1
  | p, c :: cs, h, j + 1, hj => by
    have := TCoordsAt.get h.2 (j := j) (by simp at hj; omega)
    rwa [off, off, BitVec.add_assoc, ← BitVec.ofNat_add, show 32 + 32 * j = 32 * (j + 1) by omega] at this

/-- **A `Sum`'s child** in any memory that agrees with the entry's on the inputs it had: the children's
buffer `p` the entry's. -/
theorem TCoordAt.child {inputs : BitVec 64 → Prop} {m : DataMem} {a p : BitVec 64} {cs : List Coord}
    (hQ : ∀ d, (∀ q, inputs q → d.get? q = m.get? q) → TCoordAt d a (.sum cs))
    (hp : UsizeAt m (off a 16) p.toNat) {d : DataMem}
    (hd : ∀ q, inputs q → (m.get? q).isSome → d.get? q = m.get? q) {j : Nat} (hj : j < cs.length) :
    TCoordAt d (off p (32 * j)) cs[j] := by
  let d' := without d fun q => inputs q ∧ (m.get? q).isNone
  have hd' : ∀ q, inputs q → d'.get? q = m.get? q := fun q hq => by
    show (without d _).get? q = _
    rw [without_get]
    by_cases hm : (m.get? q).isNone
    · simp only [show inputs q ∧ (m.get? q).isNone from ⟨hq, hm⟩]
      exact (Option.isNone_iff_eq_none.mp hm).symm
    · simp only [show ¬(inputs q ∧ (m.get? q).isNone) from fun h => hm h.2, ite_false]
      exact hd q hq (by cases h : m.get? q <;> simp_all)
  have hin : ∀ i < 8, inputs (off a 16 + BitVec.ofNat 64 i) := fun i hi =>
    inputs_of_needed hQ fun d hc => by
      have := TCoordAt.mapped hc (16 + i) (by simp only [csize]; omega)
      rwa [← addr_add] at this
  obtain ⟨-, p', ⟨cp, -, h16, -, -⟩, -, hcs⟩ := hQ d' hd'
  rw [off_off] at h16
  have h16m : UsizeAt m (off a 16) p'.toNat := ⟨h16.1, fun i hi => by
    have hi8 : i < 8 := by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hi
    rw [← hd' _ (hin i hi8)]; exact h16.2 i hi⟩
  have hpp : p' = p := BitVec.eq_of_toNat_eq (usize_unique' h16m hp)
  subst hpp
  exact TCoordAt.mono (without_sub _ _) _ _ (TCoordsAt.get hcs hj)
end

end ProverAsm.Bus.X64.BalanceCallees.PushTerms.Push
