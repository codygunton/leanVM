module

public import ProverAsm.Model.Whir.StackOpen.Table
public import ProverAsm.Contract.Whir.Layout
public import ProverAsm.Field.F192Lanes
public import ProverAsm.Bus.X64.BalanceCallees.FoldHalves.Values

/-!
# `extend_table`'s values

`val xs fs i j p`: entry `p` of the buffer with `i` factors done and `j` entries of factor `i` split. The three loops of
the
code (`Eq`, `Fixed(true)`, `Fixed(false)`) go from `j` to `j + 1`; `val_next` starts the next factor, and `val_end` is
the model's `extendTable`. `Els` is the buffer in memory, one entry each.
-/

namespace ProverAsm.Whir.X64.Basis.ExtendTable

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Model.Whir.StackOpen
open ProverAsm.Statement.Commit ProverAsm.Statement.Whir ProverAsm.Contract.Whir
open ProverAsm.Bus.X64.BalanceCallees.FoldHalves
open ProverAsm.Bus.X64.LayoutTables (E_toBytes_length esBytes_length)

@[expose] public section

/-- Factor `i`. -/
def fac (fs : List Factor) (i : Nat) : Factor := fs.getD i (.fixed false)

/-- **Entry `p` of the buffer**, `i` factors done, `j` entries of factor `i` split. -/
def val (xs : List E) (fs : List Factor) (i j p : Nat) : E :=
  if p < xs.length then xs.getD p 0
  else if p - xs.length < 2 ^ i then
    (if p - xs.length < j then fprod (fs.take i) (p - xs.length) * (fac fs i).eval false
      else fprod (fs.take i) (p - xs.length))
  else if p - xs.length - 2 ^ i < j then fprod (fs.take i) (p - xs.length - 2 ^ i) * (fac fs i).eval true else 0

/-- **The buffer in memory**: its first `n` entries are `c`. -/
def Els (d : DataMem) (p : BitVec 64) (c : Nat → E) (n : Nat) : Prop :=
  ∀ i < n, EAt d (p + BitVec.ofNat 64 (24 * i)) (c i)

end

public section

variable {xs : List E} {fs : List Factor} {i j p : Nat}

theorem val_old (h : p < xs.length) : val xs fs i j p = xs.getD p 0 := by rw [val, ite_eq_left h]

/-- The split entries of factor `i` are the next factor's. -/
theorem val_next (hi : i < fs.length) (hp : p < xs.length + 2 ^ (i + 1)) :
    val xs fs i (2 ^ i) p = val xs fs (i + 1) 0 p := by
  have hs : 2 ^ (i + 1) = 2 * 2 ^ i := Nat.pow_succ'
  unfold val
  by_cases h1 : p < xs.length
  · rw [ite_eq_left h1, ite_eq_left h1]
  rw [ite_eq_right h1, ite_eq_right h1]
  have hy : p - xs.length < 2 ^ (i + 1) := by omega
  have hl : (fs.take i).length = i := by rw [List.length_take]; omega
  have hf : fac fs i = fs[i] := by rw [fac, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  have ht : fs.take (i + 1) = fs.take i ++ [fs[i]] := by rw [List.take_succ_eq_append_getElem hi]
  rw [ite_eq_left hy, ite_eq_right (Nat.not_lt_zero _), ht, fprod_concat _ _ _ (by rw [hl]; exact hy), hl, hf]
  by_cases h2 : p - xs.length < 2 ^ i
  · rw [ite_eq_left h2, ite_eq_left h2, ite_eq_left h2]
  · rw [ite_eq_right h2, ite_eq_right h2, ite_eq_left (by omega)]

/-- An entry that step `j` does not write. -/
theorem val_ne (h1 : p ≠ xs.length + j) (h2 : p ≠ xs.length + 2 ^ i + j) (hp : j < 2 ^ i) :
    val xs fs i (j + 1) p = val xs fs i j p := by
  unfold val
  split_ifs <;> first | with_reducible rfl | omega

theorem val_at (hj : j < 2 ^ i) : val xs fs i j (xs.length + j) = fprod (fs.take i) j := by
  rw [val, ite_eq_right (by omega), Nat.add_sub_cancel_left, ite_eq_left hj, ite_eq_right (Nat.lt_irrefl _)]

theorem val_lo (hj : j < 2 ^ i) :
    val xs fs i (j + 1) (xs.length + j) = fprod (fs.take i) j * (fac fs i).eval false := by
  rw [val, ite_eq_right (by omega), Nat.add_sub_cancel_left, ite_eq_left hj, ite_eq_left (Nat.lt_succ_self _)]

theorem val_hi (_hj : j < 2 ^ i) :
    val xs fs i (j + 1) (xs.length + 2 ^ i + j) = fprod (fs.take i) j * (fac fs i).eval true := by
  rw [val, ite_eq_right (by omega), show xs.length + 2 ^ i + j - xs.length = 2 ^ i + j by omega,
    ite_eq_right (by omega), Nat.add_sub_cancel_left, ite_eq_left (Nat.lt_succ_self _)]

/-- Past the entries before the split, zero. -/
theorem val_zero (hp : xs.length + 2 ^ i ≤ p) : val xs fs i 0 p = 0 := by
  have := Nat.two_pow_pos i
  rw [val, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (Nat.not_lt_zero _)]

/-- `Fixed(false)` changes no entry. -/
theorem val_false (hf : fac fs i = .fixed false) (j' : Nat) : val xs fs i j p = val xs fs i j' p := by
  have h0 : (Factor.fixed false).eval false = 1 := by simp [Factor.eval]
  have h1 : (Factor.fixed false).eval true = 0 := by simp [Factor.eval]
  unfold val
  rw [hf, h0, h1]
  split_ifs <;> simp

/-- The first entry, `1`. -/
theorem val_one : val xs fs 0 0 xs.length = 1 := by
  rw [val, ite_eq_right (Nat.lt_irrefl _), Nat.sub_self, ite_eq_left (by decide), ite_eq_right (Nat.not_lt_zero _),
    List.take_zero, fprod]

/-- **All factors done**: the model's table. -/
theorem val_end (hp : p < xs.length + 2 ^ fs.length) :
    val xs fs fs.length 0 p = (extendTable xs.toArray fs).toList.getD p 0 := by
  obtain ⟨-, h2, h3⟩ := extendTable_getD xs.toArray fs
  have e : ∀ q, (extendTable xs.toArray fs).toList.getD q 0 = (extendTable xs.toArray fs).getD q 0 := fun q ↦ by
    simp [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?]
  rw [e]
  by_cases h : p < xs.length
  · rw [val_old h, h2 p (by simpa using h)]
    simp [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?]
  · have := h3 (p - xs.length) (by omega)
    rw [show xs.toArray.size + (p - xs.length) = p by simp; omega] at this
    rw [this, val, ite_eq_right h, ite_eq_left (by omega), ite_eq_right (Nat.not_lt_zero _), List.take_length]

theorem length_extendTable (xs : List E) (fs : List Factor) :
    (extendTable xs.toArray fs).toList.length = xs.length + 2 ^ fs.length := by
  have := (extendTable_getD xs.toArray fs).1
  simpa using this

/-! ## In memory -/

theorem EAt.of_eq {d d' : DataMem} {a : BitVec 64} {x : E} (h : EAt d a x)
    (hs : ∀ t < 24, d'.get? (a + BitVec.ofNat 64 t) = d.get? (a + BitVec.ofNat 64 t)) : EAt d' a x := fun t ht ↦ by
  rw [hs t (by rwa [E_toBytes_length] at ht)]
  exact h t ht

theorem Els.congr {d : DataMem} {q : BitVec 64} {c c' : Nat → E} {n : Nat} (h : Els d q c n)
    (hc : ∀ i < n, c i = c' i) : Els d q c' n := fun i hi ↦ hc i hi ▸ h i hi

/-- The buffer is the `Vec`'s list. -/
theorem Els.esAt {d : DataMem} {q : BitVec 64} {c : Nat → E} {ys : List E} (h : Els d q c ys.length)
    (hc : ∀ i < ys.length, c i = ys.getD i 0) (hnw : NoWrap q (24 * ys.length)) : EsAt d q ys := by
  refine ⟨hnw, fun t ht ↦ ?_⟩
  have ht' : t < 24 * ys.length := by rwa [esBytes_length] at ht
  have hq := h (t / 24) (by omega) (t % 24) (by rw [E_toBytes_length]; omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * (t / 24) + t % 24 = t by omega] at hq
  have he := flatMap_toBytes_getElem ys (i := t / 24) (by omega) (b := t % 24) (by omega)
  simp only [show 24 * (t / 24) + t % 24 = t by omega] at he
  rw [hq, he]
  congr 1
  simp only [hc _ (show t / 24 < ys.length by omega), List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show t / 24 < ys.length by omega), Option.getD_some]

end

end ProverAsm.Whir.X64.Basis.ExtendTable
