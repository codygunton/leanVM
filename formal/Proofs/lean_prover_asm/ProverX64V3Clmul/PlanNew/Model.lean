module

public import ProverX64V3Clmul.PlanNew.Defs

/-!
# `Plan::new`'s iterator: the model's facts (x86-64)

- `fold_toNat`: `Fold`'s step as the machine computes it (`mulx`'s halves of `foldK · x`, xored) is
  `foldMul`; `hashAcc`: the bytes folded in so far, `foldHashStr` its last step.
- `numberStep_hit`, `numberStep_miss`, `numberStep_none`: the model's step on a hint.
- `idx_hit`, `idx_miss`: a name the index holds has the number `numberStep` finds (its first
  occurrence among the names); one it does not hold is among none of them. `idxRel_modify`,
  `idxRel_push`: the index's relation to the names after a hit (a count up) and after a miss (the
  name pushed and inserted).
-/

namespace ProverX64V3Clmul.PlanNew

open ProverAsm.Model.Execute

@[expose] public section

/-- The bytes `bs` folded into the hash `h`. -/
def hashAcc (h : Nat) (bs : List UInt8) : Nat := bs.foldl (fun h b ↦ foldMul (h ^^^ b.toNat)) h

end

public section

theorem foldHashStr_eq (bs : List UInt8) : foldHashStr bs = foldMul (hashAcc 0 bs ^^^ 0xff) := rfl

theorem hashAcc_cons (h : Nat) (b : UInt8) (bs : List UInt8) :
    hashAcc h (b :: bs) = hashAcc (foldMul (h ^^^ b.toNat)) bs := rfl

theorem hashAcc_append (h : Nat) (as bs : List UInt8) :
    hashAcc h (as ++ bs) = hashAcc (hashAcc h as) bs := List.foldl_append ..

theorem foldMul_lt (x : Nat) : foldMul x < 2 ^ 64 := by
  unfold foldMul
  have hK : foldK < 2 ^ 64 := by decide
  have hp : x % 2 ^ 64 * foldK < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' (Nat.mod_lt _ (by decide)) hK
  exact Nat.xor_lt_two_pow (Nat.mod_lt _ (by decide)) (Nat.div_lt_of_lt_mul hp)

/-- **`Fold`'s step on the machine**: the high and the low half of `foldK · x`, xored. -/
theorem fold_toNat (x : BitVec 64) :
    (BitVec.ofInt 64 (((BitVec.ofNat 64 foldK).toNat * x.toNat : Int) >>> 64) ^^^
      (BitVec.ofNat 64 foldK * x)).toNat = foldMul x.toNat := by
  have hK : (BitVec.ofNat 64 foldK).toNat = foldK := by decide
  have hx := x.isLt
  have hKl : foldK < 2 ^ 64 := by decide
  have hp : foldK * x.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hKl hx
  have hhi : (((foldK * x.toNat : Nat) : Int) >>> 64) = ((foldK * x.toNat / 2 ^ 64 : Nat) : Int) := by
    rw [Int.shiftRight_eq_div_pow, Int.natCast_ediv]
  rw [BitVec.toNat_xor, BitVec.toNat_mul, hK, foldMul, Nat.mod_eq_of_lt hx, Nat.mul_comm x.toNat]
  have : ((foldK : Int) * (x.toNat : Int)) = ((foldK * x.toNat : Nat) : Int) := (Int.natCast_mul _ _).symm
  rw [this, hhi, BitVec.toNat_ofInt, Int.toNat_emod (by omega) (by omega)]
  · simp only [Int.toNat_natCast]
    rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hp), Nat.xor_comm]

theorem nameBytes_inj {a b : String} (h : nameBytes a = nameBytes b) : a = b := by
  unfold nameBytes at h
  exact String.toByteArray_inj.mp (by cases ha : a.toUTF8; cases hb : b.toUTF8; simp_all)

theorem idx_hit {names : List (String × Nat)} {np : Nat → BitVec 64} {mp : List UInt8 → Option IdxVal}
    (hR : IdxRel names np mp) {n : String} {v : IdxVal} (hv : mp (nameBytes n) = some v) :
    names.findIdx (·.1 == n) < names.length ∧ v.num = names.findIdx (·.1 == n) := by
  obtain ⟨i, hi, hk⟩ := hR.2 _ _ hv
  have hn : names[i].1 = n := nameBytes_inj hk
  have hlt : names.findIdx (·.1 == n) < names.length :=
    List.findIdx_lt_length_of_exists ⟨names[i], List.getElem_mem hi, by simp [hn]⟩
  refine ⟨hlt, ?_⟩
  have hj := List.findIdx_getElem (w := hlt)
  simp only [beq_iff_eq] at hj
  obtain ⟨v', hv', -, hnum⟩ := hR.1 _ hlt
  rw [hj, hv] at hv'
  cases hv'
  exact hnum

theorem idx_miss {names : List (String × Nat)} {np : Nat → BitVec 64} {mp : List UInt8 → Option IdxVal}
    (hR : IdxRel names np mp) {n : String} (hv : mp (nameBytes n) = none) :
    names.findIdx (·.1 == n) = names.length := by
  refine List.findIdx_eq_length.mpr fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  simp only [beq_eq_false_iff_ne, ne_eq]
  intro he
  obtain ⟨v, hv', -⟩ := hR.1 i hi
  rw [he, hv] at hv'
  cases hv'

/-- After a hit: only counts change. -/
theorem idxRel_modify {names : List (String × Nat)} {np : Nat → BitVec 64} {mp : List UInt8 → Option IdxVal}
    (hR : IdxRel names np mp) (s : Nat) :
    IdxRel (names.modify s fun p ↦ (p.1, p.2 + 1)) np mp := by
  have hfst : ∀ i (hi : i < (names.modify s fun p ↦ (p.1, p.2 + 1)).length),
      (names.modify s fun p ↦ (p.1, p.2 + 1))[i].1 = (names[i]'(by simpa using hi)).1 := by
    intro i hi
    rw [List.getElem_modify]
    split <;> rfl
  refine ⟨fun i hi => ?_, fun k v hk => ?_⟩
  · rw [hfst i hi]
    exact hR.1 i (by simpa using hi)
  · obtain ⟨i, hi, he⟩ := hR.2 k v hk
    exact ⟨i, by simpa using hi, by rw [hfst]; exact he⟩

/-- After a miss: the name appended, its entry inserted with pointer `p` and number `len`. -/
theorem idxRel_push {names : List (String × Nat)} {np : Nat → BitVec 64} {mp : List UInt8 → Option IdxVal}
    (hR : IdxRel names np mp) {n : String} (hv : mp (nameBytes n) = none) {v : IdxVal}
    (hnum : v.num = names.length) {p : BitVec 64} (hp : v.1 = p) {c : Nat}
    {np' : Nat → BitVec 64} (hnp : ∀ i < names.length, np' i = np i) (hnp' : np' names.length = p)
    {mp' : List UInt8 → Option IdxVal}
    (hmp : ∀ k, mp' k = if k = nameBytes n then some v else mp k) :
    IdxRel (names ++ [(n, c)]) np' mp' := by
  refine ⟨fun i hi => ?_, fun k w hk => ?_⟩
  · simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < names.length
    · rw [List.getElem_append_left hlt]
      obtain ⟨w, hw, hpw, hnw⟩ := hR.1 i hlt
      have hne : nameBytes names[i].1 ≠ nameBytes n := fun he => by rw [he, hv] at hw; cases hw
      exact ⟨w, by rw [hmp]; simp [hne, hw], by rw [hpw, hnp i hlt], hnw⟩
    · have hi' : i = names.length := by omega
      subst hi'
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      exact ⟨v, by rw [hmp]; simp, by rw [hp, hnp'], hnum⟩
  · rw [hmp] at hk
    split at hk
    · rename_i he
      subst he
      exact ⟨names.length, by simp, by simp⟩
    · obtain ⟨i, hi, he⟩ := hR.2 k w hk
      exact ⟨i, by simp; omega, by rw [List.getElem_append_left hi]; exact he⟩
/-- A witness hint whose name is among the names: its first occurrence's count up. -/
theorem numberStep_hit {names : List (String × Nat)} {printing : Bool} {hd : RHint} {n : String}
    (hn : hd.streamName = some n) (hs : names.findIdx (·.1 == n) < names.length) :
    numberStep (names, [], printing) hd =
      (names.modify (names.findIdx (·.1 == n)) (fun p ↦ (p.1, p.2 + 1)),
        [names.findIdx (·.1 == n)], printing) := by
  simp [numberStep, hn, hs]

/-- A witness hint whose name is new: the name pushed, popped once. -/
theorem numberStep_miss {names : List (String × Nat)} {printing : Bool} {hd : RHint} {n : String}
    (hn : hd.streamName = some n) (hs : names.findIdx (·.1 == n) = names.length) :
    numberStep (names, [], printing) hd = (names ++ [(n, 1)], [names.length], printing) := by
  simp only [numberStep, hn, hs, Nat.lt_irrefl, ite_false, List.nil_append, Prod.mk.injEq, and_true]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  rw [List.getElem_modify]
  simp only [List.length_modify, List.length_append, List.length_singleton] at h1
  by_cases hi : i < names.length
  · rw [List.getElem_append_left hi, List.getElem_append_left hi]; simp; omega
  · obtain rfl : i = names.length := by omega
    simp

/-- Any other hint: `NO_MARK`, the flag up for a print hint. -/
theorem numberStep_none {names : List (String × Nat)} {printing : Bool} {hd : RHint}
    (hn : hd.streamName = none) :
    numberStep (names, [], printing) hd = (names, [noMark], printing || hd.isPrint) := by
  simp [numberStep, hn]

end

end ProverX64V3Clmul.PlanNew
