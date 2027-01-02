import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.Table
import ProverX64V3Clmul.Shim.ProveJoin.BusTables.WholeTarget
import ProverAsm.Heavy

/-!
# The blocks that the drops after the table sumcheck free

The texts name the blocks that a drop frees by their addresses (`vecFree`, `vecVecFree`). Here they get the form of the walks: `inputs_split` for the twelve `Vec`s of the six inputs, `columns_split` for a `Vec` of `Vec`s.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.LateClaims

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Shim.ProveJoin.BusTables ProverX64V3Clmul.Shim.ProveJoin.Rows
open ProverX64V3Clmul.DropGlue (vecFree vecVecFree vecVecReads arrayFree ptrOf VecOk)
open ProverAsm.Model.End (fieldOf)
open ProverAsm.Bus.X64.BodyKit (inRange_lt')

section
variable {d : DataMem}

theorem word_field {a : BitVec 64} {k : Nat} (h : ∀ i < 8, (d.get? (a + BitVec.ofNat 64 (8 * k + i))).isSome) : WordAt d (a + BitVec.ofNat 64 (8 * k)) 8 (fieldOf d a k) :=
  ⟨fun i hi ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h i hi, rfl⟩

theorem field_lt (d : DataMem) (a : BitVec 64) (k : Nat) : fieldOf d a k < 2 ^ 64 := Nat.lt_of_lt_of_le (wordOf_lt_pow d _ 8) (by decide)

/-- **The blocks of a row of `Vec`s**, by the addresses that their drops free. -/
theorem vecs_split {p : BitVec 64} : ∀ (os : List Nat) (l : List (BitVec 64 × Nat)), (∀ o ∈ os, ∀ i < 16, (d.get? (p + BitVec.ofNat 64 (o + i))).isSome) → l.map (·.1) = os.flatMap (fun o ↦ vecFree d (p + BitVec.ofNat 64 o)) →
    ∃ bs : List (Option (BitVec 64 × Nat)), bs.length = os.length ∧ blocksOf bs = l ∧ ∀ (i o : Nat) (b : Option (BitVec 64 × Nat)), os[i]? = some o → bs[i]? = some b → VecIs d p o b
  | [], l, _, h => ⟨[], rfl, (List.map_eq_nil_iff.mp h).symm, fun i o b hi ↦ by simp at hi⟩
  | o :: os, l, hm, h => by
    rw [List.flatMap_cons] at h
    obtain ⟨l1, l2, rfl, h1, h2⟩ := List.map_eq_append_iff.mp h
    obtain ⟨bs, e1, e2, e3⟩ := vecs_split os l2 (fun o ho ↦ hm o (List.mem_cons_of_mem _ ho)) h2
    have hm0 := hm o List.mem_cons_self
    have w0 : WordAt d (p + BitVec.ofNat 64 o) 8 (fieldOf d (p + BitVec.ofNat 64 o) 0) := by
      have := word_field (a := p + BitVec.ofNat 64 o) (d := d) (k := 0) fun i hi ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hm0 _ (by omega)
      simpa using this
    have w1 : WordAt d (p + BitVec.ofNat 64 (o + 8)) 8 (fieldOf d (p + BitVec.ofNat 64 o) 1) := by
      have := word_field (a := p + BitVec.ofNat 64 o) (d := d) (k := 1) fun i hi ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hm0 _ (by omega)
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this
    have key : ∃ b : Option (BitVec 64 × Nat), b.toList = l1 ∧ VecIs d p o b := by
      have f0 := field_lt d (p + BitVec.ofNat 64 o) 0
      have f1 := field_lt d (p + BitVec.ofNat 64 o) 1
      have t0 : (BitVec.ofNat 64 (fieldOf d (p + BitVec.ofNat 64 o) 0)).toNat = fieldOf d (p + BitVec.ofNat 64 o) 0 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt f0]
      have t1 : (BitVec.ofNat 64 (fieldOf d (p + BitVec.ofNat 64 o) 1)).toNat = fieldOf d (p + BitVec.ofNat 64 o) 1 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt f1]
      have v0 := w0; rw [← t0] at v0
      have v1 := w1; rw [← t1] at v1
      unfold vecFree at h1
      by_cases h0 : fieldOf d (p + BitVec.ofNat 64 o) 0 = 0
      · rw [ite_eq_left h0] at h1
        exact ⟨none, (List.map_eq_nil_iff.mp h1).symm, BitVec.ofNat 64 (fieldOf d (p + BitVec.ofNat 64 o) 0), BitVec.ofNat 64 (fieldOf d (p + BitVec.ofNat 64 o) 1), v0, v1, .inl ⟨by rw [h0]; rfl, rfl⟩⟩
      · rw [ite_eq_right h0] at h1
        obtain ⟨⟨x, n⟩, rfl⟩ : ∃ c, l1 = [c] := List.length_eq_one_iff.mp (by simpa using congrArg List.length h1)
        obtain rfl : x = ptrOf d (p + BitVec.ofNat 64 o) 1 := by simpa using h1
        exact ⟨some (_, n), rfl, BitVec.ofNat 64 (fieldOf d (p + BitVec.ofNat 64 o) 0), BitVec.ofNat 64 (fieldOf d (p + BitVec.ofNat 64 o) 1), v0, v1, .inr ⟨fun hx ↦ h0 (by rw [← t0, hx]; rfl), n, rfl⟩⟩
    obtain ⟨b, hb, hv⟩ := key
    refine ⟨b :: bs, congrArg (· + 1) e1, by show b.toList ++ blocksOf bs = _; rw [hb, e2], fun i o' b' hi hb' ↦ ?_⟩
    cases i with
    | zero =>
      obtain rfl := Option.some.inj hi
      obtain rfl := Option.some.inj hb'
      exact hv
    | succ i => exact e3 i o' b' hi hb'

/-- The places of the twelve `Vec`s. -/
theorem input_places (f : Nat → List (BitVec 64)) : ((List.range 12).map inputOff).flatMap f = (List.range 6).flatMap fun t ↦ f (96 * t) ++ f (96 * t + 24) := by
  simp [List.range, List.range.loop, inputOff]

/-- **The twelve `Vec`s of the six inputs at `p`.** -/
theorem inputs_split {p : BitVec 64} {l : List (BitVec 64 × Nat)} (hm : ∀ i < 576, (d.get? (p + BitVec.ofNat 64 i)).isSome)
    (h : l.map (·.1) = (List.range 6).flatMap fun t ↦ vecFree d (off p (ProverAsm.Statement.Bus.tableInputBytes * t)) ++ vecFree d (off p (ProverAsm.Statement.Bus.tableInputBytes * t + 24))) :
    ∃ bs : List (Option (BitVec 64 × Nat)), bs.length = 12 ∧ blocksOf bs = l ∧ ∀ i b, bs[i]? = some b → VecIs d p (inputOff i) b := by
  obtain ⟨bs, e1, e2, e3⟩ := vecs_split (d := d) (p := p) ((List.range 12).map inputOff) l (fun o ho i hi ↦ by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ho
    have := List.mem_range.mp hj
    have h1 : inputOff j + i < 576 := by show 96 * (j / 2) + 24 * (j % 2) + i < 576; omega
    exact hm _ h1) (h.trans (input_places fun o ↦ vecFree d (p + BitVec.ofNat 64 o)).symm)
  rw [List.length_map, List.length_range] at e1
  refine ⟨bs, e1, e2, fun i b hb ↦ ?_⟩
  have hi : i < 12 := e1 ▸ (List.getElem?_eq_some_iff.mp hb).1
  refine e3 i (inputOff i) b ?_ hb
  rw [List.getElem?_map, List.getElem?_range hi]
  rfl

variable [Kraken.Labels] {m0 : MachineData}

/-- **A `Vec` of `Vec`s at the word `o` of the frame**, by the addresses that its drop frees, `l` their blocks. -/
theorem columns_split {o : Nat} {l : List (BitVec 64 × Nat)} (hf : ∀ i < 24, (d.get? (fr m0 (o + i))).isSome) (h : l.map (·.1) = vecVecFree d (fr m0 o)) (hok : VecOk d (fr m0 o))
    (hr : ∀ r ∈ vecVecReads d (fr m0 o), ∃ c : BitVec 64 × Nat, Shim.Drop.Within r.1 r.2 c.1 c.2 ∧ (∀ i < c.2, (d.get? (c.1 + BitVec.ofNat 64 i)).isSome) ∧ ∀ z, (r.1, z) ∈ l → c = (r.1, z)) :
    ∃ cap ptr es ob, VecVecIs d m0 o cap ptr es ob ∧ l = blocksOf es ++ ob.toList := by
  have f0 := field_lt d (fr m0 o) 0
  have f1 := field_lt d (fr m0 o) 1
  have f2 := field_lt d (fr m0 o) 2
  have t0 : (BitVec.ofNat 64 (fieldOf d (fr m0 o) 0)).toNat = fieldOf d (fr m0 o) 0 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt f0]
  have w : ∀ k < 3, WordAt d (fr m0 (o + 8 * k)) 8 (fieldOf d (fr m0 o) k) := fun k hk ↦ by
    rw [fr_add]
    exact word_field fun i hi ↦ by rw [← fr_add]; exact hf _ (by omega)
  have hptr : (ptrOf d (fr m0 o) 1).toNat = fieldOf d (fr m0 o) 1 := by unfold ptrOf; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt f1]
  unfold vecVecFree arrayFree at h
  obtain ⟨l1, l2, rfl, h1, h2⟩ := List.map_eq_append_iff.mp h
  have h1' : l1.map (·.1) = ((List.range (fieldOf d (fr m0 o) 2)).map (24 * ·)).flatMap fun o' ↦ vecFree d (ptrOf d (fr m0 o) 1 + BitVec.ofNat 64 o') := by rw [h1, List.flatMap_map]
  have outer : ∃ ob : Option (BitVec 64 × Nat), ob.toList = l2 ∧ (BitVec.ofNat 64 (fieldOf d (fr m0 o) 0) = 0 ∧ ob = none ∨ BitVec.ofNat 64 (fieldOf d (fr m0 o) 0) ≠ 0 ∧ ∃ z, ob = some (ptrOf d (fr m0 o) 1, z)) := by
    unfold vecFree at h2
    by_cases h0 : fieldOf d (fr m0 o) 0 = 0
    · rw [ite_eq_left h0] at h2
      exact ⟨none, (List.map_eq_nil_iff.mp h2).symm, .inl ⟨by rw [h0]; rfl, rfl⟩⟩
    · rw [ite_eq_right h0] at h2
      obtain ⟨⟨x, n⟩, rfl⟩ : ∃ c, l2 = [c] := List.length_eq_one_iff.mp (by simpa using congrArg List.length h2)
      obtain rfl : x = ptrOf d (fr m0 o) 1 := by simpa using h2
      exact ⟨some (_, n), rfl, .inr ⟨fun hx ↦ h0 (by rw [← t0, hx]; rfl), n, rfl⟩⟩
  obtain ⟨ob, rfl, ho⟩ := outer
  -- the own block has the elements' headers
  have room : fieldOf d (fr m0 o) 2 ≠ 0 → ∃ z, ob = some (ptrOf d (fr m0 o) 1, z) ∧ 24 * fieldOf d (fr m0 o) 2 ≤ z ∧ ∀ i < z, (d.get? (ptrOf d (fr m0 o) 1 + BitVec.ofNat 64 i)).isSome := fun hn ↦ by
    have hc : fieldOf d (fr m0 o) 0 ≠ 0 := by unfold VecOk at hok; omega
    obtain ⟨-, z, rfl⟩ := ho.resolve_left fun hx ↦ hc (by rw [← t0, hx.1]; rfl)
    obtain ⟨c, ⟨c1, c2⟩, c3, c4⟩ := hr (ptrOf d (fr m0 o) 1, 24 * fieldOf d (fr m0 o) 2) (by unfold vecVecReads; rw [ite_eq_right hn]; exact List.mem_singleton.mpr rfl)
    obtain rfl := c4 z (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    exact ⟨z, rfl, by simp only at c1 c2; omega, c3⟩
  obtain ⟨es, e1, e2, e3⟩ := vecs_split (d := d) (p := ptrOf d (fr m0 o) 1) _ l1 (fun o' ho' i hi ↦ by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ho'
    have hj := List.mem_range.mp hj
    obtain ⟨z, -, hz, hmz⟩ := room (by omega)
    exact hmz _ (by omega)) h1'
  rw [List.length_map, List.length_range] at e1
  refine ⟨BitVec.ofNat 64 (fieldOf d (fr m0 o) 0), ptrOf d (fr m0 o) 1, es, ob, ⟨by rw [t0]; exact w 0 (by omega), by rw [hptr]; exact w 1 (by omega), by rw [e1]; exact w 2 (by omega), fun i b hb ↦ e3 i _ b ?_ hb, ho, fun h0 ↦ ?_⟩, by rw [e2]⟩
  · have hi := (List.getElem?_eq_some_iff.mp hb).1
    rw [e1] at hi
    simp [hi]
  · obtain ⟨z, h1, h2, -⟩ := room fun hx ↦ h0 (List.length_eq_zero_iff.mp (e1.trans hx))
    exact ⟨z, h1, by rw [e1]; exact h2⟩

end

/-- The blocks of a list, and the others. -/
theorem perm_rest {α : Type} [DecidableEq α] {l l' : List α} (h : l.Nodup) (h' : l'.Nodup) (hs : ∀ c ∈ l', c ∈ l) : l.Perm (l' ++ l.filter (· ∉ l')) := by
  refine (List.perm_ext_iff_of_nodup h (List.nodup_append.mpr ⟨h', h.filter _, fun a ha b hb e ↦ ?_⟩)).mpr fun a ↦ ?_
  · subst e
    simpa [ha] using (List.mem_filter.mp hb).2
  · rw [List.mem_append, List.mem_filter]
    by_cases ha : a ∈ l'
    · simp [ha, hs a ha]
    · simp [ha]

#guard_axioms inputs_split
#guard_axioms columns_split

end ProverX64V3Clmul.Shim.ProveJoin.LateClaims
