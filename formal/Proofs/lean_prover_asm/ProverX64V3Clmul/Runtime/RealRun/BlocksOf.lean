module

public import ProverX64V3Clmul.Runtime.RealRun.Blocks
import ProverX64V3Clmul.Runtime.RealRun.Regions
import ProverX64V3Clmul.Runtime.RealRun.Pool

/-!
# What the checks of many regions give

`sepB_of`, `sepSelfB_of`: no byte is in a region of each list, or in two regions of one list. `setOf_iff`: membership. `holderOf_of`, `heldAll_of`: the block found is one of the list, and holds the region.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.X64
open ProverAsm.Statement.Commit.X64 (InRegions)

public section

variable {rs ts : List (BitVec 64 × Nat)} {q : BitVec 64}

theorem range_toNat {a : BitVec 64} {n : Nat} (hn : noWrapB a n = true) (h : InRange a n q) : a.toNat ≤ q.toNat ∧ q.toNat < a.toNat + n := by
  have hn : a.toNat + n ≤ 2 ^ 64 := of_decide_eq_true hn
  have h : (q - a).toNat < n := h
  have h1 := a.isLt; have h2 := q.isLt
  rw [BitVec.toNat_sub] at h
  omega

theorem sepGo_of : ∀ {l : List ((BitVec 64 × Nat) × Bool)} {e1 e2 : Nat}, sepGo l e1 e2 = true →
    (∀ x ∈ l, noWrapB x.1.1 x.1.2 = true ∧ (x.2 = true → e2 ≤ x.1.1.toNat) ∧ (x.2 = false → e1 ≤ x.1.1.toNat)) ∧
      ∀ x ∈ l, ∀ y ∈ l, x.2 = true → y.2 = false → x.1.1.toNat + x.1.2 ≤ y.1.1.toNat ∨ y.1.1.toNat + y.1.2 ≤ x.1.1.toNat
  | [], _, _, _ => ⟨fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil⟩
  | (r, true) :: l, e1, e2, h => by
    simp only [sepGo, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := (ite_eq_iff.mp h).resolve_right (by simp)
    obtain ⟨i1, i2⟩ := sepGo_of h2
    refine ⟨fun x hx ↦ ?_, fun x hx y hy tx ty ↦ ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨h1.1, fun _ ↦ h1.2, fun h ↦ absurd h (by simp)⟩
      · obtain ⟨a, b, c⟩ := i1 x hx
        exact ⟨a, b, fun h ↦ le_trans (le_max_left _ _) (c h)⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact absurd ty (by simp)
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact .inl (le_trans (le_max_right _ _) ((i1 y hy).2.2 ty))
        · exact i2 x hx y hy tx ty
  | (r, false) :: l, e1, e2, h => by
    simp only [sepGo, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := (ite_eq_iff.mp h).resolve_right (by simp)
    obtain ⟨i1, i2⟩ := sepGo_of h2
    refine ⟨fun x hx ↦ ?_, fun x hx y hy tx ty ↦ ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨h1.1, fun h ↦ absurd h (by simp), fun _ ↦ h1.2⟩
      · obtain ⟨a, b, c⟩ := i1 x hx
        exact ⟨a, fun h ↦ le_trans (le_max_left _ _) (b h), c⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact absurd tx (by simp)
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact .inr (le_trans (le_max_right _ _) ((i1 x hx).2.1 tx))
        · exact i2 x hx y hy tx ty

/-- No byte is in a region of each list. -/
theorem sepB_of (h : sepB rs ts = true) (h1 : InRegions rs q) : ¬ InRegions ts q := by
  rintro ⟨t, ht, hqt⟩
  obtain ⟨r, hr, hqr⟩ := h1
  obtain ⟨i1, i2⟩ := sepGo_of h
  have mem : ∀ {b : BitVec 64 × Nat} {t : Bool}, (b, t) ∈ rs.map (·, true) ++ ts.map (·, false) → InRange b.1 b.2 q →
      (b, t) ∈ ((rs.map (·, true) ++ ts.map (·, false)).filter fun x ↦ decide (0 < x.1.2)).mergeSort fun x y ↦ decide (x.1.1.toNat ≤ y.1.1.toNat) := fun hb hq ↦
    (List.mergeSort_perm _ _).mem_iff.mpr (List.mem_filter.mpr ⟨hb, decide_eq_true (Nat.lt_of_le_of_lt (Nat.zero_le _) hq)⟩)
  have m1 := mem (List.mem_append_left _ (List.mem_map.mpr ⟨r, hr, rfl⟩)) hqr
  have m2 := mem (List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩)) hqt
  have e1 := range_toNat (i1 _ m1).1 hqr
  have e2 := range_toNat (i1 _ m2).1 hqt
  have := i2 _ m1 _ m2 rfl rfl
  simp only at this e1 e2
  omega

theorem sepSelfGo_of : ∀ {l : List (BitVec 64 × Nat)} {e : Nat}, sepSelfGo l e = true →
    (∀ x ∈ l, noWrapB x.1 x.2 = true ∧ e ≤ x.1.toNat) ∧ l.Pairwise fun x y ↦ x.1.toNat + x.2 ≤ y.1.toNat
  | [], _, _ => ⟨fun _ h ↦ absurd h List.not_mem_nil, .nil⟩
  | r :: l, e, h => by
    simp only [sepSelfGo, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := (ite_eq_iff.mp h).resolve_right (by simp)
    obtain ⟨i1, i2⟩ := sepSelfGo_of h2
    refine ⟨fun x hx ↦ ?_, List.pairwise_cons.mpr ⟨fun x hx ↦ (i1 x hx).2, i2⟩⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h1
    · exact ⟨(i1 x hx).1, by have := (i1 x hx).2; omega⟩

/-- Two regions of the list, at different places of it, have no byte in common. -/
theorem sepSelfB_of (h : sepSelfB rs = true) : rs.Pairwise fun a b ↦ ∀ q, InRange a.1 a.2 q → ¬ InRange b.1 b.2 q := by
  obtain ⟨i1, i2⟩ := sepSelfGo_of h
  have sym : ∀ {a b : BitVec 64 × Nat}, (∀ q, InRange a.1 a.2 q → ¬ InRange b.1 b.2 q) → ∀ q, InRange b.1 b.2 q → ¬ InRange a.1 a.2 q := fun h q hb ha ↦ h q ha hb
  have key := (i2.imp_of_mem (S := fun a b : BitVec 64 × Nat ↦ ∀ q, InRange a.1 a.2 q → ¬ InRange b.1 b.2 q) fun {a b} ha hb hab q hqa hqb ↦ by
    have e1 := range_toNat (i1 _ ha).1 hqa
    have e2 := range_toNat (i1 _ hb).1 hqb
    omega)
  have p := ((List.mergeSort_perm _ _).pairwise_iff (R := fun a b : BitVec 64 × Nat ↦ ∀ q, InRange a.1 a.2 q → ¬ InRange b.1 b.2 q) sym).mp key
  rw [List.pairwise_filter] at p
  exact p.imp fun {a b} hab q ha hb ↦ hab (decide_eq_true (Nat.lt_of_le_of_lt (Nat.zero_le _) ha)) (decide_eq_true (Nat.lt_of_le_of_lt (Nat.zero_le _) hb)) q ha hb

theorem keyOf_inj {a b : BitVec 64 × Nat} (h : keyOf a = keyOf b) : a = b := by
  simp only [keyOf, Prod.mk.injEq] at h
  exact Prod.ext (BitVec.eq_of_toNat_eq h.1) h.2

theorem setOf_iff {b : BitVec 64 × Nat} : (setOf rs).contains (keyOf b) = true ↔ b ∈ rs := by
  rw [setOf, Std.HashSet.contains_ofList, List.contains_iff_mem, List.mem_map]
  exact ⟨fun ⟨_, ha, e⟩ ↦ keyOf_inj e ▸ ha, fun h ↦ ⟨b, h, rfl⟩⟩

/-- The block found is one of the array's, and holds the region. -/
theorem holderOf_of {live : Array (BitVec 64 × Nat)} {r b : BitVec 64 × Nat} (h : holderOf live r = some b) :
    b ∈ live ∧ b.1.toNat ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ b.1.toNat + b.2 := by
  simp only [holderOf] at h
  split at h
  · simp at h
  · obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · next hc => exact Option.some.inj h ▸ ⟨Array.mem_of_getElem? hx, hc⟩
    · simp at h

theorem heldAll_of {s : Stop} (h : heldAllB s rs = true) {r : BitVec 64 × Nat} (hr : r ∈ rs) :
    ∃ b ∈ s.liveBV.getD [], b.1.toNat ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ b.1.toNat + b.2 := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp h r hr)
  obtain ⟨h1, h2⟩ := holderOf_of hb
  exact ⟨b, (List.mergeSort_perm _ _).mem_iff.mp (List.mem_toArray.mp h1), h2⟩

end

end ProverX64V3Clmul.Runtime.RealRun
