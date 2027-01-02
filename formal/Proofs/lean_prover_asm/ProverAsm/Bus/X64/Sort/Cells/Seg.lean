module

public import ProverAsm.Bus.X64.Sort.Cells.Ev
public import ProverAsm.Model.Sort.Order
import ProverAsm.Heavy

/-!
# The words of a sort as lists

`seg M mk lo n`: the values of `n` cells from number `lo`. `Srt K`: sorted by the keys `K`, equal keys by address. `Stb K`: equal keys stand in the order of their addresses, as they do before a stable sort. Every sort of the family
takes a segment with `Stb` to a permutation with `Srt`.
-/

namespace ProverAsm.Bus.X64.Sort.Cells

@[expose] public section

/-- The values of `n` cells from number `lo`. -/
def seg (M : Loc → BitVec 64) (mk : Nat → Loc) (lo n : Nat) : List (BitVec 64) := (List.range n).map fun i ↦ M (mk (lo + i))

/-- The order by the keys, equal keys by address. -/
def Lt' (K : BitVec 64 → BitVec 64) (x y : BitVec 64) : Prop := (K x).toNat < (K y).toNat ∨ (K x).toNat = (K y).toNat ∧ x.toNat < y.toNat

/-- Equal keys are in the order of their addresses. -/
def Ord (K : BitVec 64 → BitVec 64) (x y : BitVec 64) : Prop := (K x).toNat = (K y).toNat → x.toNat < y.toNat

abbrev Srt (K : BitVec 64 → BitVec 64) (l : List (BitVec 64)) : Prop := l.Pairwise (Lt' K)
abbrev Stb (K : BitVec 64 → BitVec 64) (l : List (BitVec 64)) : Prop := l.Pairwise (Ord K)

end

public section

variable {K : BitVec 64 → BitVec 64} {M M' : Loc → BitVec 64} {mk : Nat → Loc} {lo n n' : Nat} {l l' r r' : List (BitVec 64)}

theorem seg_length : (seg M mk lo n).length = n := by simp [seg]

theorem seg_get {i : Nat} (h : i < (seg M mk lo n).length) : (seg M mk lo n)[i] = M (mk (lo + i)) := by simp [seg]

theorem seg_eq (hl : l.length = n) (h : ∀ i (h : i < l.length), M (mk (lo + i)) = l[i]) : seg M mk lo n = l :=
  List.ext_getElem (by rw [seg_length, hl]) fun i h1 h2 ↦ by rw [seg_get, h i h2]

theorem seg_congr (h : ∀ i < n, M' (mk (lo + i)) = M (mk (lo + i))) : seg M' mk lo n = seg M mk lo n :=
  List.map_congr_left fun i hi ↦ h i (List.mem_range.mp hi)

theorem seg_add : seg M mk lo (n + n') = seg M mk lo n ++ seg M mk (lo + n) n' := by
  simp only [seg, List.range_add, List.map_append, List.map_map]
  congr 1
  exact List.map_congr_left fun i _ ↦ by simp only [Function.comp, Nat.add_assoc]

theorem Srt.stb (h : Srt K l) : Stb K l := h.imp fun h e ↦ by unfold Lt' at h; omega

/-- A sorted list by the keys alone. -/
theorem Srt.key (h : Srt K l) : l.Pairwise fun x y ↦ (K x).toNat ≤ (K y).toNat := h.imp fun h ↦ by unfold Lt' at h; omega

/-- Of two parts, each in any other order. -/
theorem stb_append (h : Stb K (l ++ r)) (pl : l'.Perm l) (pr : r'.Perm r) (hl : Stb K l') (hr : Stb K r') : Stb K (l' ++ r') := by
  obtain ⟨-, -, h3⟩ := List.pairwise_append.mp h
  exact List.pairwise_append.mpr ⟨hl, hr, fun x hx y hy ↦ h3 x (pl.subset hx) y (pr.subset hy)⟩

/-- **The merge of two sorted parts of a stable list** is sorted, and a permutation of it. -/
theorem merge_srt (h : Stb K (l ++ r)) (hl : Srt K l) (hr : Srt K r) :
    let M := l.merge r fun x y ↦ decide ((K x).toNat ≤ (K y).toNat)
    Srt K M ∧ M.Perm (l ++ r) := by
  refine ⟨?_, List.merge_perm_append _⟩
  obtain ⟨-, -, hx⟩ := List.pairwise_append.mp h
  induction l generalizing r with
  | nil => simpa using hr
  | cons x l ihl =>
    induction r with
    | nil => simpa using hl
    | cons y r ihr =>
      have hl' := List.pairwise_cons.mp hl
      have hr' := List.pairwise_cons.mp hr
      rw [List.cons_merge_cons]
      split
      · rename_i hle
        have hle := of_decide_eq_true hle
        refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, ihl (List.pairwise_append.mpr ⟨hl'.2.imp fun h e ↦ by unfold Lt' at h; omega, Srt.stb hr, fun a ha b hb ↦ hx a (List.mem_cons_of_mem _ ha) b hb⟩) hl'.2 hr fun a ha b hb ↦ hx a (List.mem_cons_of_mem _ ha) b hb⟩
        rcases List.mem_append.mp ((List.merge_perm_append _).subset hz) with hz | hz
        · exact hl'.1 z hz
        · have h1 := hx x List.mem_cons_self z hz
          have h2 : (K y).toNat ≤ (K z).toNat := by
            rcases List.mem_cons.mp hz with rfl | hz
            · exact Nat.le_refl _
            · have := hr'.1 z hz; unfold Lt' at this; omega
          unfold Ord at h1; unfold Lt'; omega
      · rename_i hle
        have hle : ¬(K x).toNat ≤ (K y).toNat := fun h ↦ hle (decide_eq_true h)
        refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, ihr (List.pairwise_append.mpr ⟨Srt.stb hl, Srt.stb hr'.2, fun a ha b hb ↦ hx a ha b (List.mem_cons_of_mem _ hb)⟩) hr'.2 fun a ha b hb ↦ hx a ha b (List.mem_cons_of_mem _ hb)⟩
        rcases List.mem_append.mp ((List.merge_perm_append _).subset hz) with hz | hz
        · rcases List.mem_cons.mp hz with rfl | hz
          · unfold Lt'; omega
          · have := hl'.1 z hz; unfold Lt' at this ⊢; omega
        · exact hr'.1 z hz

/-- **The result is the stable sort** of the list that was increasing. -/
theorem srt_stableSort {ps : List (BitVec 64)} (hi : ps.Pairwise fun x y ↦ x.toNat < y.toNat) (hp : l.Perm ps) (hs : Srt K l) : l = ProverAsm.Model.Sort.stableSort (fun x ↦ (K x).toNat) ps :=
  ProverAsm.Model.Sort.eq_stableSort (α := BitVec 64) (key := fun x ↦ (K x).toNat) (T := fun x y ↦ x.toNat < y.toNat) (fun _ _ h ↦ by omega) hi hp hs

/-- **A stable partition**: the parts of a stable list are stable. -/
theorem Stb.filter (h : Stb K l) (q : BitVec 64 → Bool) : Stb K (l.filter q) := List.Pairwise.filter q h

/-- Sorted parts whose keys do not cross. -/
theorem srt_append (hl : Srt K l) (hr : Srt K r) (h : ∀ x ∈ l, ∀ y ∈ r, (K x).toNat < (K y).toNat) : Srt K (l ++ r) :=
  List.pairwise_append.mpr ⟨hl, hr, fun x hx y hy ↦ .inl (h x hx y hy)⟩

end

#guard_axioms merge_srt
#guard_axioms srt_stableSort

end ProverAsm.Bus.X64.Sort.Cells
