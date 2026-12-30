module

public import Elf.X64.HostExt
import all Elf.X64.HostExt

/-!
# The flag on read-only tables refuses no layout that passes without it

A layout that passes `X64ElfLayout.structuralOk` with `X64ElfSpec.shareRodata` off has, with it on, the same sections
in the same order (`sortedSections_share`). So the host's program and sizes, the verdict on each file and its message are
the same (`structuralOk_share`, `verifyX64Elf_share`).

This covers tables of no bytes, tables at one address and tables that touch. `insertTable` and `insertByVaddr` both put
an equal address in list order, and a table that ends at or before the next one is never cut.
-/

namespace NativeRustcX64.BinaryBridge

open Kraken NativeRustc.ElfWitness NativeRustcX64

public section

/-! ## Sorting by address -/

private abbrev Sorted {I C : Type} (xs : List (FlatSec I C)) : Prop := xs.Pairwise (·.vaddr ≤ ·.vaddr)

private theorem mem_insertByVaddr {I C : Type} {s t : FlatSec I C} {xs : List (FlatSec I C)} :
    t ∈ insertByVaddr s xs ↔ t = s ∨ t ∈ xs :=
  (insertByVaddr_perm s xs).mem_iff.trans List.mem_cons

private theorem insertByVaddr_sorted {I C : Type} (s : FlatSec I C) :
    ∀ {xs : List (FlatSec I C)}, Sorted xs → Sorted (insertByVaddr s xs)
  | [], _ => List.pairwise_singleton _ _
  | x :: xs, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    unfold insertByVaddr
    split
    · next hle =>
      refine .cons (fun t ht => ?_) h
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hle
      · exact Nat.le_trans hle (h1 t ht)
    · next hle =>
      refine .cons (fun t ht => ?_) (insertByVaddr_sorted s h2)
      rcases mem_insertByVaddr.mp ht with rfl | ht
      · omega
      · exact h1 t ht

private theorem insertByVaddr_front {I C : Type} {s : FlatSec I C} :
    ∀ {xs : List (FlatSec I C)}, (∀ x ∈ xs, s.vaddr ≤ x.vaddr) → insertByVaddr s xs = s :: xs
  | [], _ => rfl
  | x :: _, h => by
    unfold insertByVaddr
    exact ite_eq_left (h x List.mem_cons_self)

private theorem insertByVaddr_sublist {I C : Type} (s : FlatSec I C) {xs ys : List (FlatSec I C)} (h : xs.Sublist ys) :
    Sorted ys → (insertByVaddr s xs).Sublist (insertByVaddr s ys) := by
  induction h with
  | slnil => exact fun _ => .refl _
  | @cons xs ys y h ih =>
    intro hs
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hs
    by_cases hle : s.vaddr ≤ y.vaddr
    · rw [insertByVaddr_front fun x hx => Nat.le_trans hle (h1 x (h.subset hx)), insertByVaddr, ite_eq_left hle]
      exact (h.cons y).cons_cons s
    · rw [insertByVaddr.eq_def s (y :: ys)]
      simp only [ite_eq_right hle]
      exact (ih h2).cons y
  | @cons_cons xs ys y h ih =>
    intro hs
    rw [insertByVaddr, insertByVaddr]
    split
    · exact (h.cons_cons y).cons_cons s
    · exact (ih (List.pairwise_cons.mp hs).2).cons_cons y

/-- Two insertions of different addresses commute. -/
private theorem insertByVaddr_comm {I C : Type} {s t : FlatSec I C} (h : s.vaddr < t.vaddr) :
    ∀ xs : List (FlatSec I C), insertByVaddr s (insertByVaddr t xs) = insertByVaddr t (insertByVaddr s xs)
  | [] => by simp [insertByVaddr, Nat.le_of_lt h, Nat.not_le.mpr h]
  | x :: xs => by
    have ih := insertByVaddr_comm h xs
    by_cases h1 : t.vaddr ≤ x.vaddr
    · simp [insertByVaddr, h1, Nat.le_of_lt h, Nat.not_le.mpr h, Nat.le_trans (Nat.le_of_lt h) h1]
    · by_cases h2 : s.vaddr ≤ x.vaddr
      · simp [insertByVaddr, h1, h2, Nat.not_le.mpr h]
      · simp [insertByVaddr, h1, h2, ih]

private theorem sortByVaddr_append {I C : Type} (ys : List (FlatSec I C)) :
    ∀ xs : List (FlatSec I C), sortByVaddr (xs ++ ys) = xs.foldr insertByVaddr (sortByVaddr ys)
  | [] => rfl
  | x :: xs => congrArg (insertByVaddr x) (sortByVaddr_append ys xs)

private theorem foldr_insertByVaddr {I C : Type} (zs : List (FlatSec I C)) (t : FlatSec I C) :
    ∀ xs : List (FlatSec I C),
      (insertByVaddr t xs).foldr insertByVaddr zs = insertByVaddr t (xs.foldr insertByVaddr zs)
  | [] => rfl
  | x :: xs => by
    by_cases h : t.vaddr ≤ x.vaddr
    · rw [show insertByVaddr t (x :: xs) = t :: x :: xs from ite_eq_left h]
      rfl
    · rw [show insertByVaddr t (x :: xs) = x :: insertByVaddr t xs from ite_eq_right h, List.foldr_cons,
        foldr_insertByVaddr zs t xs, List.foldr_cons]
      exact insertByVaddr_comm (by omega) _

/-- Sorting a part of the list first changes nothing: sections at one address keep their order. -/
private theorem foldr_sortByVaddr {I C : Type} (zs : List (FlatSec I C)) :
    ∀ xs : List (FlatSec I C), (sortByVaddr xs).foldr insertByVaddr zs = xs.foldr insertByVaddr zs
  | [] => rfl
  | x :: xs => (foldr_insertByVaddr zs x _).trans (congrArg (insertByVaddr x) (foldr_sortByVaddr zs xs))

private theorem sortByVaddr_mid {I C : Type} (xs ys zs : List (FlatSec I C)) :
    sortByVaddr (xs ++ (sortByVaddr ys ++ zs)) = sortByVaddr (xs ++ (ys ++ zs)) := by
  simp only [sortByVaddr_append, foldr_sortByVaddr]

private theorem sortByVaddr_sorted {I C : Type} : ∀ xs : List (FlatSec I C), Sorted (sortByVaddr xs)
  | [] => .nil
  | x :: xs => insertByVaddr_sorted x (sortByVaddr_sorted xs)

private theorem foldr_sorted {I C : Type} {zs : List (FlatSec I C)} (hz : Sorted zs) :
    ∀ xs : List (FlatSec I C), Sorted (xs.foldr insertByVaddr zs)
  | [] => hz
  | x :: xs => insertByVaddr_sorted x (foldr_sorted hz xs)

private theorem sublist_insertByVaddr {I C : Type} (s : FlatSec I C) :
    ∀ xs : List (FlatSec I C), xs.Sublist (insertByVaddr s xs)
  | [] => List.nil_sublist _
  | x :: xs => by
    unfold insertByVaddr
    split
    · exact List.sublist_cons_self _ _
    · exact (sublist_insertByVaddr s xs).cons_cons x

private theorem sublist_foldr {I C : Type} (zs : List (FlatSec I C)) :
    ∀ xs : List (FlatSec I C), zs.Sublist (xs.foldr insertByVaddr zs)
  | [] => .refl _
  | x :: xs => (sublist_foldr zs xs).trans (sublist_insertByVaddr x _)

private theorem sort_sublist_foldr {I C : Type} {zs : List (FlatSec I C)} (hz : Sorted zs) :
    ∀ xs : List (FlatSec I C), (sortByVaddr xs).Sublist (xs.foldr insertByVaddr zs)
  | [] => List.nil_sublist _
  | x :: xs => insertByVaddr_sublist x (sort_sublist_foldr hz xs) (foldr_sorted hz xs)

private theorem sort_mid_sublist {I C : Type} (xs ys zs : List (FlatSec I C)) :
    (sortByVaddr ys).Sublist (sortByVaddr (xs ++ (ys ++ zs))) := by
  rw [sortByVaddr_append, sortByVaddr_append]
  exact (sort_sublist_foldr (sortByVaddr_sorted zs) ys).trans
    (sublist_foldr _ xs)

/-! ## Tables that share no byte are not cut -/

/-- The section of a table with all its bytes. -/
private abbrev wholeSec (t : (_root_.Label × List UInt8) × Nat) : FlatSec Instr ConstExpr :=
  x64RodataFlatSec t.1.1 t.1.2 t.2

private theorem map_insertTable (t : (_root_.Label × List UInt8) × Nat) :
    ∀ us : List ((_root_.Label × List UInt8) × Nat),
      (insertTable t us).map wholeSec = insertByVaddr (wholeSec t) (us.map wholeSec)
  | [] => rfl
  | u :: us => by
    unfold insertTable
    rw [List.map_cons, insertByVaddr]
    by_cases h : t.2 ≤ u.2
    · rw [ite_eq_left h, ite_eq_left (show (wholeSec t).vaddr ≤ (wholeSec u).vaddr from h)]
      rfl
    · rw [ite_eq_right h, ite_eq_right (show ¬ (wholeSec t).vaddr ≤ (wholeSec u).vaddr from h), List.map_cons, map_insertTable t us]

private theorem map_sortTables :
    ∀ ts : List ((_root_.Label × List UInt8) × Nat),
      (ts.foldr insertTable []).map wholeSec = sortByVaddr (ts.map wholeSec)
  | [] => rfl
  | t :: ts => (map_insertTable t _).trans (congrArg (insertByVaddr (wholeSec t)) (map_sortTables ts))

private theorem cutTables_apart :
    ∀ (us : List ((_root_.Label × List UInt8) × Nat)) (l : _root_.Label) (c : List UInt8) (a : Nat),
      ((((l, c), a) :: us).map wholeSec).Pairwise (fun s t => s.vaddr + s.byteLen ≤ t.vaddr) →
      x64CutTables l c a us = (((l, c), a) :: us).map wholeSec
  | [], _, _, _, _ => rfl
  | ((l', bs), a') :: us, l, c, a, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    have hle : a + c.length ≤ a' := h1 _ List.mem_cons_self
    unfold x64CutTables
    simp only [List.drop_eq_nil_of_le (show c.length ≤ a' - a by omega), List.isPrefixOf_nil_left, ite_true,
      List.take_of_length_le (show c.length ≤ a' - a by omega)]
    rw [cutTables_apart us l' bs a' h2]
    rfl

/-! ## The flag on a layout that passes without it -/

variable {spec : X64ElfSpec} {lay : X64ElfLayout}

/-- **A layout that passes without the flag has the same sections, in the same order, with it.** -/
theorem X64ElfLayout.sortedSections_share (h : spec.shareRodata = false) (hst : lay.structuralOk spec = true) :
    lay.sortedSections { spec with shareRodata := true } = lay.sortedSections spec := by
  simp only [X64ElfLayout.structuralOk, Bool.and_eq_true] at hst
  have hp := flatSecsOk_pairwise _ _ _ hst.1.2
  have hoff : lay.rodataSections spec = (spec.rodataSecs.zip lay.rodataAddrs).map wholeSec := by
    simp [X64ElfLayout.rodataSections, h]
  have hon : lay.rodataSections { spec with shareRodata := true } =
      sortByVaddr ((spec.rodataSecs.zip lay.rodataAddrs).map wholeSec) := by
    simp only [X64ElfLayout.sortedSections, X64ElfLayout.rawSections, hoff] at hp
    have hp := hp.sublist (sort_mid_sublist _ _ _)
    rw [← map_sortTables] at hp ⊢
    simp only [X64ElfLayout.rodataSections, ite_true, x64SharedTables]
    split
    · next he => rw [he]; rfl
    · next he =>
      rw [he] at hp ⊢
      exact cutTables_apart _ _ _ _ hp
  simp only [X64ElfLayout.sortedSections, X64ElfLayout.rawSections, hoff, hon]
  exact sortByVaddr_mid _ _ _

/-- A layout that passes without the flag passes with it. -/
theorem X64ElfLayout.structuralOk_share (h : spec.shareRodata = false) (hst : lay.structuralOk spec = true) :
    lay.structuralOk { spec with shareRodata := true } = true := by
  refine Eq.trans ?_ hst
  simp only [X64ElfLayout.structuralOk, X64ElfLayout.flatProg, X64ElfLayout.flatLayout,
    X64ElfLayout.sortedSections_share h hst]

/-- On a layout that passes the structural check without the flag, **the verdict on each file is the same with it**, and
so is the message of a refusal. -/
theorem verifyX64Elf_share_eq (h : spec.shareRodata = false) (hst : lay.structuralOk spec = true) (bs : ByteArray) :
    verifyX64Elf { spec with shareRodata := true } bs lay = verifyX64Elf spec bs lay := by
  simp only [verifyX64Elf, hst, X64ElfLayout.structuralOk_share h hst]
  rfl

/-- **A file and layout that the check accepts without the flag are accepted with it.** -/
theorem verifyX64Elf_share (h : spec.shareRodata = false) {bs : ByteArray} (hok : verifyX64Elf spec bs lay = .ok ()) :
    verifyX64Elf { spec with shareRodata := true } bs lay = .ok () :=
  (verifyX64Elf_share_eq h (verifyX64Elf_structuralOk hok) bs).trans hok

end

end NativeRustcX64.BinaryBridge
