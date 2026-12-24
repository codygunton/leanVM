module

public import ProverAsm.Bus.X64.LayoutOf.CoordFromIter.Contract

/-!
# `coords`: the model along the run

A form's terms are handed out in key order. The code first looks for the first term with a nonzero
coefficient (the first phase), then collects the coordinates of those after it into a `Vec` (the second);
after `k` terms the coordinates so far are `csTo ts k`. At the end, one coordinate is the form's
(`coordOf_one`), any other number their `Sum` (`coordOf_sum`).

A coordinate the code computes into four words, its tag and three fields (`CrdW`): `Const(c)` `0, c`,
`Col(i)` `1, i`, `Scaled(i, c)` `2, i, c`, `Prod(i, j, c)` `3, i, j, c`.
-/

namespace ProverAsm.Bus.X64.LayoutOf.CoordFromIter

open LeanVM.Parameters
open ProverAsm.Model.Layout (Coord coordOf coordTerm)
open ProverAsm.Model.Layout.Verifier (FormRs)

@[expose] public section

/-- A term with a nonzero coefficient (`coord`'s filter). -/
abbrev Nz (t : List Nat × E) : Bool := t.2 != 0

/-- **The coordinates of the first `k` terms.** -/
def csTo (ts : List (List Nat × E)) (k : Nat) : List Coord := ((ts.take k).filter Nz).map coordTerm

theorem csTo_zero (ts : List (List Nat × E)) : csTo ts 0 = [] := by simp [csTo]

theorem take_succ_eq {ts : List (List Nat × E)} {k : Nat} (hk : k < ts.length) :
    ts.take (k + 1) = ts.take k ++ [ts[k]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk]; rfl

/-- A term with a zero coefficient adds nothing. -/
theorem csTo_succ_zero {ts : List (List Nat × E)} {k : Nat} (hk : k < ts.length) (h0 : ts[k].2 = 0) :
    csTo ts (k + 1) = csTo ts k := by
  unfold csTo
  rw [take_succ_eq hk, List.filter_append, List.map_append]
  simp [h0]

/-- A term with a nonzero coefficient adds its coordinate. -/
theorem csTo_succ_nz {ts : List (List Nat × E)} {k : Nat} (hk : k < ts.length) (h0 : ts[k].2 ≠ 0) :
    csTo ts (k + 1) = csTo ts k ++ [coordTerm ts[k]] := by
  unfold csTo
  rw [take_succ_eq hk, List.filter_append, List.map_append]
  simp [h0]

theorem csTo_length_le (ts : List (List Nat × E)) (k : Nat) : (csTo ts k).length ≤ k := by
  unfold csTo
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (List.length_take_le _ _)

/-- **One coordinate is the form's.** -/
theorem coordOf_one {ts : List (List Nat × E)} {c : Coord} (h : csTo ts ts.length = [c]) :
    coordOf ⟨ts⟩ = c := by
  unfold coordOf
  simp only [csTo, List.take_length] at h
  rw [h]

/-- **Any other number is their `Sum`.** -/
theorem coordOf_sum {ts : List (List Nat × E)} (h : (csTo ts ts.length).length ≠ 1) :
    coordOf ⟨ts⟩ = .sum (csTo ts ts.length) := by
  unfold coordOf
  simp only [csTo, List.take_length] at h ⊢
  split
  · next t ht => rw [ht] at h; simp at h
  · rfl

/-! ## A coordinate's words -/

/-- **The four words of an atom**: its tag and fields as the code stores them. -/
def CrdW : Coord → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop
  | .const v, t, a, _, _ => t = 0 ∧ a = v.lane.toBitVec
  | .col i, t, a, _, _ => t = 1 ∧ a.toNat = i
  | .scaled i c, t, a, b, _ => t = 2 ∧ a.toNat = i ∧ b = c.lane.toBitVec
  | .prod i j c, t, a, b, w => t = 3 ∧ a.toNat = i ∧ b.toNat = j ∧ w = c.lane.toBitVec
  | _, _, _, _, _ => False

/-- An atom: not a `Sum`, nor `Index`, nor `Public`. -/
def Atom : Coord → Prop
  | .const _ | .col _ | .scaled _ _ | .prod _ _ _ => True
  | _ => False

theorem CrdW.atom {c : Coord} {t a b w : BitVec 64} (h : CrdW c t a b w) : Atom c := by
  cases c <;> simp_all [CrdW, Atom]

/-- `coord`'s precondition on a term: a nonzero coefficient lies in `K`, its monomial of degree at most two. -/
def TermOk (t : List Nat × E) : Prop := t.2 ≠ 0 → t.2.c1 = 0 ∧ t.2.c2 = 0 ∧ t.1.length ≤ 2

theorem coordOk_term {f : FormRs} (h : CoordOk f) {k : Nat} (hk : k < f.terms.length) : TermOk f.terms[k] :=
  h.2 _ (List.getElem_mem hk)

/-- A term's coordinate is an atom. -/
theorem atom_coordTerm {t : List Nat × E} (hd : t.1.length ≤ 2) : Atom (coordTerm t) := by
  obtain ⟨m, c⟩ := t
  match m, hd with
  | [], _ => simp [coordTerm, Atom]
  | [i], _ => simp only [coordTerm]; split <;> simp [Atom]
  | [i, j], _ => simp [coordTerm, Atom]

/-- The coordinates so far are atoms. -/
theorem atom_csTo {ts : List (List Nat × E)} (h : ∀ t ∈ ts, TermOk t) (k : Nat) :
    ∀ c ∈ csTo ts k, Atom c := by
  intro c hc
  simp only [csTo, List.mem_map, List.mem_filter, bne_iff_ne, ne_eq] at hc
  obtain ⟨t, ⟨ht, hnz⟩, rfl⟩ := hc
  exact atom_coordTerm (h t (List.mem_of_mem_take ht) hnz).2.2

end

end ProverAsm.Bus.X64.LayoutOf.CoordFromIter
