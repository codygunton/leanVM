module

public import ProverAsm.Runtime.X64.Topology.External

/-!
# The lines of `/proc/self/mountinfo` and their fields

`part l a e` is the bytes of `l` from `a` to `e`. `find_mountpoint` finds the separators one by one, from the front and
from the back; `split_front` and `split_none` say what the ones between the options say of `splitByte`.
-/

namespace ProverAsm.Runtime.Topo.Mount

open ProverAsm.Runtime.Topo

@[expose] public section

/-- The parts of `bs` between the bytes `c`. -/
def splitByte (c : UInt8) (bs : List UInt8) : List (List UInt8) :=
  bs.foldr (fun b r ↦ if b = c then [] :: r else match r with
    | [] => [[b]]
    | x :: xs => (b :: x) :: xs) [[]]

/-- The bytes of `l` from `a` to `e`. -/
def part (l : List UInt8) (a e : Nat) : List UInt8 := (l.drop a).take (e - a)

/-- None of the bytes of `l` from `a` to `e` is `x`. -/
def Free (l : List UInt8) (x : UInt8) (a e : Nat) : Prop := ∀ i, a ≤ i → i < e → l[i]? ≠ some x

end

public section

variable {l r : List UInt8} {c x : UInt8} {a s e n : Nat}

theorem split_cons_eq : splitByte c (c :: l) = [] :: splitByte c l := by
  show (if c = c then _ else _) = _
  rw [ite_eq_left rfl]
  rfl

theorem split_cons_ne {b : UInt8} (h : b ≠ c) {x : List UInt8} {xs : List (List UInt8)} (hs : splitByte c l = x :: xs) :
    splitByte c (b :: l) = (b :: x) :: xs := by
  show (if b = c then [] :: splitByte c l else match splitByte c l with
      | [] => [[b]]
      | x :: xs => (b :: x) :: xs) = _
  rw [ite_eq_right h, hs]

/-- No separator. -/
theorem split_pure (h : c ∉ l) : splitByte c l = [l] := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.mem_cons, not_or] at h
    exact split_cons_ne (fun hb ↦ h.1 hb.symm) (ih h.2)

/-- The first separator. -/
theorem split_append (h : c ∉ l) : splitByte c (l ++ c :: r) = l :: splitByte c r := by
  induction l with
  | nil => exact split_cons_eq
  | cons b l ih =>
    rw [List.mem_cons, not_or] at h
    exact split_cons_ne (fun hb ↦ h.1 hb.symm) (ih h.2)

/-! ## By positions -/

theorem part_length (he : e ≤ l.length) : (part l a e).length = e - a := by
  rw [part, List.length_take, List.length_drop]
  omega

theorem part_get {i : Nat} (hi : i < e - a) : (part l a e)[i]? = l[a + i]? := by
  rw [part, List.getElem?_take_of_lt hi, List.getElem?_drop]

theorem part_all : part l 0 l.length = l := by
  rw [part, List.drop_zero, Nat.sub_zero, List.take_length]

theorem not_mem_part (h : Free l c a e) : c ∉ part l a e := fun hm ↦ by
  obtain ⟨i, hi, hg⟩ := List.mem_iff_getElem.mp hm
  have h1 : i < e - a := by
    rw [part, List.length_take] at hi
    omega
  refine h (a + i) (by omega) (by omega) ?_
  rw [← part_get h1, List.getElem?_eq_getElem hi, hg]

theorem part_cut (has : a ≤ s) (hse : s < e) (hs : l[s]? = some c) :
    part l a e = part l a s ++ c :: part l (s + 1) e := by
  obtain ⟨hl, hc⟩ := List.getElem?_eq_some_iff.mp hs
  have h1 : (l.drop a).drop (s - a) = c :: l.drop (s + 1) := by
    rw [List.drop_drop, show a + (s - a) = s by omega, List.drop_eq_getElem_cons hl, hc]
  have h2 : (l.drop a).take (e - a) = (l.drop a).take (s - a) ++ ((l.drop a).drop (s - a)).take (e - s) := by
    rw [show e - a = (s - a) + (e - s) by omega, List.take_add]
  rw [part, part, part, h2, h1, show e - s = (e - (s + 1)) + 1 by omega, List.take_succ_cons]

theorem split_front (has : a ≤ s) (hse : s < e) (hs : l[s]? = some c) (h : Free l c a s) :
    splitByte c (part l a e) = part l a s :: splitByte c (part l (s + 1) e) := by
  rw [part_cut has hse hs, split_append (not_mem_part h)]

theorem split_none (h : Free l c a e) : splitByte c (part l a e) = [part l a e] := split_pure (not_mem_part h)

end

end ProverAsm.Runtime.Topo.Mount
