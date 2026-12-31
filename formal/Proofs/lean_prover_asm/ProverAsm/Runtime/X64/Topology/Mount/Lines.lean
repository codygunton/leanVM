module

public import ProverAsm.Runtime.X64.Topology.External

/-!
# The lines of `/proc/self/mountinfo` and their fields

`part l a e` is the bytes of `l` from `a` to `e`. `find_mountpoint` finds the separators one by one, from the front and
from the back; `split_front`, `split_back` and `split_none` say what each says of `splitByte`. `mount_ok`: a line on
which it finds a cgroup v1 `cpu` hierarchy meets the assumption's condition, so its mount point is below the root.
-/

namespace ProverAsm.Runtime.Topo.Mount

open ProverAsm.Runtime.Topo

@[expose] public section

/-- The bytes of `l` from `a` to `e`. -/
def part (l : List UInt8) (a e : Nat) : List UInt8 := (l.drop a).take (e - a)

/-- None of the bytes of `l` from `a` to `e` is `x`. -/
def Free (l : List UInt8) (x : UInt8) (a e : Nat) : Prop := ∀ i, a ≤ i → i < e → l[i]? ≠ some x

/-- What the assumption says of a line. -/
def Good (l : List UInt8) : Prop := CgroupCpuLine l → MountPointOk l

end

public section

variable {l r : List UInt8} {c x : UInt8} {a s e n : Nat}

theorem split_ne_nil : splitByte c l ≠ [] := by
  induction l with
  | nil => exact List.cons_ne_nil _ _
  | cons b l ih =>
    show (if b = c then [] :: splitByte c l else match splitByte c l with
      | [] => [[b]]
      | x :: xs => (b :: x) :: xs) ≠ []
    split
    · exact List.cons_ne_nil _ _
    · split <;> exact List.cons_ne_nil _ _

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

/-- The last separator. -/
theorem split_append_last (h : c ∉ r) : splitByte c (l ++ c :: r) = splitByte c l ++ [r] := by
  induction l with
  | nil =>
    rw [List.nil_append, split_cons_eq, split_pure h]
    rfl
  | cons b l ih =>
    by_cases hb : b = c
    · subst hb
      rw [List.cons_append, split_cons_eq, split_cons_eq, ih, List.cons_append]
    · obtain ⟨x, xs, hs⟩ := List.exists_cons_of_ne_nil (split_ne_nil (c := c) (l := l))
      rw [List.cons_append, split_cons_ne hb (x := x) (xs := xs ++ [r]) (by rw [ih, hs]; rfl), split_cons_ne hb hs]
      rfl

/-- A list has at most one part more than bytes. -/
theorem split_length : (splitByte c l).length ≤ l.length + 1 := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons b l ih =>
    by_cases hb : b = c
    · subst hb
      rw [split_cons_eq, List.length_cons, List.length_cons]
      omega
    · obtain ⟨x, xs, hs⟩ := List.exists_cons_of_ne_nil (split_ne_nil (c := c) (l := l))
      rw [split_cons_ne hb hs, List.length_cons]
      rw [hs, List.length_cons] at ih
      rw [List.length_cons]
      omega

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

theorem split_back (has : a ≤ s) (hse : s < e) (hs : l[s]? = some c) (h : Free l c (s + 1) e) :
    splitByte c (part l a e) = splitByte c (part l a s) ++ [part l (s + 1) e] := by
  rw [part_cut has hse hs, split_append_last (not_mem_part h)]

theorem split_none (h : Free l c a e) : splitByte c (part l a e) = [part l a e] := split_pure (not_mem_part h)

/-! ## A line -/

/-- **The rest of the file after a line.** -/
theorem info_tail (h : MountInfoOk (l ++ 10 :: r)) (hl : 10 ∉ l) : MountInfoOk r := fun x hx ↦
  h x (by rw [split_append hl]; exact List.mem_cons_of_mem _ hx)

/-- The line itself. -/
theorem info_line (h : MountInfoOk (l ++ 10 :: r)) (hl : 10 ∉ l) (h0 : l ≠ []) : LineOk l ∧ Good l :=
  h l (by rw [split_append hl]; exact List.mem_cons_self) h0

/-- The last line. -/
theorem info_last (h : MountInfoOk l) (hl : 10 ∉ l) (h0 : l ≠ []) : LineOk l ∧ Good l :=
  h l (by rw [split_pure hl]; exact List.mem_cons_self) h0

/-- A string of at most one byte has too few fields. -/
theorem good_short (h : l.length ≤ 1) : Good l := fun ⟨h8, _⟩ ↦ by
  have := split_length (c := 32) (l := l)
  unfold fields at h8
  omega

/-- **What the code finds on a line of a cgroup v1 `cpu` hierarchy** `l`: the first five spaces, `s4` ending the mount
point; and from the back the options, a field, and the type `cgroup`. The mount point is then below the root. -/
theorem mount_ok (hg : Good l) {s0 s1 s2 s3 s4 e1 e2 : Nat} (h0 : l[s0]? = some 32) (f0 : Free l 32 0 s0)
    (h1 : l[s1]? = some 32) (l1 : s0 + 1 ≤ s1) (f1 : Free l 32 (s0 + 1) s1)
    (h2 : l[s2]? = some 32) (l2 : s1 + 1 ≤ s2) (f2 : Free l 32 (s1 + 1) s2)
    (h3 : l[s3]? = some 32) (l3 : s2 + 1 ≤ s3) (f3 : Free l 32 (s2 + 1) s3)
    (h4 : l[s4]? = some 32) (l4 : s3 + 1 ≤ s4) (f4 : Free l 32 (s3 + 1) s4)
    (g1 : l[e1]? = some 32) (k1 : s4 + 1 ≤ e1) (b1 : Free l 32 (e1 + 1) l.length)
    (g2 : l[e2]? = some 32) (k2 : s4 + 1 ≤ e2) (k2' : e2 < e1) (b2 : Free l 32 (e2 + 1) e1)
    {ty : List UInt8} (hty : ty = "cgroup".toUTF8.toList)
    (ht : (∃ e3, l[e3]? = some 32 ∧ s4 + 1 ≤ e3 ∧ e3 < e2 ∧ Free l 32 (e3 + 1) e2 ∧ part l (e3 + 1) e2 = ty) ∨
      (Free l 32 (s4 + 1) e2 ∧ part l (s4 + 1) e2 = ty))
    (hcpu : "cpu".toUTF8.toList ∈ splitByte 44 (part l (e1 + 1) l.length)) :
    ∃ i, s3 + 1 ≤ i ∧ i < s4 ∧ ∃ b, l[i]? = some b ∧ b ≠ 47 ∧ b ≠ 46 := by
  obtain ⟨hl1, -⟩ := List.getElem?_eq_some_iff.mp g1
  have e : fields l = part l 0 s0 :: part l (s0 + 1) s1 :: part l (s1 + 1) s2 :: part l (s2 + 1) s3 ::
      part l (s3 + 1) s4 :: (splitByte 32 (part l (s4 + 1) e2) ++ [part l (e2 + 1) e1, part l (e1 + 1) l.length]) := by
    show splitByte 32 l = _
    rw [← part_all (l := l), split_front (Nat.zero_le _) (by omega) h0 f0, split_front l1 (by omega) h1 f1,
      split_front l2 (by omega) h2 f2, split_front l3 (by omega) h3 f3, split_front l4 (by omega) h4 f4,
      split_back k1 hl1 g1 b1, split_back k2 k2' g2 b2, List.append_assoc]
    simp only [part_all, List.singleton_append]
  obtain ⟨pre, hpre⟩ : ∃ pre, splitByte 32 (part l (s4 + 1) e2) = pre ++ [ty] := by
    rcases ht with ⟨e3, g3, k3, k3', b3, hp⟩ | ⟨b3, hp⟩
    · exact ⟨_, by rw [split_back k3 k3' g3 b3, hp]⟩
    · exact ⟨[], by rw [split_none b3, hp]; rfl⟩
  rw [hpre] at e
  have hc : CgroupCpuLine l := by
    refine ⟨?_, ?_, part l (e1 + 1) l.length, ?_, hcpu⟩
    · rw [e]
      simp only [List.length_cons, List.length_append, List.length_nil]
      omega
    · rw [e]
      simp [hty]
    · rw [e]
      simp
  obtain ⟨f, hf, b, hb, hb1, hb2⟩ := hg hc
  rw [e] at hf
  have hf' : part l (s3 + 1) s4 = f := by simpa using hf
  subst hf'
  obtain ⟨i, hi, hgi⟩ := List.mem_iff_getElem.mp hb
  have hi' : i < s4 - (s3 + 1) := by
    rw [part, List.length_take] at hi
    omega
  refine ⟨s3 + 1 + i, by omega, by omega, b, ?_, hb1, hb2⟩
  rw [← part_get hi', List.getElem?_eq_getElem hi, hgi]

end

end ProverAsm.Runtime.Topo.Mount
