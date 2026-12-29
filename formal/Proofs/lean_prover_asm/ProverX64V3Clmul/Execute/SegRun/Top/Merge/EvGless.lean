module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EventModelDef
public import ProverAsm.Model.Segments.LinkBound
public import ProverX64V3Clmul.Execute.SegRun.Top.Site
public import ProverX64V3Clmul.Execute.ExecOnce.Image
import ProverX64V3Clmul.Execute.SegRun.WriteSafe
import ProverAsm.Runtime.DispatchRt
import ProverAsm.Runtime.Ranges
public import ProverX64V3Clmul.Execute.SegRun.Worker.Fixups
public import ProverX64V3Clmul.Runtime.FailStop
public import ProverAsm.Runtime.X64.GrowOneU32
public import ProverX64V3Clmul.Execute.SegWalk.ErrCallees

/-!
# The merge's events in `segments::run`: the memory's functions and its g-power table

The objects hold the memory with a placeholder for its table (`gless`). `Mem::grow`, `Mem::link` and `Mem::spread` do
not read the table: on `gless m` they give `gless` of what they give on `m` (`gless_link`, `gless_spread`). `put_grow`:
a store past `used` is the store after `Mem::grow`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open LeanVM.Parameters (E)
open ProverAsm.Model.Execute (Mem Fault)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegRun.Top (gless)

public section

variable (m : Mem GPow)

theorem gless_ensure (c : Nat) : (gless m).ensure c = gless (m.ensure c) := by
  unfold Mem.ensure
  by_cases h : m.used ≤ c
  · rw [ite_eq_left h, ite_eq_left (show (gless m).used ≤ c from h)]
    rfl
  · rw [ite_eq_right h, ite_eq_right (show ¬ (gless m).used ≤ c from h)]

theorem gless_store (c : Nat) (v : E) :
    (gless m).store c v = (m.store c v).map fun r ↦ (r.1, gless r.2) := by
  unfold Mem.store
  rw [gless_ensure]
  generalize m.ensure c = n
  by_cases h : (n.cells c).state = .written ∧ (n.cells c).word ≠ v
  · dsimp only
    rw [ite_eq_left h, ite_eq_left (show ((gless n).cells c).state = .written ∧ ((gless n).cells c).word ≠ v from h)]
    rfl
  · dsimp only
    rw [ite_eq_right h,
      ite_eq_right (show ¬ (((gless n).cells c).state = .written ∧ ((gless n).cells c).word ≠ v) from h)]
    rfl

theorem gless_spreadTo (v : E) : ∀ (ps todo : List Nat) (m : Mem GPow),
    Mem.spreadTo v ps (todo, gless m) = (Mem.spreadTo v ps (todo, m)).map fun r ↦ (r.1, gless r.2)
  | [], _, _ => rfl
  | p :: ps, todo, m => by
    have h := gless_store m p v
    cases hs : m.store p v with
    | error e =>
      rw [hs] at h
      have h' : (gless m).store p v = .error e := h
      simp only [Mem.spreadTo, hs, h', bind, Except.bind, Except.map]
    | ok r =>
      rw [hs] at h
      have h' : (gless m).store p v = .ok (r.1, gless r.2) := h
      simp only [Mem.spreadTo, hs, h', bind, Except.bind]
      exact gless_spreadTo v ps _ r.2

theorem gless_spreadLoop (v : E) : ∀ (n : Nat) (todo : List Nat) (m : Mem GPow),
    Mem.spreadLoop v n todo (gless m) = (Mem.spreadLoop v n todo m).map gless
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | n + 1, c :: todo, m => by
    have h := gless_spreadTo v (m.links c) todo (m.setLinks c [])
    have h1 : Mem.spreadTo v ((gless m).links c) (todo, (gless m).setLinks c []) =
        (Mem.spreadTo v (m.links c) (todo, m.setLinks c [])).map fun r ↦ (r.1, gless r.2) := h
    cases hs : Mem.spreadTo v (m.links c) (todo, m.setLinks c []) with
    | error e =>
      rw [hs] at h1
      have h' : Mem.spreadTo v ((gless m).links c) (todo, (gless m).setLinks c []) = .error e := h1
      simp only [Mem.spreadLoop, hs, h', bind, Except.bind, Except.map]
    | ok r =>
      rw [hs] at h1
      have h' : Mem.spreadTo v ((gless m).links c) (todo, (gless m).setLinks c []) = .ok (r.1, gless r.2) := h1
      simp only [Mem.spreadLoop, hs, h', bind, Except.bind]
      exact gless_spreadLoop v n r.1 r.2

/-- **`Mem::spread`** does not read the table. -/
theorem gless_spread (c : Nat) (v : E) : (gless m).spread c v = (m.spread c v).map gless :=
  gless_spreadLoop v (m.used + 1) [c] m

theorem gless_linkTo (x y : Nat) : (gless m).linkTo x y = gless (m.linkTo x y) := by
  unfold Mem.linkTo
  rw [gless_ensure]
  generalize m.ensure x = n
  have key : (if ((gless n).cells x).state = .unwritten then
      (gless n).setCell x { (gless n).cells x with state := .linked } else gless n) =
      gless (if (n.cells x).state = .unwritten then n.setCell x { n.cells x with state := .linked } else n) := by
    by_cases h : (n.cells x).state = .unwritten
    · rw [ite_eq_left h, ite_eq_left (show ((gless n).cells x).state = .unwritten from h)]
      rfl
    · rw [ite_eq_right h, ite_eq_right (show ¬ ((gless n).cells x).state = .unwritten from h)]
  dsimp only
  rw [key]
  rfl

/-- **`Mem::link`** does not read the table. -/
theorem gless_link (a b : Nat) : (gless m).link a b = gless (m.link a b) := by
  unfold Mem.link
  rw [gless_linkTo, gless_linkTo]

/-- A memory whose table is the placeholder. -/
theorem gless_of_g {x : Mem GPow} (h : x.g = GPow.new 0) : gless x = x := by
  show ({ x with g := GPow.new 0 } : Mem GPow) = x
  rw [← h]

variable {m}

/-- A cell past `used` is covered after `Mem::grow`. -/
theorem grow_used (k : Nat) : k < (m.grow k).used := Nat.lt_succ_self k

/-- **A store past `used`** is the store after `Mem::grow`. -/
theorem put_grow {k : Nat} (h : m.used ≤ k) (w : E) : m.put k w = (m.grow k).put k w := by
  have e1 : m.ensure k = m.grow k := ite_eq_left_of_eq_true _ _ (eq_true h)
  have e2 : (m.grow k).ensure k = m.grow k :=
    ite_eq_right_of_eq_false _ _ (eq_false (Nat.not_le.mpr (grow_used k)))
  have e : m.store k w = (m.grow k).store k w := by
    unfold Mem.store
    rw [e1, e2]
  unfold Mem.put
  rw [e]

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
