module

public import ProverAsm.Model.Segments.Frame
public import ProverAsm.Model.Segments.SegEmits
public import ProverAsm.Model.Segments.SegEmitsMore

/-!
# Where each segment starts, and the dispatch's rows

The segments' runs (`RunSegs`, `parallel::map_collect` as a sequential loop) start segment `c + i`
from the shared state the earlier ones left (`RunSegsAt`), which is unique (`RunSegsAt.unique`).
`runSegs_getAt` is `runSegs_get` with that start named.

A dispatch's rows (`SegsRows`): each segment's rows (`SegRows`) from its start, in serial order,
as `finish` appends them.
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover

open ProverAsm.Model.Execute (WalkState Plan Run Mem GPowTable ExecError)

@[expose] public section

section Generic

variable {S E A G : Type}

/-- **Segment `c + i` starts from `si`**: the segments' runs from segment `c` at `s` reach `si`
after `i` segments. -/
inductive RunSegsAt (M : SegMachine S E A G) (p : Prediction A) (bs : List Nat) :
    Nat → S → Nat → S → Prop
  | here {c : Nat} {s : S} : RunSegsAt M p bs c s 0 s
  | there {c : Nat} {s s1 si : S} {g : G} {r : Except E (Bool × (S × G))} {i : Nat} :
      Walk M.interp (p.stop (bs.getD (c + 1) 0)) (M.init s p bs c) r →
      segOut M r = some (s1, g) → RunSegsAt M p bs (c + 1) s1 i si →
      RunSegsAt M p bs c s (i + 1) si

/-- **Where a segment starts is unique.** -/
theorem RunSegsAt.unique {M : SegMachine S E A G} {p : Prediction A} {bs : List Nat} {c : Nat}
    {s : S} {i : Nat} {si si' : S} (h : RunSegsAt M p bs c s i si)
    (h' : RunSegsAt M p bs c s i si') : si = si' := by
  induction h with
  | here => cases h'; rfl
  | there hw ho _ ih =>
    cases h' with
    | there hw' ho' h'' =>
      rw [Walk.det hw hw', ho'] at ho
      cases ho
      exact ih h''

/-- The next segment's start. -/
theorem RunSegsAt.snoc {M : SegMachine S E A G} {p : Prediction A} {bs : List Nat} {c : Nat}
    {s : S} {i : Nat} {si s1 : S} {g : G} {r : Except E (Bool × (S × G))}
    (h : RunSegsAt M p bs c s i si)
    (hw : Walk M.interp (p.stop (bs.getD (c + i + 1) 0)) (M.init si p bs (c + i)) r)
    (ho : segOut M r = some (s1, g)) : RunSegsAt M p bs c s (i + 1) s1 := by
  induction h with
  | here => exact .there hw ho .here
  | there hw0 ho0 _ ih =>
    exact .there hw0 ho0 (ih (by simpa [Nat.add_assoc, Nat.add_comm 1] using hw))

/-- **The segments' runs are unique.** -/
theorem RunSegs.det {M : SegMachine S E A G} {p : Prediction A} {bs : List Nat} {c : Nat} {s : S}
    {x x' : Option (S × List G)} (h : RunSegs M p bs c s x) (h' : RunSegs M p bs c s x') :
    x = x' := by
  induction h generalizing x' with
  | done hle =>
    cases h' with
    | done => rfl
    | failed hlt => omega
    | ran hlt => omega
  | failed hlt hw ho =>
    cases h' with
    | done hle => omega
    | failed => rfl
    | ran _ hw' ho' =>
      rw [Walk.det hw hw', ho'] at ho; cases ho
  | ran hlt hw ho _ ih =>
    cases h' with
    | done hle => omega
    | failed _ hw' ho' =>
      rw [Walk.det hw hw', ho'] at ho; cases ho
    | ran _ hw' ho' hr' =>
      rw [Walk.det hw hw', ho'] at ho
      cases ho
      rw [ih hr']

end Generic

variable {T : Type} [GPowTable T] [SharedGPowTable T]

/-- **`runSegs_get` with each segment's start named** (`RunSegsAt`). -/
theorem runSegs_getAt {plan : Plan} {p : Prediction Arg} {bs : List Nat} {c : Nat}
    {s s' : WalkState T} {gs : List SegOut}
    (h : RunSegs (segMachine (T := T) plan) p bs c s (some (s', gs))) :
    ∀ i g, gs[i]? = some g → ∃ si si',
      Walk (segInterp plan) (p.stop (bs.getD (c + i + 1) 0)) (segInit si p bs (c + i))
        (.ok (true, (si', g))) ∧ g.2.1.abandoned = false ∧
      si.2 = s.2 ∧ MemOff (fun k ↦ ∃ j, c ≤ j ∧ j < c + i ∧ SegCells p bs j k) s.1 si.1 ∧
      s'.2 = si'.2 ∧
        MemOff (fun k ↦ ∃ j, c + i < j ∧ j + 1 < bs.length ∧ SegCells p bs j k) si'.1 s'.1 ∧
      SegKeeps (segInit si p bs (c + i)) (si', g) ∧
      RunSegsAt (segMachine plan) p bs c s i si := by
  generalize hx : (some (s', gs) : Option (WalkState T × List SegOut)) = x at h
  induction h generalizing s' gs with
  | done =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    intro i g hg
    simp at hg
  | failed => cases hx
  | @ran c s s1 g r rest hlt hw ho hrest ih =>
    rcases rest with _ | ⟨s2, gs2⟩
    · cases hx
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    have ho' := ho
    obtain ⟨hr, hab⟩ := segOut_some ho
    subst hr
    have hw0 : Walk (segInterp plan) (p.stop (bs.getD (c + 1) 0)) (segInit s p bs c)
      (.ok (true, (s1, g))) := hw
    have hk := segWalk_frame hw0
    obtain ⟨hi1, hi2⟩ := segInit_frame s p bs c
    obtain ⟨e2, off2, -⟩ := runSegs_get hrest
    have get2 := ih rfl
    have own1 : MemOff (fun k ↦ SegCells p bs c k) s.1 s1.1 :=
      hi1.trans (hk.2.1.mono fun k hk' ↦ .inl hk')
    have run1 : s1.2 = s.2 := hk.2.2.trans hi2
    intro i g' hg
    rcases i with _ | i
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hg
      subst hg
      refine ⟨s, s1, by simpa using hw0, hab, rfl, MemOff.refl _ _, e2,
        off2.mono fun k ⟨j, hj, hj', hk'⟩ ↦ ⟨j, by omega, hj', hk'⟩, by simpa using hk, .here⟩
    · simp only [List.getElem?_cons_succ] at hg
      obtain ⟨si, si', hw', hab', h1, h2, h3, h4, h5, hat⟩ := get2 i g' hg
      refine ⟨si, si', by simpa [Nat.add_assoc, Nat.add_comm 1 i] using hw', hab',
        h1.trans run1, ?_, h3, h4.mono fun k ⟨j, hj, hj', hk'⟩ ↦ ⟨j, by omega, hj', hk'⟩,
        by simpa [Nat.add_assoc, Nat.add_comm 1 i] using h5, .there hw ho' hat⟩
      exact (own1.mono fun k hk' ↦ ⟨c, Nat.le_refl c, by omega, hk'⟩).trans
        (h2.mono fun k ⟨j, hj, hj', hk'⟩ ↦ ⟨j, by omega, by omega, hk'⟩)

end

end ProverAsm.Model.Segments
