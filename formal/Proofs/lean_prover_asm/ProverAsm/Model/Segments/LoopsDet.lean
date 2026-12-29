module

public import ProverAsm.Model.Segments.PrepDetDef
public import ProverAsm.Model.Segments.SegAt

/-!
# `segments::run`'s model has one result

`Loops` is a relation. `Loops.det`: from one state it has one result, since a walk (`Walk.det`), the tests before a
dispatch (`prep_det`) and the segments' runs (`RunSegs.det`) have one each.
-/

namespace ProverAsm.Model.Segments

public section

variable {S E C A G : Type} {D : Driver S E C A} {M : SegMachine S E A G} {threads : Nat}

/-- **A dispatch has one result.** -/
theorem Dispatch.det {p : Prediction A} {bs : List Nat} {s : S} {x x' : Option S} (h : Dispatch M p bs s x)
    (h' : Dispatch M p bs s x') : x = x' := by
  cases h with
  | failed hr =>
    cases h' with
    | failed => rfl
    | ran hr' => cases hr.det hr'
  | ran hr =>
    cases h' with
    | failed hr' => cases hr.det hr'
    | ran hr' => cases hr.det hr'; rfl

/-- **A pass has one outcome.** -/
theorem body_det {s : S} {o o' : Outcome S E} (h : body D M threads s o) (h' : body D M threads s o') : o = o' := by
  obtain ⟨q, hq, ho⟩ := h
  obtain ⟨q', hq', ho'⟩ := h'
  obtain rfl := prep_det hq hq'
  match q, ho, ho' with
  | .exit _, ho, ho' => exact ho.trans ho'.symm
  | .ready _ _ _, ho, ho' =>
    obtain ⟨d, hd, h1⟩ := ho
    obtain ⟨d', hd', h2⟩ := ho'
    obtain rfl := hd.det hd'
    exact h1.trans h2.symm

/-- One pass of the loop: its walk to a marked loop, then its outcome. -/
theorem Loops.pass {s : S} {r : Except E (Option S)} (h : Loops D M threads s r) :
    ∃ w, Walk D.toInterp .first s w ∧
      match w with
      | .error e => r = .error e
      | .ok (false, t) => r = .ok (some t)
      | .ok (true, t) => ∃ o, body D M threads t o ∧
          match o with
          | .err e => r = .error e
          | .brk u => r = .ok (some u)
          | .abort => r = .ok none
          | .cont u => Loops D M threads u r := by
  cases h with
  | fault hw => exact ⟨_, hw, rfl⟩
  | done hw => exact ⟨_, hw, rfl⟩
  | err hw hb => exact ⟨_, hw, _, hb, rfl⟩
  | brk hw hb => exact ⟨_, hw, _, hb, rfl⟩
  | abort hw hb => exact ⟨_, hw, _, hb, rfl⟩
  | cont hw hb hl => exact ⟨_, hw, _, hb, hl⟩

/-- **`segments::run`'s model has one result.** -/
theorem Loops.det {s : S} {r r' : Except E (Option S)} (h : Loops D M threads s r) (h' : Loops D M threads s r') :
    r = r' := by
  induction h generalizing r' with
  | fault hw =>
    obtain ⟨w, hw', ho⟩ := h'.pass
    cases hw.det hw'
    exact Eq.symm ho
  | done hw =>
    obtain ⟨w, hw', ho⟩ := h'.pass
    cases hw.det hw'
    exact Eq.symm ho
  | err hw hb =>
    obtain ⟨w, hw', ho⟩ := h'.pass
    cases hw.det hw'
    obtain ⟨o, hb', ho⟩ := ho
    cases body_det hb hb'
    exact Eq.symm ho
  | brk hw hb =>
    obtain ⟨w, hw', ho⟩ := h'.pass
    cases hw.det hw'
    obtain ⟨o, hb', ho⟩ := ho
    cases body_det hb hb'
    exact Eq.symm ho
  | abort hw hb =>
    obtain ⟨w, hw', ho⟩ := h'.pass
    cases hw.det hw'
    obtain ⟨o, hb', ho⟩ := ho
    cases body_det hb hb'
    exact Eq.symm ho
  | cont hw hb _ ih =>
    obtain ⟨w, hw', ho⟩ := h'.pass
    cases hw.det hw'
    obtain ⟨o, hb', ho⟩ := ho
    cases body_det hb hb'
    exact ih ho

end

end ProverAsm.Model.Segments
