module

public import ProverAsm.Model.Segments.Model

/-!
# `segments::run`'s serial part (x86-64): the model's pass, stage by stage

The code of part (a) (directives `1`-`1902`) runs one pass of `segments::run`'s loop up to its
dispatch: the walk to `Stop::First`, the walks to iterations 1 and 2, `predict`, the
qualification, the checked iterations `3..=FIRST`, `unseen_is_empty`. The model's pass is `prep`
(`ProverAsm.Model.Segments`), one term of nested continuations. This module names each
continuation after the code's point it starts at, so that a cut can carry "the pass from here ends
as `prep` says":

- `kAt1`: after the walk to iteration 1 (`stop(1)`), the frame test and `frame1`;
- `kAt2`: after the walk to iteration 2, `predict` and the qualification;
- `kReady`: after the checked iterations, `unseen_is_empty`;
- `prep_eq`: `prep` from a state whose pc is marked is the walk to iteration 1, then `kAt1`.

The lemmas give each continuation from the code's outcome at that point (`walkThen_*`,
`checks_*`, `kAt1_*`, `kAt2_*`, `kReady_*`), and a pass's `body` from the `prep` the code reached
(`body_of_exit`, `body_of_ready`). `first_mark`, `at_reached`: where a walk to a stop stopped.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open ProverAsm.Model.Segments

@[expose] public section

variable {S E C A G : Type}

/-! ## The continuations -/

/-- After the checked iterations, at `v` (`segments.rs:243`): `unseen_is_empty`, then the
dispatch or `continue`. -/
def kReady (D : Driver S E C A) (threads n : Nat) (p : Prediction A) (v : S) (q : Prep S E A) :
    Prop :=
  if D.unseenIsEmpty v p (bounds n (segmentCount n threads)) = true then q = .ready p n v
  else q = .exit (.cont v)

/-- After the walk to iteration 2, at `u` (`segments.rs:216`): `predict`, the qualification, then
the checked iterations `3..=FIRST`. -/
def kAt2 (D : Driver S E C A) (threads pc st n nf0 : Nat) (at1 : Start) (frame1 : List C) (u : S)
    (q : Prep S E A) : Prop :=
  match predict pc st at1 frame1.length (D.startOf u) (D.predictArgs u at1 frame1 (D.startOf u))
  with
  | none => q = .exit (.cont u)
  | some p =>
    if qualifies p n nf0 (at1.nextFree - nf0) (segmentCount n threads) D.maxCells = false then
      q = .exit (.cont u)
    else checks D p (kReady D threads n p) (List.range' 3 (firstIter - 2)) u q

/-- After the walk to iteration 1, at `t` (`segments.rs:204`): the frame test, `frame1`, then the
walk to iteration 2. -/
def kAt1 (D : Driver S E C A) (threads pc st n fp0 nf0 : Nat) (t : S) (q : Prep S E A) : Prop :=
  if low < (D.startOf t).fp - fp0 then q = .exit (.cont t)
  else walkThen D.toInterp (.at pc st 2) t
    (kAt2 D threads pc st n nf0 (D.startOf t)
      (D.cells t (D.startOf t).fp ((D.startOf t).fp + ((D.startOf t).fp - fp0)))) q

/-- **`prep` from a marked pc** is the walk to iteration 1, then `kAt1`. -/
theorem prep_eq (D : Driver S E C A) (threads : Nat) {s : S} {st : Nat}
    (hm : D.mark (D.pc s) = some st) (q : Prep S E A) :
    prep D threads s q = walkThen D.toInterp (.at (D.pc s) st 1) s
      (kAt1 D threads (D.pc s) st (D.streamLen s st) (D.fp s) (D.nextFree s)) q := by
  unfold prep
  rw [hm]
  rfl

/-! ## A walk's outcome -/

section
variable {I : Interp S E} {stop : Stop} {s t : S} {k : S → Prep S E A → Prop} {q : Prep S E A}

/-- A walk that failed leaves the pass with its error. -/
theorem walkThen_err {e : E} (h : Walk I stop s (.error e)) : walkThen I stop s k (.exit (.err e)) :=
  ⟨_, h, rfl⟩

/-- A walk that ran to the program's end leaves the pass (`break`). -/
theorem walkThen_brk (h : Walk I stop s (.ok (false, t))) : walkThen I stop s k (.exit (.brk t)) :=
  ⟨_, h, rfl⟩

/-- A walk that stopped goes on with the continuation. -/
theorem walkThen_ok (h : Walk I stop s (.ok (true, t))) (hk : k t q) : walkThen I stop s k q :=
  ⟨_, h, hk⟩

end

/-- **Where a walk to `Stop::First` stops**: at a pc with hints, marked with a stream whose cursor
is `0`. -/
theorem first_mark {I : Interp S E} {s t : S} {b : Bool} (h : Walk I .first s (.ok (b, t)))
    (hb : b = true) :
    I.hasHints (I.pc t) = true ∧ ∃ st, I.mark (I.pc t) = some st ∧ (I.cursors t)[st]? = some 0 := by
  generalize hr : (Except.ok (b, t) : Except E (Bool × S)) = r at h
  induction h with
  | halt _ => cases hr; cases hb
  | fault _ => cases hr
  | stopped _ hre =>
    cases hr
    simp only [reached, Bool.and_eq_true] at hre
    obtain ⟨hh, hst⟩ := hre
    refine ⟨hh, ?_⟩
    revert hst
    cases I.mark (I.pc _) with
    | none => intro hst; cases hst
    | some st => intro hst; exact ⟨st, rfl, by simpa using hst⟩
  | fail _ _ _ => cases hr
  | next _ _ _ _ ih => exact ih hr

/-- **Where a walk to `Stop::At` stops**: at that pc, with hints, the stream's cursor at `pops`. -/
theorem at_reached {I : Interp S E} {s t : S} {b : Bool} {pc st pops : Nat}
    (h : Walk I (.at pc st pops) s (.ok (b, t))) (hb : b = true) :
    I.hasHints (I.pc t) = true ∧ I.pc t = pc ∧ (I.cursors t)[st]? = some pops := by
  generalize hr : (Except.ok (b, t) : Except E (Bool × S)) = r at h
  induction h with
  | halt _ => cases hr; cases hb
  | fault _ => cases hr
  | stopped _ hre =>
    cases hr
    simp only [reached, Bool.and_eq_true, beq_iff_eq] at hre
    exact ⟨hre.1.1, hre.1.2, hre.2⟩
  | fail _ _ _ => cases hr
  | next _ _ _ _ ih => exact ih hr

/-! ## The checked iterations -/

section
variable {D : Driver S E C A} {p : Prediction A} {k : S → Prep S E A → Prop} {i : Nat}
  {is : List Nat} {s t : S} {q : Prep S E A}

/-- An iteration that starts as predicted, with its arguments: on to the next. -/
theorem checks_next (hw : Walk D.toInterp (p.stop i) s (.ok (true, t)))
    (hs : D.startOf t = p.start i) (ha : D.argsHold t p i = true) (hk : checks D p k is t q) :
    checks D p k (i :: is) s q :=
  ⟨_, hw, by simp only [hs, ha, and_self, ↓reduceIte]; exact hk⟩

/-- An iteration that does not start as predicted, or without its arguments: `continue`. -/
theorem checks_cont (hw : Walk D.toInterp (p.stop i) s (.ok (true, t)))
    (hn : ¬(D.startOf t = p.start i ∧ D.argsHold t p i = true)) :
    checks D p k (i :: is) s (.exit (.cont t)) :=
  ⟨_, hw, by simp only [hn, ↓reduceIte]⟩

theorem checks_err {e : E} (hw : Walk D.toInterp (p.stop i) s (.error e)) :
    checks D p k (i :: is) s (.exit (.err e)) :=
  walkThen_err hw

theorem checks_brk (hw : Walk D.toInterp (p.stop i) s (.ok (false, t))) :
    checks D p k (i :: is) s (.exit (.brk t)) :=
  walkThen_brk hw

theorem checks_nil (hk : k s q) : checks D p k [] s q := hk

end

/-! ## The stages -/

section
variable {D : Driver S E C A} {threads pc st n fp0 nf0 : Nat} {t u v : S} {q : Prep S E A}

theorem kAt1_cont (h : low < (D.startOf t).fp - fp0) :
    kAt1 D threads pc st n fp0 nf0 t (.exit (.cont t)) := by
  simp only [kAt1, h, ↓reduceIte]

theorem kAt1_go (h : ¬low < (D.startOf t).fp - fp0)
    (hw : walkThen D.toInterp (.at pc st 2) t
      (kAt2 D threads pc st n nf0 (D.startOf t)
        (D.cells t (D.startOf t).fp ((D.startOf t).fp + ((D.startOf t).fp - fp0)))) q) :
    kAt1 D threads pc st n fp0 nf0 t q := by
  simp only [kAt1, h, ↓reduceIte]; exact hw

variable {at1 : Start} {frame1 : List C}

theorem kAt2_none
    (h : predict pc st at1 frame1.length (D.startOf u)
      (D.predictArgs u at1 frame1 (D.startOf u)) = none) :
    kAt2 D threads pc st n nf0 at1 frame1 u (.exit (.cont u)) := by
  simp only [kAt2, h]

theorem kAt2_unq {p : Prediction A}
    (h : predict pc st at1 frame1.length (D.startOf u)
      (D.predictArgs u at1 frame1 (D.startOf u)) = some p)
    (hq : qualifies p n nf0 (at1.nextFree - nf0) (segmentCount n threads) D.maxCells = false) :
    kAt2 D threads pc st n nf0 at1 frame1 u (.exit (.cont u)) := by
  simp only [kAt2, h, hq, ↓reduceIte]

theorem kAt2_checks {p : Prediction A}
    (h : predict pc st at1 frame1.length (D.startOf u)
      (D.predictArgs u at1 frame1 (D.startOf u)) = some p)
    (hq : qualifies p n nf0 (at1.nextFree - nf0) (segmentCount n threads) D.maxCells = true)
    (hc : checks D p (kReady D threads n p) (List.range' 3 (firstIter - 2)) u q) :
    kAt2 D threads pc st n nf0 at1 frame1 u q := by
  simp only [kAt2, h, hq, Bool.true_eq_false, ↓reduceIte]; exact hc

variable {p : Prediction A}

theorem kReady_ready (h : D.unseenIsEmpty v p (bounds n (segmentCount n threads)) = true) :
    kReady D threads n p v (.ready p n v) := by
  simp only [kReady, h, ↓reduceIte]

theorem kReady_cont (h : D.unseenIsEmpty v p (bounds n (segmentCount n threads)) = false) :
    kReady D threads n p v (.exit (.cont v)) := by
  simp only [kReady, h, Bool.false_eq_true, ↓reduceIte]

end

/-! ## The pass -/

section
variable {D : Driver S E C A} {M : SegMachine S E A G} {threads : Nat} {s : S}

/-- A pass whose tests left it. -/
theorem body_of_exit {o : Outcome S E} (h : prep D threads s (.exit o)) : body D M threads s o :=
  ⟨_, h, rfl⟩

/-- A pass that dispatched. -/
theorem body_of_ready {p : Prediction A} {n : Nat} {v : S} (h : prep D threads s (.ready p n v))
    {d : Option S} (hd : Dispatch M p (bounds n (segmentCount n threads)) (D.prepare v (reach p n)) d) :
    body D M threads s (match d with | none => .abort | some w => .cont w) :=
  ⟨_, h, d, hd, by cases d <;> rfl⟩

end

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
