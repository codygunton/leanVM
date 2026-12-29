module

public import ProverAsm.Model.Execute.Arms
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.NoReady
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.OneGo
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.Model

/-!
# `segments::run`'s serial part (x86-64): the model from iteration 2 to `predict`'s loop

- `Two`: iteration 2 at `u` in a pass that dispatches: the walk there, and what `predict`'s tests before its loop say of the two starts;
  `two_of_ready`: a pass with a dispatch has it;
- `Tw`: the pass from the loop's head at `s` through the mark's state `y` and iteration 1 at `t` to iteration 2 at `u`, with the
  ghosts that hold iteration 2's numbers; `Tw.predM`: `PredM` there.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open ProverAsm.Model.Execute (WalkState Stream Cell interpMark walkEmits)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Model.Segments
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverAsm.Statement.TranscriptTier (Region)

@[expose] public section

variable [Kraken.Labels]

/-- The steps at iteration 2. -/
def it2Es (c : Ctx) (s y t : WalkState GPow) (mk : Nat) (es' : List Emit) : List Emit :=
  it1Es c s y mk es' ++ walkEmits c.plan c.prog (.at y.2.1.pc mk 2) t.2.2 t.1 t.2.1

/-- A state's start. -/
abbrev stO (c : Ctx) (x : WalkState GPow) : Start := (execDriver (T := GPow) c.plan).startOf x

/-- `frame1`'s cells. -/
def f1Of (c : Ctx) (y t : WalkState GPow) : List Cell :=
  (execDriver (T := GPow) c.plan).cells t t.2.1.fp (t.2.1.fp + grew y t)

/-- **Iteration 2 at `u`**, from iteration 1 at `t` and the mark `mk` at `y`. -/
structure Two (c : Ctx) (y t u : WalkState GPow) (mk : Nat) : Prop where
  walk : Walk (execInterp c.plan) (.at y.2.1.pc mk 2) t (.ok (true, u))
  size : u.2.1.streams.size = t.2.1.streams.size

/-- **`predict`'s tests of the two starts passed.** -/
structure TwoT (c : Ctx) (y t u : WalkState GPow) (mk : Nat) : Prop where
  fpLt : t.2.1.fp < u.2.1.fp
  nfLe : t.2.1.nextFree ≤ u.2.1.nextFree
  le : ∀ i < t.2.1.streams.size, curs c t i ≤ curs c u i
  one : curs c u mk - curs c t mk = 1
  len : grew y t = u.2.1.fp - t.2.1.fp

/-- **The marked stream is short**, at the state `y` where the first walk of the pass from `s` stops. -/
def Short (c : Ctx) (s : WalkState GPow) : Prop :=
  ∀ (y : WalkState GPow) (mk : Nat), Walk (execInterp c.plan) .first s (.ok (true, y)) → interpMark c.plan y.2.1.pc = some mk →
    streamLen y mk ≤ 2 ^ 47

/-- **The pass to iteration 2**, and iteration 2's `fp` (105), `next_free` (106) and streams' count (108). -/
structure Tw (c : Ctx) (s y t u : WalkState GPow) (mk : Nat) (e : BitVec 64 × Nat) (sm : Stream) (es' : List Emit)
    (g : Nat → BitVec 64) : Prop where
  one : One c s y t mk e sm es' g
  two : Two c y t u mk
  clean : t.1.Clean
  small : grew y t ≤ 65536
  fp2 : (g 105).toNat / 2 ^ 32 = u.2.1.fp
  nf2 : (g 106).toNat % 2 ^ 32 = u.2.1.nextFree
  cnt2 : g 108 = BitVec.ofNat 64 t.2.1.streams.size

/-- The pass as `predict`'s loop has it. -/
def twX (c : Ctx) (s y t u : WalkState GPow) (mk : Nat) (es' : List Emit) (bl : List Region) (tb : Option GPowHdr) : PredX where
  it := itOf c
  s := s
  y := y
  t := t
  u := u
  ms := mk
  n := streamLen y mk
  f1 := f1Of c y t
  es' := it2Es c s y t mk es'
  bl := bl
  tb := tb

end

public section

/-! ## `predict`'s tests before its loop -/

section
variable {A : Type} {pc ms n i : Nat} {a1 a2 : Start} {args : Option (List A)}

/-- **What a prediction says of the two starts.** -/
theorem predict_facts {p : Prediction A} (h : predict pc ms a1 n a2 args = some p) :
    a1.fp < a2.fp ∧ a1.nextFree ≤ a2.nextFree ∧ (List.zip a2.cursors a1.cursors).all (fun c ↦ Nat.ble c.2 c.1) = true ∧
      (List.zipWith (· - ·) a2.cursors a1.cursors).getD ms 0 = 1 ∧ a2.fp - a1.fp = n ∧ p.stride = a2.fp - a1.fp := by
  unfold predict at h
  split at h
  · cases h
  rename_i h1
  split at h
  · cases h
  rename_i h2
  dsimp only at h
  split at h
  · cases h
  rename_i h3
  rcases args with _ | args
  · cases h
  simp only [Option.map_some, Option.some.injEq] at h
  subst h
  exact ⟨by omega, by omega, by simpa using h2, by_contra fun h ↦ h3 (.inl h), by_contra fun h ↦ h3 (.inr h), rfl⟩

/-- **Every test passed.** -/
theorem predict_some (h1 : a1.fp < a2.fp) (h2 : a1.nextFree ≤ a2.nextFree)
    (h3 : ∀ i (h2 : i < a2.cursors.length) (h1 : i < a1.cursors.length), a1.cursors[i] ≤ a2.cursors[i])
    (h4 : (List.zipWith (· - ·) a2.cursors a1.cursors).getD ms 0 = 1) (h5 : a2.fp - a1.fp = n) :
    predict pc ms a1 n a2 args = args.map fun args ↦
      { pc, stream := ms, at2 := a2, stride := a2.fp - a1.fp, dnf := a2.nextFree - a1.nextFree
        dcur := List.zipWith (· - ·) a2.cursors a1.cursors, args } := by
  have hall : ¬ (List.zip a2.cursors a1.cursors).all (fun c ↦ Nat.ble c.2 c.1) = false := by
    rw [Bool.not_eq_false, List.all_eq_true]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [List.length_zip] at hi
    rw [List.getElem_zip]
    exact Nat.ble_eq.mpr (h3 i (by omega) (by omega))
  unfold predict
  rw [ite_eq_right (by omega), ite_eq_right hall]
  exact ite_eq_right fun h ↦ h.elim (absurd h4) (absurd h5)

/-- A cursor that did not go down. -/
theorem zip_le (h : (List.zip a2.cursors a1.cursors).all (fun c ↦ Nat.ble c.2 c.1) = true) (h2 : i < a2.cursors.length)
    (h1 : i < a1.cursors.length) : a1.cursors[i] ≤ a2.cursors[i] := by
  have hz : i < (List.zip a2.cursors a1.cursors).length := by rw [List.length_zip]; omega
  have := List.all_eq_true.mp h _ (List.getElem_mem hz)
  rw [List.getElem_zip] at this
  exact Nat.le_of_ble_eq_true this

/-- A cursor's step. -/
theorem step_getD (h2 : i < a2.cursors.length) (h1 : i < a1.cursors.length) :
    (List.zipWith (· - ·) a2.cursors a1.cursors).getD i 0 = a2.cursors[i] - a1.cursors[i] := by
  have hz : i < (List.zipWith (· - ·) a2.cursors a1.cursors).length := by rw [List.length_zipWith]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hz, List.getElem_zipWith]
  rfl

end

section
variable [Kraken.Labels] {c : Ctx} {s y t u v : WalkState GPow} {mk n i : Nat} {p : Prediction Arg} {e : BitVec 64 × Nat}
  {sm : Stream} {es' : List Emit} {g g' : Nat → BitVec 64}

/-! ## The cursors and `frame1` -/

theorem curs_len (c : Ctx) (x : WalkState GPow) : (stO c x).cursors.length = x.2.1.streams.size := by
  simp [stO, Driver.startOf, execDriver, execInterp, ProverAsm.Model.Execute.interpCursors]

theorem curs_get {x : WalkState GPow} (h : i < (stO c x).cursors.length) : (stO c x).cursors[i] = curs c x i := by
  unfold curs
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

theorem f1Of_len : (f1Of c y t).length = grew y t := by
  simp [f1Of, execDriver, cellRange]

theorem f1Of_get (h : i < (f1Of c y t).length) : (f1Of c y t)[i] = t.1.cells (t.2.1.fp + i) := by
  simp [f1Of, execDriver, cellRange]

/-! ## A pass that dispatches -/

omit [Kraken.Labels] in
/-- The frames of a prediction that qualifies bound the stream. -/
theorem short_of_reach {f k sd nf0 nf dn : Nat} (hs : 0 < sd) (h1 : f + (k - 3 + 1) * sd ≤ nf0) (h2 : nf0 ≤ nf)
    (h3 : nf + (k - 3) * dn < 268435456) : k ≤ 2 ^ 47 := by
  have h7 : (k - 3 + 1) * 1 ≤ (k - 3 + 1) * sd := Nat.mul_le_mul_left _ hs
  generalize (k - 3 + 1) * sd = z at h1 h7
  generalize (k - 3) * dn = z' at h3
  omega

/-- **`predict` gave a prediction**: its tests of the two starts passed. -/
theorem TwoT.of_predict {args : Option (List Arg)} (hk : mk < t.2.1.streams.size) (hsz : u.2.1.streams.size = t.2.1.streams.size)
    (hp : predict y.2.1.pc mk (stO c t) (f1Of c y t).length (stO c u) args = some p) : TwoT c y t u mk := by
  obtain ⟨f1, f2, f3, f4, f5, -⟩ := predict_facts hp
  have l2 := (curs_len c u).trans hsz
  have l1 := curs_len c t
  refine ⟨f1, f2, fun i hi ↦ ?_, ?_, (f1Of_len (c := c) (y := y) (t := t)).symm.trans f5.symm⟩
  · have := zip_le f3 (i := i) (l2 ▸ hi) (l1 ▸ hi)
    exact (curs_get (c := c) (l1 ▸ hi)).symm.trans_le (this.trans_eq (curs_get (c := c) (l2 ▸ hi)))
  · rw [← curs_get (c := c) (x := u) (l2 ▸ hk), ← curs_get (c := c) (x := t) (l1 ▸ hk)]
    exact (step_getD (l2 ▸ hk) (l1 ▸ hk)).symm.trans f4

/-- **The marked stream of a pass that dispatches is short**: every iteration's frame lies below `MAX_CELLS`. -/
theorem short_of_ready (hw1 : Walk (execInterp c.plan) .first s (.ok (true, y)))
    (h : prep (execDriver (T := GPow) c.plan) c.threads y (.ready p n v)) : Short c s := by
  intro y' mk hw1' hm
  cases Walk.det hw1 hw1'
  have hD : (execDriver (T := GPow) c.plan).mark ((execDriver (T := GPow) c.plan).pc y) = some mk := hm
  rw [prep_eq _ _ hD] at h
  obtain ⟨t, hw, h⟩ := walkThen_ready h
  unfold kAt1 at h
  split at h
  · cases h
  obtain ⟨u, hu, h⟩ := walkThen_ready h
  unfold kAt2 at h
  split at h
  · cases h
  rename_i p' hp
  split at h
  · cases h
  rename_i hq
  have hq' := Bool.eq_true_of_not_eq_false hq
  obtain ⟨f1, -, -, -, -, f6⟩ := predict_facts hp
  obtain ⟨-, h1, -, h3⟩ := qualifies_eq_true.mp hq'
  have hat := predict_at2 hp
  have hnf : y.2.1.nextFree ≤ u.2.1.nextFree :=
    (Reaches.nextFree_le (ProverAsm.Model.Execute.arms GPow) (hw.reaches.trans hu.reaches))
  unfold Reserved at h1
  unfold reach at h3
  rw [hat] at h1 h3
  exact short_of_reach (f6 ▸ Nat.sub_pos_of_lt f1) h1 hnf (h3.trans_eq rfl)

/-! ## The pass -/

end

section
variable [Host] {c : Ctx} {s y t u v : WalkState GPow} {mk n i : Nat} {p : Prediction Arg} {e : BitVec 64 × Nat}
  {sm : Stream} {es' : List Emit} {g g' : Nat → BitVec 64}

theorem Tw.congr (h : Tw c s y t u mk e sm es' g)
    (hg : ∀ j ∈ [47, 51, 55, 56, 57, 58, 61, 62, 64, 105, 106, 108], g' j = g j) : Tw c s y t u mk e sm es' g' where
  one := h.one.congr fun j hj ↦ hg j (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
    tauto)
  two := h.two
  clean := h.clean
  small := h.small
  fp2 := by rw [hg 105 (by decide)]; exact h.fp2
  nf2 := by rw [hg 106 (by decide)]; exact h.nf2
  cnt2 := by rw [hg 108 (by decide)]; exact h.cnt2

end

section
variable [Kraken.Labels] {c : Ctx} {s y t u v : WalkState GPow} {mk n i : Nat} {p : Prediction Arg} {e : BitVec 64 × Nat}
  {sm : Stream} {es' : List Emit} {g g' : Nat → BitVec 64}

/-- The length of the mark's stream (57). -/
theorem One.n57 (h : One c s y t mk e sm es' g) : g 57 = BitVec.ofNat 64 (streamLen y mk) := by
  have h1 := h.it1.present
  have h2 := h.it1.size
  have h3 : streamLen y mk = (sm.entries.map (·.size)).getD 0 := by
    unfold streamLen
    rw [h.it1.stream]
    rfl
  rw [h.len, h3]
  cases he : sm.entries with
  | none =>
    rw [he] at h1
    have h0 : e.1 = 0#64 := by simpa using h1
    rw [ite_eq_left h0]
    rfl
  | some a =>
    rw [he] at h1
    have h0 : e.1 ≠ 0#64 := by simpa using h1
    rw [ite_eq_right h0, ← h2 a he]
    rfl

/-- The mark's stream is one of the run's. -/
theorem One.mkLt (h : One c s y t mk e sm es' g) : mk < t.2.1.streams.size := by
  have h1 : t.2.1.streams.size = y.2.1.streams.size := by simpa using congrArg Array.size h.it1.entries
  rw [h1]
  exact (Array.getElem?_eq_some_iff.mp h.it1.stream).1

section
variable (h : Tw c s y t u mk e sm es' g)
include h

/-- The rows at iteration 2. -/
theorem Tw.rows : PassRows c s y u (it2Es c s y t mk es') := h.one.rows.next h.clean h.two.walk

/-- **A test of the two starts that fails** ends the pass with `continue 'loops` from iteration 2. -/
theorem Tw.quits (hn : ¬ TwoT c y t u mk) : prep (execDriver (T := GPow) c.plan) c.threads y (.exit (.cont u)) :=
  (prep_eq (execDriver c.plan) c.threads h.one.it1.mark _).mpr
    (walkThen_ok h.one.it1.walk2 (kAt1_go (Nat.not_lt.mpr h.small) (walkThen_ok h.two.walk (kAt2_none
      (Option.eq_none_iff_forall_ne_some.mpr fun _ hp ↦ hn (.of_predict h.one.mkLt h.two.size hp))))))

/-- **Back to the loop's head from iteration 2.** -/
theorem Tw.back (hp : prep (execDriver (T := GPow) c.plan) c.threads y (.exit (.cont u))) :
    Cont c u ∧ ContE c u (it2Es c s y t mk es') :=
  ⟨cont_of_prep c h.one.cont h.one.it1.walk1 hp, h.rows.contE h.one.it1.walk1 hp⟩

/-- **`predict`'s loop's facts of the model.** -/
theorem Tw.predM (hT : TwoT c y t u mk) (hn : streamLen y mk ≤ 2 ^ 47) (bl : List Region) (tb : Option GPowHdr) :
    PredM c (twX c s y t u mk es' bl tb) where
  cont := h.one.cont
  rows := h.rows
  walk := h.one.it1.walk1
  mark := h.one.it1.mark
  nLen := rfl
  rest q hq := (prep_eq (execDriver c.plan) c.threads h.one.it1.mark q).mpr
    (walkThen_ok h.one.it1.walk2 (kAt1_go (Nat.not_lt.mpr h.small) (walkThen_ok h.two.walk hq)))
  tests a := by
    have l2 := (curs_len c u).trans h.two.size
    have l1 := curs_len c t
    refine predict_some hT.fpLt hT.nfLe (fun i h2 h1 ↦ ?_) ?_ (hT.len.symm.trans (f1Of_len (c := c) (y := y) (t := t)).symm)
    · exact (curs_get (c := c) h1).trans_le ((hT.le i (l1 ▸ h1)).trans_eq (curs_get (c := c) h2).symm)
    · refine (step_getD (l2 ▸ h.one.mkLt) (l1 ▸ h.one.mkLt)).trans ?_
      exact (congrArg₂ (· - ·) (curs_get (c := c) (x := u) (l2 ▸ h.one.mkLt)) (curs_get (c := c) (x := t) (l1 ▸ h.one.mkLt))).trans hT.one
  fpLt := hT.fpLt
  nfLe := hT.nfLe
  f1Len := (f1Of_len (c := c) (y := y) (t := t)).trans hT.len
  streams := h.two.size.symm
  msLt := h.one.mkLt.trans_eq h.two.size.symm
  nf0Le := Reaches.nextFree_le (ProverAsm.Model.Execute.arms GPow) h.one.it1.walk2.reaches
  ms32 := h.one.it1.ghosts.markLt
  f1Low := (f1Of_len (c := c) (y := y) (t := t)).trans_le h.small
  n47 := hn

end

end

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
