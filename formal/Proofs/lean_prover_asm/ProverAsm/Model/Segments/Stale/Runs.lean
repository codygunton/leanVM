module

public import ProverAsm.Model.Segments.Stale.CutDispatch
public import ProverAsm.Model.Segments.ReadyOf
public import ProverAsm.Model.Segments.SameRun
import ProverAsm.Heavy

/-!
# A run with segments is the serial walk, with unwritten reads or without them

`Alike s t`: two states of the walk with the same run, cells, counts, live links, stale links and unwritten reads, in their order. From alike states:

- **`loops_alike`**: a run with segments that halts, halts alike the serial walk, with its rows;
- **`loops_halts`**: a run with segments returns no error where the serial walk halts;
- `start_good`: the start of `execute_once` meets the premises.

No hypothesis on the statement's executor: past an unwritten read it fails, and the serial walk goes on.
-/

namespace ProverAsm.Model.Segments.Stale

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (Mem Plan Run WalkState GPowTable LawfulGPowTable ExecError maxIndex walkHead)

@[expose] public section

/-- **Two states of the walk that go on alike.** -/
def Alike (s t : WalkState GPow) : Prop := Sim (fun _ _ ↦ False) #[] s.1 t.1 ∧ s.2 = t.2

end

public section

/-! ## Walks and their rows -/

section Walks

variable {S Er α : Type} {I : Interp S Er} {row : S → α}

/-- A walk that halts passes the rows of a piece to a halting state. -/
theorem WalkRows.halts {stop : Stop} {s t : S} {rs : List α} (hw : Walk I stop s (.ok (false, t))) (h : WalkRows I row stop s rs) :
    ReachRows I row s t rs ∧ I.head t = .ok true := by
  generalize hr : (Except.ok (false, t) : Except Er (Bool × S)) = r at hw
  induction hw generalizing rs with
  | fault => cases hr
  | fail => cases hr
  | stopped => cases hr
  | halt hh =>
    cases hr
    cases h with
    | done => exact ⟨.refl _, hh⟩
    | next hh' => rw [hh] at hh'; cases hh'
  | next hh hrc hs _ ih =>
    cases h with
    | done hd =>
      rcases hd with hd | hd | ⟨e, he⟩
      · exact absurd hh hd
      · rw [hrc] at hd; cases hd
      · rw [hs] at he; cases he
    | next _ _ hs' hrs =>
      rw [hs] at hs'
      cases hs'
      obtain ⟨h1, h2⟩ := ih hrs hr
      exact ⟨.step hh hs h1, h2⟩

/-- A piece to a halting state is the walk to the end. -/
theorem ReachRows.walkRows {s t : S} {rs : List α} (h : ReachRows I row s t rs) (hh : I.head t = .ok true) :
    Walk I .never s (.ok (false, t)) ∧ WalkRows I row .never s rs := by
  induction h with
  | refl => exact ⟨.halt hh, .done (.inl (by rw [hh]; simp))⟩
  | step h1 h2 _ ih => exact ⟨.next h1 rfl h2 (ih hh).1, .next h1 rfl h2 (ih hh).2⟩

/-- The walk to the end from a state on it. -/
theorem Reaches.never {s t : S} {r : Except Er (Bool × S)} (h : Reaches I s t) (hw : Walk I .never s r) : Walk I .never t r := by
  induction h with
  | refl => exact hw
  | step hh hs _ ih =>
    cases hw with
    | halt h1 => rw [hh] at h1; cases h1
    | fault h1 => rw [hh] at h1; cases h1
    | stopped _ h1 => cases h1
    | fail _ _ h1 => rw [hs] at h1; cases h1
    | next _ _ h1 h2 =>
      rw [hs] at h1
      cases h1
      exact ih h2

end Walks

variable {plan : Plan} {s t u : WalkState GPow}

theorem Alike.symm (h : Alike s t) : Alike t s := by
  obtain ⟨h, he⟩ := h
  refine ⟨⟨h.toTwin.symm, h.goodN, h.goodM, fun x w hx ↦ .inl (h.obM x w hx), fun x w hx ↦ (h.obN x w hx).resolve_right id, ?_, h.tableN, h.tableM⟩, he.symm⟩
  rw [h.reads, Array.empty_append, Array.empty_append]

theorem Alike.trans (h : Alike s t) (h' : Alike t u) : Alike s u := by
  obtain ⟨h, he⟩ := h
  obtain ⟨h', he'⟩ := h'
  refine ⟨⟨h.toTwin.trans h'.toTwin, h.goodM, h'.goodN, fun x w hx ↦ .inl ?_, fun x w hx ↦ h.obM x w (h'.obM x w hx), ?_, h.tableM, h'.tableN⟩, he.trans he'⟩
  · exact (h'.obN x w ((h.obN x w hx).resolve_right id)).resolve_right id
  · rw [h.reads, h'.reads, Array.empty_append, Array.empty_append]

theorem Alike.refl (h : Good s.1) (hg : s.1.g.Inv) : Alike s s :=
  ⟨⟨⟨rfl, rfl, rfl, fun _ _ ↦ Iff.rfl⟩, h, h, fun _ _ hx ↦ .inl hx, fun _ _ hx ↦ hx, by rw [Array.empty_append], hg, hg⟩, rfl⟩

/-- A state has the same run as one alike. -/
theorem Alike.runOk (h : Alike s t) (hr : RunOk t.2.1) : RunOk s.2.1 := by rw [h.2]; exact hr

/-! ## The start -/

/-- **`execute_once` starts in a state from which the theorems below hold.** -/
theorem start_good (hsz : plan.prog.size ≤ 2 ^ 29) (hf : plan.mainFrame < Execute.maxCells) {v0 v1 : E} {m : Mem GPow} (h : startMem GPow plan (v0, v1) = .ok m) :
    Good m ∧ m.g.Inv ∧ RunOk (run0 plan) := by
  unfold startMem at h
  rcases h0 : (initMem GPow plan).put 0 v0 with e | m1
  · rw [h0] at h; cases h
  rw [h0] at h
  change Except.mapError _ (m1.put 1 v1) = _ at h
  have h1 : m1.put 1 v1 = .ok m := Execute.mapError_eq_ok h
  have hn : max (plan.prog.size + 2) plan.mainFrame < maxIndex := by
    have h2 : maxIndex = 2 ^ 30 := rfl
    have h3 : Execute.maxCells = 2 ^ 28 := rfl
    omega
  have hinv : ∀ t : GPow, LawfulGPowTable.Inv t → t.Inv := fun _ h ↦ h
  have hg := hinv _ (LawfulGPowTable.inv_new (T := GPow) hn)
  have hi : (initMem GPow plan).g = GPowTable.new (max (plan.prog.size + 2) plan.mainFrame) := by
    unfold initMem
    rw [Execute.Mem.g_ensure]
    rfl
  refine ⟨(((good_new _).ensure _).put h0).put h1, ?_, ⟨?_, hf.le⟩⟩
  · rw [put_g h1, put_g h0, hi]; exact hg
  · exact Nat.two_pow_pos 28

/-! ## Pieces from states alike -/

variable (hsz : plan.prog.size + 1 < maxIndex) (prog : LeanIsaProgram)

include hsz prog

/-- **A serial piece from one of two states alike is one from the other**, with the same rows. -/
theorem Alike.reach (h : Alike t s) (hr : RunOk s.2.1) {rs : List Trace.CountRow} (hp : ReachRows (execInterp plan) (serialRow plan prog) s u rs) :
    ∃ t', ReachRows (execInterp plan) (serialRow plan prog) t t' rs ∧ Alike t' u ∧ RunOk u.2.1 := by
  obtain ⟨h1, h2⟩ := reaches_table hsz hp.reaches h.1.tableN hr
  obtain ⟨t', a, b, c⟩ := reachRows_twin (by omega) hp h.1 h.2 (by
    rintro (⟨_, _, h, -⟩ | h)
    · exact h
    · exact not_over h1 h)
  exact ⟨t', a, ⟨b, c⟩, h2⟩

omit hsz prog in
/-- The walk halts at both of two states alike, or at none. -/
theorem Alike.head (h : Alike t s) : (execInterp plan).head t = (execInterp plan).head s := by
  show walkHead plan t.2.1 = walkHead plan s.2.1
  rw [h.2]

/-- The serial walk halts from both of two states alike, or from none. -/
theorem Alike.halts (h : Alike t s) (hr : RunOk s.2.1) (hw : Walk (execInterp plan) .never s (.ok (false, u))) :
    ∃ u', Walk (execInterp plan) .never t (.ok (false, u')) := by
  obtain ⟨rs, hrs⟩ := hw.rows (serialRow plan prog)
  obtain ⟨h1, h2⟩ := WalkRows.halts hw hrs
  obtain ⟨t', h3, h4, -⟩ := h.reach hsz prog hr h1
  exact ⟨t', (ReachRows.walkRows h3 (h4.head.trans h2)).1⟩

/-! ## The dispatches -/

omit hsz in
/-- The rows of a merged dispatch, made serial. -/
private theorem segsCountRows_exist {p : Prediction Arg} {bs : List Nat} {segs c : Nat} {si s' : WalkState GPow} {gs : List SegOut} (h : RunSegs (segMachine plan) p bs c si (some (s', gs))) :
    ∀ (m m2 : WalkState GPow) (acc : Nat → Nat), mergeAll (segMachine plan) p bs segs c m gs = some m2 → ∃ rows, SegsCountRows plan prog p bs segs c si m acc rows := by
  generalize hx : (some (s', gs) : Option (WalkState GPow × List SegOut)) = x at h
  induction h generalizing s' gs with
  | done hle => exact fun _ _ _ _ ↦ ⟨_, .done hle⟩
  | failed => cases hx
  | @ran c si s1 g r rest hlt hw ho _ ih =>
    rcases rest with _ | ⟨s2, gs2⟩
    · cases hx
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    intro m m2 acc hm
    unfold mergeAll at hm
    cases hg : (segMachine plan).merge m g p (bs.getD (c + 1) 0) (Nat.beq (c + 1) segs) with
    | none => rw [hg] at hm; cases hm
    | some m1 =>
      rw [hg] at hm
      obtain ⟨rows, hrows⟩ := ih rfl m1 m2 (fun i ↦ acc i + g.1.bytecodeCount i) hm
      obtain ⟨rs, hrs⟩ := Walk.rows (segPassRow plan prog) hw
      exact ⟨_, .ran hlt hw ho hrs hg hrows⟩

/-- **A merged dispatch leaves a state alike one that the serial walk reaches.** -/
private theorem dispatch_alike {threads n : Nat} {p : Prediction Arg} {v w : WalkState GPow} (C : Exec.Ctx) (hv : Good v.1) (hg : v.1.g.Inv) (hrun : RunOk v.2.1)
    (hq : DispatchReady plan threads p n v) (hd : Dispatch (segMachine plan) p (bounds n (segmentCount n threads)) ((execDriver plan).prepare v (reach p n)) (some w)) :
    ∃ t, Reaches (execInterp plan) v t ∧ Alike t w := by
  have hd0 := hd
  generalize hx : (some w : Option (WalkState GPow)) = x at hd
  cases hd with
  | failed => cases hx
  | @ran s' gs hrs =>
    cases hm : mergeAll (segMachine plan) p (bounds n (segmentCount n threads)) ((bounds n (segmentCount n threads)).length - 1) 0 s' gs with
    | none => rw [hm] at hx; cases hx
    | some m2 =>
      rw [bounds_length, Nat.add_sub_cancel] at hm
      obtain ⟨rows, hrows⟩ := segsCountRows_exist prog hrs _ _ (fun _ ↦ 0) hm
      obtain ⟨t, h1, h2, h3⟩ := dispatch_stale hsz prog C hv hg hrun hq hd0 hrs hrows
      exact ⟨t, h1.reaches, h2, h3.symm⟩

/-! ## The runs with segments -/

/-- **A run with segments that halts is the serial walk**: from states alike it ends alike, with its rows. -/
theorem loops_alike (C : Exec.Ctx) {threads : Nat} {y : WalkState GPow} {rows : List Trace.CountRow} (h : LoopsRows plan prog threads s y rows) :
    ∀ {t : WalkState GPow}, Alike t s → RunOk s.2.1 → ∃ z, ReachRows (execInterp plan) (serialRow plan prog) t z rows ∧ Alike z y ∧ (execInterp plan).head z = .ok true := by
  induction h with
  | done hw hrs =>
    intro t ha hr
    obtain ⟨h1, h2⟩ := WalkRows.halts hw hrs
    obtain ⟨z, h3, h4, -⟩ := ha.reach hsz prog hr h1
    exact ⟨z, h3, h4, h4.head.trans h2⟩
  | brk hw hrs hq hrs' =>
    intro t ha hr
    have hq' := prep_serial hq
    rw [execDriver_toInterp] at hq'
    obtain ⟨h1, h2⟩ := WalkRows.halts hq' hrs'
    obtain ⟨z, h3, h4, -⟩ := ha.reach hsz prog hr ((hrs.reach hw).trans h1)
    exact ⟨z, h3, h4, h4.head.trans h2⟩
  | cont hw hrs _ hrr _ ih =>
    intro t ha hr
    obtain ⟨t', h1, h2, h3⟩ := ha.reach hsz prog hr ((hrs.reach hw).trans hrr)
    obtain ⟨z, h4, h5⟩ := ih h2 h3
    exact ⟨z, h1.trans h4, h5⟩
  | dispatch hw hrs hq hrr hd hrsg hsr _ ih =>
    intro t ha hr
    obtain ⟨t', h1, h2, h3⟩ := ha.reach hsz prog hr ((hrs.reach hw).trans hrr)
    obtain ⟨t1, h4, h5, h6⟩ := dispatch_stale hsz prog C h2.1.goodN h2.1.tableN h3 (ready_of_prep hq) hd hrsg hsr
    obtain ⟨t2, h7, h8, h9⟩ := h2.reach hsz prog h3 h4
    have h10 : Alike t1 _ := ⟨h5, h6.symm⟩
    obtain ⟨z, h11, h12⟩ := ih (h8.trans h10) (h10.symm.runOk h9)
    exact ⟨z, (h1.trans h7).trans h11, h12⟩

/-- **A run with segments returns no error where the serial walk halts.** -/
theorem loops_halts (C : Exec.Ctx) {threads : Nat} {err : ExecError} (h : Loops (execDriver plan) (segMachine plan) threads s (.error err)) :
    Good s.1 → s.1.g.Inv → RunOk s.2.1 → ∀ {y : WalkState GPow}, ¬ Walk (execInterp plan) .never s (.ok (false, y)) := by
  have hpiece : ∀ {s u y : WalkState GPow}, Reaches (execInterp plan) s u → Good s.1 → s.1.g.Inv → RunOk s.2.1 → Walk (execInterp plan) .never s (.ok (false, y)) →
      Good u.1 ∧ u.1.g.Inv ∧ RunOk u.2.1 ∧ Walk (execInterp plan) .never u (.ok (false, y)) := fun h h1 h2 h3 hw ↦
    ⟨reaches_good h h1, (reaches_table hsz h h2 h3).1, (reaches_table hsz h h2 h3).2, Reaches.never h hw⟩
  generalize hr : (Except.error err : Except ExecError (Option (WalkState GPow))) = r at h
  induction h with
  | fault hw =>
    intro _ _ _ y hy
    cases Walk.det (hw.never_of_error) hy
  | done => cases hr
  | err hw hb =>
    intro h1 h2 h3 y hy
    obtain ⟨q, hq, ho⟩ := hb
    rcases q with o | ⟨p, n, v⟩
    · cases ho
      have hq' := prep_serial hq
      rw [execDriver_toInterp] at hq'
      cases Walk.det hq' (Reaches.never hw.reaches hy)
    · obtain ⟨d, -, ho⟩ := ho
      cases d <;> cases ho
  | brk => cases hr
  | abort => cases hr
  | cont hw hb _ ih =>
    intro h1 h2 h3 y hy
    obtain ⟨q, hq, ho⟩ := hb
    have hq' := prep_serial hq
    rw [execDriver_toInterp] at hq'
    rcases q with o | ⟨p, n, v⟩
    · cases ho
      obtain ⟨a, b, c, d⟩ := hpiece (Reaches.trans hw.reaches hq') h1 h2 h3 hy
      exact ih hr a b c d
    · obtain ⟨d, hd, ho⟩ := ho
      cases d with
      | none => cases ho
      | some w =>
        cases ho
        obtain ⟨a, b, c, d⟩ := hpiece (Reaches.trans hw.reaches hq') h1 h2 h3 hy
        obtain ⟨t, h4, h5⟩ := dispatch_alike hsz prog C a b c (ready_of_prep hq) hd
        obtain ⟨-, -, c', d'⟩ := hpiece h4 a b c d
        obtain ⟨y', hy'⟩ := h5.symm.halts hsz prog c' d'
        exact ih hr h5.1.goodN h5.1.tableN (h5.symm.runOk c') hy'

end

end ProverAsm.Model.Segments.Stale

#guard_axioms ProverAsm.Model.Segments.Stale.loops_alike
#guard_axioms ProverAsm.Model.Segments.Stale.loops_halts
