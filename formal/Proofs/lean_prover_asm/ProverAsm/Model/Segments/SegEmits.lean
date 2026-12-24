module

public import ProverAsm.Model.Segments.SegWalk
public import ProverAsm.Model.Execute.EmitM

/-!
# The rows a walk pushes, and a segment's against the serial run's

Each pass of `walk` pushes one row (`ProverAsm.Model.Execute.EmitM`): its emit, with the access
counts and the bytecode counts it reads, as the machine holds them before the pass (`PassRow`).
`WalkRows I row stop s rs`: the walk of the interpreter `I` from `s` to `stop` passes through the
states whose rows are `rs`, in order, `row` giving a state's.

* A segment's rows (`SegRows`): a pass's emit (`passEmit` on the segment's machine), the counts a
  segment's `bump` returns (`segCnt`: an own cell's in place, any other's in the overlay or as the
  overlay would enter it), and the segment's own bytecode counts.
* A serial walk's emits (`WalkRows` of `execInterp` with `stepEmit`) are `walkEmits`
  (`walkRows_walkEmits`).
* `walkStepE_sim`: under a simulation (`Simulates`), the simulating pass has the simulated pass's
  emit; `segRows_sim` lifts it to a segment's walk against the serial walk, as `segWalk_sim`.
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (WalkState Plan Run Mem GPowTable LawfulGPowTable ExecError walkStepM
  walkStep walkStepM_steps maxSteps maxIndex Simulates SimS Machine MachineM Fault Op
  runOpE stepAtE walkStepE passEmit keccakWriteE emitBase stepEmit walkEmits walkHead)

@[expose] public section

/-! ## The rows of a walk -/

section Rows

variable {S Er α : Type}

/-- **The rows of a walk**: the walk of `I` from `s` to `stop` passes through states whose rows,
by `row`, are `rs`, in order. -/
inductive WalkRows (I : Interp S Er) (row : S → α) (stop : Stop) : S → List α → Prop
  /-- The walk ends at `s`: it halts, fails, stops, or its pass fails. -/
  | done {s : S} : (I.head s ≠ .ok false ∨ reached I stop s = true ∨ ∃ e, I.step s = .error e) →
      WalkRows I row stop s []
  /-- A pass from `s` to `t`, its row `row s`. -/
  | next {s t : S} {rs : List α} : I.head s = .ok false → reached I stop s = false →
      I.step s = .ok t → WalkRows I row stop t rs → WalkRows I row stop s (row s :: rs)

/-- A walk's rows are unique. -/
theorem WalkRows.unique {I : Interp S Er} {row : S → α} {stop : Stop} {s : S} {rs rs' : List α}
    (h : WalkRows I row stop s rs) (h' : WalkRows I row stop s rs') : rs = rs' := by
  induction h generalizing rs' with
  | done hd =>
    cases h' with
    | done => rfl
    | next hh hr hs _ =>
      rcases hd with hd | hd | ⟨e, he⟩
      · exact absurd hh hd
      · rw [hr] at hd; cases hd
      · rw [hs] at he; cases he
  | next hh hr hs _ ih =>
    cases h' with
    | done hd =>
      rcases hd with hd | hd | ⟨e, he⟩
      · exact absurd hh hd
      · rw [hr] at hd; cases hd
      · rw [hs] at he; cases he
    | next _ _ hs' hw' =>
      rw [hs] at hs'; cases hs'
      rw [ih hw']

/-- **Every walk has rows**: those of the states it passes through. -/
theorem Walk.rows {I : Interp S Er} (row : S → α) {stop : Stop} {s : S} {r : Except Er (Bool × S)}
    (h : Walk I stop s r) : ∃ rs, WalkRows I row stop s rs := by
  induction h with
  | halt hh => exact ⟨[], .done (.inl (by rw [hh]; simp))⟩
  | fault hh => exact ⟨[], .done (.inl (by rw [hh]; simp))⟩
  | stopped _ hr => exact ⟨[], .done (.inr (.inl hr))⟩
  | fail _ _ hs => exact ⟨[], .done (.inr (.inr ⟨_, hs⟩))⟩
  | next hh hr hs _ ih =>
    obtain ⟨rs, hrs⟩ := ih
    exact ⟨_, .next hh hr hs hrs⟩

/-- **A walk's result is unique.** -/
theorem Walk.det {I : Interp S Er} {stop : Stop} {s : S} {r r' : Except Er (Bool × S)}
    (h : Walk I stop s r) (h' : Walk I stop s r') : r = r' := by
  induction h generalizing r' with
  | halt hh => cases h' <;> simp_all
  | fault hh => cases h' <;> simp_all
  | stopped hh hr => cases h' <;> simp_all
  | fail hh hr hs => cases h' <;> simp_all
  | next hh hr hs _ ih =>
    cases h' with
    | halt hh' => rw [hh] at hh'; cases hh'
    | fault hh' => rw [hh] at hh'; cases hh'
    | stopped _ hr' => rw [hr] at hr'; cases hr'
    | fail _ _ hs' => rw [hs] at hs'; cases hs'
    | next _ _ hs' hw' => rw [hs] at hs'; cases hs'; exact ih hw'

/-- **The rows of a serial piece**: from `s` to `t` the walk of `I` passes through states whose rows,
by `row`, are `rs`, in order. -/
inductive ReachRows (I : Interp S Er) (row : S → α) : S → S → List α → Prop
  | refl (s : S) : ReachRows I row s s []
  | step {s t u : S} {rs : List α} : I.head s = .ok false → I.step s = .ok t →
      ReachRows I row t u rs → ReachRows I row s u (row s :: rs)

theorem ReachRows.trans {I : Interp S Er} {row : S → α} {s t u : S} {rs rs' : List α}
    (h : ReachRows I row s t rs) (h' : ReachRows I row t u rs') : ReachRows I row s u (rs ++ rs') := by
  induction h with
  | refl => exact h'
  | step hh hs _ ih => exact .step hh hs (ih h')

theorem ReachRows.reaches {I : Interp S Er} {row : S → α} {s t : S} {rs : List α}
    (h : ReachRows I row s t rs) : Reaches I s t := by
  induction h with
  | refl s => exact .refl s
  | step hh hs _ ih => exact .step hh hs ih

theorem Reaches.rows {I : Interp S Er} (row : S → α) {s t : S} (h : Reaches I s t) :
    ∃ rs, ReachRows I row s t rs := by
  induction h with
  | refl s => exact ⟨[], .refl s⟩
  | step hh hs _ ih => obtain ⟨rs, h⟩ := ih; exact ⟨_, .step hh hs h⟩

/-- A walk that stopped at `t` passes, from `s` to `t`, through the states of its rows. -/
theorem WalkRows.reach {I : Interp S Er} {row : S → α} {stop : Stop} {s t : S} {rs : List α}
    (hw : Walk I stop s (.ok (true, t))) (h : WalkRows I row stop s rs) : ReachRows I row s t rs := by
  generalize hr : (Except.ok (true, t) : Except Er (Bool × S)) = r at hw
  induction hw generalizing rs with
  | halt => cases hr
  | fault => cases hr
  | fail => cases hr
  | stopped hh hrc =>
    cases hr
    cases h with
    | done => exact .refl _
    | next _ hr' _ _ => rw [hrc] at hr'; cases hr'
  | next hh hrc hs _ ih =>
    cases h with
    | done hd =>
      rcases hd with hd | hd | ⟨e, he⟩
      · exact absurd hh hd
      · rw [hrc] at hd; cases hd
      · rw [hs] at he; cases he
    | next _ _ hs' hrs =>
      rw [hs] at hs'; cases hs'
      exact .step hh hs (ih hrs hr)

end Rows

/-! ## A segment's rows -/

section Seg

variable {T : Type} [GPowTable T] [SharedGPowTable T]

/-- The count a segment's `bump` of cell `c` returns (`segments.rs:659`): an own cell's in place,
any other's in the overlay, or as the overlay would enter it. -/
def segCnt (y : SegMem T) (c : Nat) : Nat := (y.slot c).1.count

/-- **The row a segment's pass pushes**: its emit, the counts the segment's `bump` returns, and the
segment's own bytecode counts (`Run::new`'s, zero at its start), before the pass. -/
def segPassRow (plan : Plan) (prog : LeanIsaProgram) (x : WalkState T × SegOut) :
    Execute.PassRow :=
  ⟨passEmit plan prog x.2.2.2 (toSegMem x) x.2.1, segCnt (toSegMem x), x.2.1.bytecodeCount⟩

/-- **A segment's rows**: those of the passes of its walk to `stop` from `x`. -/
abbrev SegRows (plan : Plan) (prog : LeanIsaProgram) (stop : Stop) (x : WalkState T × SegOut)
    (rs : List Execute.PassRow) : Prop :=
  WalkRows (segInterp plan) (segPassRow plan prog) stop x rs

end Seg

end

end ProverAsm.Model.Segments

namespace ProverAsm.Model.Execute

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open scoped SimTac

@[expose] public section

/-! ## A simulation keeps the emits -/

section EmitSim

variable {M N : Type} [Machine M] [Machine N] {Esc : N → Prop} {R : M → N → Prop}
  (hS : Simulates Esc R)
include hS

set_option hygiene false in
local macro_rules | `(tactic| sim_step) => `(tactic| first
  | with_reducible_and_instances exact putCountedS_sim hS _ _
  | with_reducible_and_instances exact gLogOrS_sim hS _ _ maxCells_le_maxIndex
  | with_reducible_and_instances exact gLogOrS_sim hS _ _ hsz
  | with_reducible_and_instances exact runHintS_sim hS _ _ _ _ _
  | with_reducible_and_instances exact runArithS_sim hS _ _ _ _ _ _ _
  | with_reducible_and_instances exact keccakReadsS_sim hS _)

theorem keccakWriteE_sim (base : Nat) (flags : KeccakFlags) (output : KeccakState) :
    SimS Esc R Eq (keccakWriteE base flags output : MachineM M (Vector UInt64 4))
      (keccakWriteE base flags output) := by
  unfold keccakWriteE; sim

set_option hygiene false in
local macro_rules | `(tactic| sim_step) => `(tactic|
  with_reducible_and_instances exact keccakWriteE_sim hS _ _ _)

/-- **An instruction's emit, simulated**: from a shifted run and Keccak steps with a prefix, the
simulating instruction pushes the simulated one's row. -/
theorem runOpE_sim (d : Nat) (bc : Nat → Nat) (pre : Array KeccakState) {plan : Plan}
    (hsz : plan.prog.size ≤ maxIndex) (prog : LeanIsaProgram) (ks : Array KeccakState) (r : Run)
    (op : Op) :
    SimS Esc R (fun x y ↦ x = ((y.1.1.shift d bc, pre ++ y.1.2), y.2))
      (runOpE plan prog (pre ++ ks) (r.shift d bc) op : MachineM M _)
      (runOpE plan prog ks r op) := by
  unfold runOpE; cases op <;> sim
  -- `KECCAK` appends its lanes after the prefix.
  exact SimS.pure (by simp only [Array.append_push])

/-- **A step's emit past the checks, simulated** (`stepAtS_sim` with the emit). -/
theorem stepAtE_sim (d : Nat) (bc : Nat → Nat) (pre : Array KeccakState) {plan : Plan}
    (hsz : plan.prog.size ≤ maxIndex) (prog : LeanIsaProgram) (ks : Array KeccakState) (r : Run) :
    SimS Esc R (fun x y ↦ x = ((y.1.1.shift d bc, pre ++ y.1.2), y.2))
      (stepAtE plan prog (pre ++ ks) (r.shift d bc) : MachineM M _)
      (stepAtE plan prog ks r) := by
  unfold stepAtE
  have hfold : ∀ (l : List (RHint × Nat)) (r : Run),
      SimS Esc R (fun r0 r1 ↦ r0 = r1.shift d bc)
        (l.foldlM (fun r (h, sid) ↦ runHintS r h sid) (r.shift d bc) : MachineM M Run)
        (l.foldlM (fun r (h, sid) ↦ runHintS r h sid) r) := by
    intro l
    induction l with
    | nil => intro r; exact SimS.pure rfl
    | cons x l ih =>
      intro r
      rw [List.foldlM_cons, List.foldlM_cons]
      exact SimS.bind (runHintS_sim hS d bc r x.1 x.2) (fun _ _ h ↦ h ▸ ih _) fun b ↦ ⟨_, rfl⟩
  rw [Run.shift_pc]
  refine SimS.bind (hfold _ r) (fun r0 r1 h ↦ ?_) fun b ↦ ⟨_, rfl⟩
  subst h
  refine SimS.bind (SimS.gGrowS hS _) (fun _ _ _ ↦ ?_) fun b ↦ ⟨b, rfl⟩
  refine SimS.congr_left ?_ (runOpE_sim hS d bc pre hsz prog ks _ _)
  dsimp only [Run.shift]
  refine congrArg (fun r ↦ runOpE plan prog (pre ++ ks) r plan.prog[r.pc]!) ?_
  simp only [Run.mk.injEq, true_and]
  funext i
  split <;> omega

/-- **A pass's emit, simulated**: where the simulated pass pushes the row of emit `e`, the
simulating pass, from a shifted run, pushes the row of `e` too (`walkStepM_sim` with the emit). -/
theorem walkStepE_sim {plan : Plan} {prog : LeanIsaProgram} {ks ks' : Array KeccakState} {m : M}
    {n n' : N} {r r' : Run} {e : Trace.Emit} {d : Nat} {bc : Nat → Nat} {pre : Array KeccakState}
    (hsz : plan.prog.size ≤ maxIndex) (h : R m n)
    (hs : walkStepE plan prog ks n r = .ok ((n', r', ks'), e)) (hlim : d + r.steps < maxSteps) :
    Esc n' ∨ ∃ m', walkStepE plan prog (pre ++ ks) m (r.shift d bc) =
      .ok ((m', r'.shift d bc, pre ++ ks'), e) ∧ R m' n' := by
  unfold walkStepE at hs
  split at hs
  · cases hs
  rcases hst : stepAtE plan prog ks r n with err | ⟨⟨⟨r1, ks1⟩, e1⟩, n1⟩
  · rw [hst] at hs; cases hs
  rw [hst] at hs
  cases hs
  rcases (stepAtE_sim hS d bc pre hsz prog ks r).2 m n _ _ h hst with he | ⟨a, m1, hm1, rfl, hr⟩
  · exact .inl he
  refine .inr ⟨m1, ?_, hr⟩
  unfold walkStepE
  have hc : ¬(maxSteps ≤ (r.shift d bc).steps ∨ Machine.abandoned m = true) := by
    rw [hS.abandoned m n h, Run.shift_steps]
    simp only [Bool.false_eq_true, or_false, Nat.not_le]
    exact hlim
  simp only [hc, ↓reduceIte, hm1]
  rfl

end EmitSim

end

end ProverAsm.Model.Execute

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (WalkState Plan Run Mem GPowTable LawfulGPowTable ExecError walkStepM
  walkStep walkStepM_steps maxSteps maxIndex Simulates walkStepE passEmit walkStep_eq_M
  walkStepE_of_M walkStepE_sim)

@[expose] public section

variable {T : Type} [GPowTable T] [SharedGPowTable T]

/-- The emit of a serial pass from the walk's state. -/
def memEmit (plan : Plan) (prog : LeanIsaProgram) (u : WalkState T) : Trace.Emit :=
  passEmit plan prog u.2.2 u.1 u.2.1

/-- **A segment's rows are the serial walk's**: under a relation the serial memory simulates the
segment's machine by, the serial walk to the segment's stop (`segWalk_sim`) passes through states
whose emits are the segment's rows' emits, in order. -/
theorem segRows_sim [LawfulGPowTable T] {ctx : SegCtx T} {R : Mem T → SegMem T → Prop}
    (hS : Simulates (SegEsc ctx) R) {plan : Plan} {prog : LeanIsaProgram}
    (hsz : plan.prog.size ≤ maxIndex) {stop : Stop}
    {x y : WalkState T × SegOut} {d : Nat} {bc : Nat → Nat} {pre : Array KeccakState}
    (hw : Walk (segInterp (T := T) plan) stop x (.ok (true, y)))
    (hy : ¬ SegEsc ctx (toSegMem y)) (hlim : d + y.2.1.steps ≤ maxSteps)
    {rs : List Execute.PassRow} (hrs : SegRows plan prog stop x rs) :
    ∀ {u : WalkState T}, R u.1 (toSegMem x) → u.2.1 = x.2.1.shift d bc →
      u.2.2 = pre ++ x.2.2.2 →
      WalkRows (execInterp plan) (memEmit plan prog) stop u (rs.map (·.emit)) := by
  generalize hr : (Except.ok (true, y) : Except ExecError (Bool × (WalkState T × SegOut))) = r
    at hw
  induction hw generalizing rs with
  | halt => cases hr
  | fault => cases hr
  | fail => cases hr
  | @stopped x hh hrc =>
    cases hr
    intro u _ hrun _
    cases hrs with
    | done => exact .done (.inr (.inl (by rw [reached_shift plan stop _ u hrun]; exact hrc)))
    | next _ hr' _ _ => rw [hrc] at hr'; cases hr'
  | @next x z res hh hrc hst hwz ih =>
    subst hr
    intro u hu hrun hks
    cases hrs with
    | done hd =>
      rcases hd with hd | hd | ⟨e, he⟩
      · exact absurd hh hd
      · rw [hrc] at hd; cases hd
      · rw [hst] at he; cases he
    | @next _ z' rs' _ _ hst' hrs' =>
      rw [hst] at hst'; cases hst'
      obtain ⟨y', hw', hz, hz1⟩ := segStep_eq hst
      have hsteps := segWalk_steps hwz
      have hlt : d + x.2.1.steps < maxSteps := by
        have := (walkStepM_steps hw').1; omega
      have hE := walkStepE_of_M (prog := prog) hw'
      rcases walkStepE_sim hS (pre := pre) (d := d) (bc := bc) hsz hu hE hlt with he | ⟨u1, hu1, hr1⟩
      · exact absurd (segWalk_esc hS.esc hwz (hz ▸ he)) hy
      have hstep : walkStep plan u.2.2 u.1 u.2.1 = .ok (u1, z.2.1.shift d bc, pre ++ z.2.2.2) := by
        rw [← walkStep_eq_M, hrun, hks, ← Execute.walkStepE_fst plan prog, hu1]; rfl
      have hemit : memEmit plan prog u = (segPassRow plan prog x).emit := by
        show passEmit plan prog u.2.2 u.1 u.2.1 = passEmit plan prog x.2.2.2 (toSegMem x) x.2.1
        unfold passEmit
        rw [hrun, hks, hu1, hE]
      rw [List.map_cons, ← hemit]
      refine .next ?_ ?_ ?_ (ih hrs' rfl (u := (u1, z.2.1.shift d bc, pre ++ z.2.2.2))
        (hz ▸ hr1) rfl rfl)
      · show Execute.walkHead plan u.2.1 = _
        rw [hrun, walkHead_shift]; exact hh
      · rw [reached_shift plan stop _ u hrun]; exact hrc
      · show walkStep plan u.2.2 u.1 u.2.1 = _
        exact hstep

end

end ProverAsm.Model.Segments
