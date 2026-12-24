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
