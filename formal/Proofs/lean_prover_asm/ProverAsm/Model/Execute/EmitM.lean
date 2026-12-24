module

public import ProverAsm.Model.Execute.Machine
public import ProverAsm.Model.Execute.Emit

/-!
# What a step hands the trace, over any machine

`walk` is generic over its machine (`ProverAsm.Model.Execute.Machine`), and so is the row each step
pushes: its `pc`, `fp` and instruction, the cells its reads count, and a `KECCAK`'s fill limbs, the
values the step itself read. `runOpE` is `runOpS` that also returns that row's content
(`Trace.Emit`), from the values it read; `stepAtE`, `walkStepE` the step and the pass that return it.
Forgetting the emit gives the interpreter back (`runOpE_fst`, `stepAtE_fst`, `walkStepE_fst`), so a
machine that steps the interpreter steps this one alike, and two machines that step alike hand the
trace the same emits.

On `Mem` the emit is `emitOf` (`Execute.Emit`) on the state the instruction runs from
(`runOpE_mem`), so a pass's emit is `stepEmit`'s where the pass succeeds (`walkStepE_mem`).
-/

namespace ProverAsm.Model.Execute

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover

@[expose] public section

section Generic

variable {M : Type} [Machine M]

open Machine

/-- A step's emit before its cells and fills: its `pc`, `fp` and instruction. -/
abbrev emitBase (prog : LeanIsaProgram) (r : Run) : Trace.Emit :=
  ⟨UInt32.ofNat r.pc, UInt32.ofNat r.fp, Trace.insAt prog r.pc, [], 0, Vector.replicate 4 0⟩

/-- `keccakWriteS`, returning a placed write's fills (`placeFillsOf` of the prior limbs of the
written cells), zero without a placed write. -/
def keccakWriteE (base : Nat) (flags : KeccakFlags) (output : KeccakState) :
    MachineM M (Vector UInt64 4) :=
  match flags.place with
  | some c => do
    let outs ← ((List.range flags.written).mapM fun j ↦ cellAt base j : Except Fault (List Nat))
    let words ← outs.mapM getS
    let prior := words.map fun w ↦ (w.c0, w.c1)
    (outs.zip (placeValue prior output c)).forM fun (a, (w0, w1)) ↦
      putCountedS a (E.ofLimbs w0 w1 0)
    pure (placeFillsOf prior (2 * c.val))
  | none => do
    (List.range flags.written).forM fun j ↦ do
      putCountedS (← cellAt base j)
        (cellsOfState output flags.outOdd ⟨j % 13, Nat.mod_lt _ (by decide)⟩)
    pure (Vector.replicate 4 0)

/-- **`runOpS` with the row it pushes**: the instruction over a machine, and the emit of its row,
its cells those `emitOf` names and its fills from the values it read. -/
def runOpE (plan : Plan) (prog : LeanIsaProgram) (ks : Array KeccakState) (r : Run) :
    Op → MachineM M ((Run × Array KeccakState) × Trace.Emit)
  | .xor a b c => do
    let r' ← runArithS true r a b c
    pure ((r', ks), { emitBase prog r with cells := [r.fp + a, r.fp + b, r.fp + c] })
  | .mul a b c => do
    let r' ← runArithS false r a b c
    pure ((r', ks), { emitBase prog r with cells := [r.fp + a, r.fp + b, r.fp + c] })
  | .set o k => do
    putCountedS (← cellAt r.fp o) k
    rowS 2
    pure (({ r with pc := r.pc + 1 }, ks), { emitBase prog r with cells := [r.fp + o] })
  | .deref o1 o2 o3 mode => do
    let fp := r.fp
    let a1 ← cellAt fp o1
    let p ← readS a1
    let some pAddr := asBase p | throw (.wildPointer p)
    let a2 ← match ← gLogBelowS pAddr maxCells with
      | some b =>
        if b + o2 < maxCells then pure (b + o2)
        else gLogOrS (pAddr * g ^ o2) maxCells (.wildPointer p)
      | none => gLogOrS (pAddr * g ^ o2) maxCells (.wildPointer p)
    let a3 ← cellAt fp o3
    match mode with
      | .cell => derefCellS a2 a3
      | .pc => do
        putS a2 (ofK (← gNotePowS (r.pc + 2)))
      | .fp => do
        putS a2 (ofK (← gNotePowS fp))
    bumpS a2
    bumpS a3
    rowS 3
    pure (({ r with pc := r.pc + 1 }, ks), { emitBase prog r with cells := [fp + o1, a2, fp + o3] })
  | .jump oc od of => do
    let fp := r.fp
    let ac ← cellAt fp oc
    let ad ← cellAt fp od
    let af ← cellAt fp of
    let c ← inK (← readS ac)
    let d ← inK (← readS ad)
    let f ← inK (← readS af)
    rowS 4
    let e := { emitBase prog r with cells := [fp + oc, fp + od, fp + of] }
    if c ≠ 0 then
      let pc ← gLogOrS d plan.prog.size (.notAGPower d)
      let fp ← gLogOrS f maxCells (.notAGPower f)
      pure (({ r with pc, fp }, ks), e)
    else pure (({ r with pc := r.pc + 1 }, ks), e)
  | .keccak mo tail b8 cap out x flags => do
    let fp := r.fp
    let offsets := keccakOffsets mo tail b8 cap out x
    let cells ← ((List.range 17).mapM fun c ↦ do
      let (o, s) := cellParts offsets c
      cellAt (← cellAt fp o) s : Except Fault (List Nat))
    let reads ← keccakReadsS cells
    let some lanes := keccakInputOf flags reads | throw .keccakInput
    let base ← cellAt fp out
    let placed ← keccakWriteE base flags (keccakF1600 lanes)
    rowS 5
    let outs := (List.range flags.written).map fun j ↦ fp + out + j
    pure (({ r with pc := r.pc + 1 }, ks.push lanes),
      { emitBase prog r with cells := cells ++ outs, fill := (keccakFill flags reads).lane, placed })

/-- **`stepAtS` with the row it pushes.** -/
def stepAtE (plan : Plan) (prog : LeanIsaProgram) (ks : Array KeccakState) (r : Run) :
    MachineM M ((Run × Array KeccakState) × Trace.Emit) := do
  let r ← (plan.hintsAt r.pc).foldlM (fun r (h, sid) ↦ runHintS r h sid) r
  gGrowS (max (r.pc + 2) r.fp)
  let r := { r with bytecodeCount := fun i ↦
    if i = r.pc then r.bytecodeCount i + 1 else r.bytecodeCount i }
  runOpE plan prog ks r plan.prog[r.pc]!

/-- **`walkStepM` with the row it pushes.** -/
def walkStepE (plan : Plan) (prog : LeanIsaProgram) (ks : Array KeccakState) (m : M) (r : Run) :
    Except ExecError ((M × Run × Array KeccakState) × Trace.Emit) :=
  if maxSteps ≤ r.steps ∨ Machine.abandoned m = true then throw ⟨r.pc, .stepLimit⟩
  else
    match stepAtE plan prog ks r m with
    | .error f => throw ⟨r.pc, f⟩
    | .ok (((r', ks'), e), m') => pure ((m', { r' with steps := r.steps + 1 }, ks'), e)

/-- **The row a pass pushes**: its emit, and the access counts and the bytecode counts it reads, as
the machine and the run hold them before the pass. -/
structure PassRow where
  emit : Trace.Emit
  mc : Nat → Nat
  bc : Nat → Nat

/-- A pass's emit, `default` where the pass fails. -/
def passEmit (plan : Plan) (prog : LeanIsaProgram) (ks : Array KeccakState) (m : M) (r : Run) :
    Trace.Emit :=
  match walkStepE plan prog ks m r with
  | .ok (_, e) => e
  | .error _ => ⟨0, 0, .setConstant 0 0, [], 0, Vector.replicate 4 0⟩

/-- Close an equation between two programs that agree but for what their last `pure` returns,
one of them mapped: push the map into the continuations, then compare them branch by branch. -/
local macro "prog_close" : tactic => `(tactic| repeat' (first
  | with_reducible rfl
  | (simp only [map_bind, map_pure, bind_pure_unit, bind_assoc])
  | (refine congrArg _ (funext fun _ ↦ ?_))
  | split
  | (simp only [*])))

theorem keccakWriteE_fst (base : Nat) (flags : KeccakFlags) (output : KeccakState) :
    (fun _ ↦ ()) <$> (keccakWriteE base flags output : MachineM M (Vector UInt64 4)) =
      keccakWriteS base flags output := by
  cases hp : flags.place <;>
    simp only [keccakWriteE, keccakWriteS, hp, map_bind, map_pure, bind_pure_unit]

/-- **Forgetting the emit, `runOpE` is `runOpS`.** -/
theorem runOpE_fst (plan : Plan) (prog : LeanIsaProgram) (ks : Array KeccakState) (r : Run)
    (op : Op) : (·.1) <$> (runOpE plan prog ks r op : MachineM M _) = runOpS plan ks r op := by
  cases op
  case keccak mo tail b8 cap out x flags =>
    simp only [runOpE, runOpS, ← keccakWriteE_fst, map_bind, bind_map_left]
    -- `keccakF1600` stays opaque: no check may evaluate it.
    generalize keccakF1600 = F
    refine congrArg (_ >>= ·) (funext fun cells ↦ ?_)
    refine congrArg (_ >>= ·) (funext fun reads ↦ ?_)
    rcases keccakInputOf flags reads with _ | lanes
    · rfl
    · simp only [map_bind, map_pure]
  case deref o1 o2 o3 mode =>
    simp only [runOpE, runOpS, map_bind]
    refine congrArg (_ >>= ·) (funext fun a1 ↦ ?_)
    refine congrArg (_ >>= ·) (funext fun p ↦ ?_)
    rcases asBase p with _ | pAddr
    · rfl
    · dsimp only
      prog_close
  all_goals simp only [runOpE, runOpS]; prog_close

/-- **Forgetting the emit, `stepAtE` is `stepAtS`.** -/
theorem stepAtE_fst (plan : Plan) (prog : LeanIsaProgram) (ks : Array KeccakState) (r : Run) :
    (·.1) <$> (stepAtE plan prog ks r : MachineM M _) = stepAtS plan ks r := by
  simp only [stepAtE, stepAtS, map_bind, runOpE_fst]

/-- **Forgetting the emit, `walkStepE` is `walkStepM`.** -/
theorem walkStepE_fst (plan : Plan) (prog : LeanIsaProgram) (ks : Array KeccakState) (m : M)
    (r : Run) :
    (walkStepE plan prog ks m r).map Prod.fst = walkStepM plan ks m r := by
  unfold walkStepE walkStepM
  split
  · rfl
  · rw [← stepAtE_fst plan prog, MachineM.map_apply]
    rcases stepAtE plan prog ks r m with _ | ⟨⟨⟨_, _⟩, _⟩, _⟩ <;> rfl

/-- A pass that succeeds pushes its emit. -/
theorem walkStepE_of_M {plan : Plan} {prog : LeanIsaProgram}
    {ks : Array KeccakState} {m : M} {r : Run} {y : M × Run × Array KeccakState}
    (h : walkStepM plan ks m r = .ok y) :
    walkStepE plan prog ks m r = .ok (y, passEmit plan prog ks m r) := by
  have hf := walkStepE_fst plan prog ks m r
  rw [h] at hf
  unfold passEmit
  rcases hE : walkStepE plan prog ks m r with err | ⟨y', e⟩
  · rw [hE] at hf; cases hf
  · rw [hE] at hf; cases hf; rfl

end Generic

end

end ProverAsm.Model.Execute
