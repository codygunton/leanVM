module

public import ProverAsm.Model.Execute.Machine
public import ProverAsm.Model.Segments.GPowTable
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Model

/-!
# `walk::<Segment>`'s `Jump` handler: the model's step

`runOpS plan ks r (.jump oc od of)` on a segment's machine (`jump_step`), in the code's order:

1. the three cells `fp + oc`, `fp + od`, `fp + of`, each past `MAX_CELLS` an `OutOfMemory` fault;
2. the three reads, each `read` then `inK` (`readK`, `{closure#17}`);
3. `Machine::row(4)`;
4. `c ≠ 0`: `g_log_below(d, prog.len())`, then `g_log_below(f, MAX_CELLS)`, each `NotAGPower` where
   there is no logarithm (`takenE`); `c = 0`: the pc advanced (`branchE`).

`jumpRun` is the code of `runOpS` after the cells; `jumpRun_eq` is it on a machine, the reads, the
row and the branch one after the other.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Jump

open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (Machine MachineM runOpS cellAt maxCells Fault Run Plan inK)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegWalk.Arith (cellAt_ok cellAt_err)

@[expose] public section

/-- **The jump** on a segment's machine, its cells `ac`, `ad`, `af` in range (the code of
`runOpS` after `cell_at`): the reads, the row, the branch. -/
def jumpRun (plan : Plan) (ks : Array KeccakState) (r : Run) (ac ad af : Nat) :
    MachineM (SegMem GPow) (Run × Array KeccakState) := do
  let c ← inK (← Machine.readS ac)
  let d ← inK (← Machine.readS ad)
  let f ← inK (← Machine.readS af)
  Machine.rowS 4
  if c ≠ 0 then
    let pc ← Machine.gLogOrS d plan.prog.size (.notAGPower d)
    let fp ← Machine.gLogOrS f maxCells (.notAGPower f)
    pure ({ r with pc, fp }, ks)
  else pure ({ r with pc := r.pc + 1 }, ks)

/-- **The model's `JUMP`** on a segment's machine: the three cells, `OutOfMemory` past
`MAX_CELLS`, else `jumpRun`. -/
theorem jump_step (plan : Plan) (ks : Array KeccakState) (r : Run) (oc od of : Nat)
    (s : SegMem GPow) :
    runOpS (M := SegMem GPow) plan ks r (.jump oc od of) s =
      if r.fp + oc < maxCells ∧ r.fp + od < maxCells ∧ r.fp + of < maxCells then
        jumpRun plan ks r (r.fp + oc) (r.fp + od) (r.fp + of) s
      else .error .outOfMemory := by
  unfold runOpS
  by_cases ha : r.fp + oc < maxCells
  · by_cases hb : r.fp + od < maxCells
    · by_cases hc : r.fp + of < maxCells
      · simp only [cellAt_ok ha, cellAt_ok hb, cellAt_ok hc, ha, hb, hc, and_self, ↓reduceIte]
        rfl
      · simp only [cellAt_ok ha, cellAt_ok hb, cellAt_err hc, hc, and_false, ↓reduceIte]
        rfl
    · simp only [cellAt_ok ha, cellAt_err hb, hb, false_and, and_false, ↓reduceIte]
      rfl
  · simp only [cellAt_err ha, ha, false_and, ↓reduceIte]
    rfl

/-- `read` then `inK`: the word in `K` and the machine after, or `NotInK`. -/
def readK (s : SegMem GPow) (a : Nat) : Except Fault (K × SegMem GPow) :=
  (inK (s.read a).1).bind fun v ↦ .ok (v, (s.read a).2.2)

/-- A `g_log_below` result: the logarithm and the machine, or the fault. -/
def gLogRes {M : Type} (p : Option Nat × M) (f : Fault) : Except Fault (Nat × M) :=
  match p with
  | (some k, s') => .ok (k, s')
  | (none, _) => .error f

/-- `g_log_below`'s logarithm and machine, or the fault. -/
def gLogE (s : SegMem GPow) (x : K) (b : Nat) (f : Fault) : Except Fault (Nat × SegMem GPow) :=
  gLogRes (s.gLogBelow x b) f

/-- **The jump taken**: `d`'s logarithm below the program's length, then `f`'s below
`MAX_CELLS`, the new pc and `fp`. -/
def takenE (plan : Plan) (ks : Array KeccakState) (r : Run) (d f : K) (s : SegMem GPow) :
    Except Fault ((Run × Array KeccakState) × SegMem GPow) :=
  (gLogE s d plan.prog.size (.notAGPower d)).bind fun p ↦
    (gLogE p.2 f maxCells (.notAGPower f)).bind fun q ↦ .ok (({ r with pc := p.1, fp := q.1 }, ks), q.2)

/-- **The branch** after the row: taken for `c ≠ 0`, else the pc advanced. -/
def branchE (plan : Plan) (ks : Array KeccakState) (r : Run) (c d f : K) (s : SegMem GPow) :
    Except Fault ((Run × Array KeccakState) × SegMem GPow) :=
  if c ≠ 0 then takenE plan ks r d f s else .ok (({ r with pc := r.pc + 1 }, ks), s)

/-- **`gLogOrS` on any machine**: `gLogBelow`'s logarithm and machine, or the fault. -/
theorem gLogOrS_apply {M : Type} [Machine M] (x : K) (b : Nat) (f : Fault) (s : M) :
    Machine.gLogOrS x b f s = gLogRes (Machine.gLogBelow s x b) f := by
  unfold Machine.gLogOrS Machine.gLogBelowS gLogRes
  rcases h : Machine.gLogBelow s x b with ⟨_ | k, s'⟩ <;> simp [h]

/-- **`g_log_below` on a segment's machine** is `SegMem.gLogBelow`, through the instance's
equation: a bare `rfl` makes the kernel unfold `SegMem.gLogBelow` before the instance's
projection (deep recursion). -/
theorem gLogBelow_seg (s : SegMem GPow) (x : K) (b : Nat) :
    Machine.gLogBelow s x b = s.gLogBelow x b :=
  congrFun (congrFun (congrFun (congrArg (@Machine.gLogBelow (SegMem GPow))
    (ProverAsm.Model.Segments.instMachineSegMemOfGPowTableOfSharedGPowTable.eq_1 (T := GPow))) s)
    x) b

/-- **`gLogOrS` on a segment's machine** is `gLogE`. -/
theorem gLogOrS_seg (x : K) (b : Nat) (f : Fault) (s : SegMem GPow) :
    Machine.gLogOrS x b f s = gLogE s x b f := by
  rw [gLogOrS_apply, gLogBelow_seg]
  rfl

/-- **`jumpRun` on a machine**: the three reads, then the row and the branch. -/
theorem jumpRun_eq (plan : Plan) (ks : Array KeccakState) (r : Run) (ac ad af : Nat)
    (s : SegMem GPow) :
    jumpRun plan ks r ac ad af s =
      (readK s ac).bind fun p1 ↦ (readK p1.2 ad).bind fun p2 ↦ (readK p2.2 af).bind fun p3 ↦
        branchE plan ks r p1.1 p2.1 p3.1 (p3.2.row 4) := by
  have hread : ∀ (t : SegMem GPow) a, Machine.read t a = t.read a := fun _ _ ↦ rfl
  have hrow : ∀ (t : SegMem GPow) i, Machine.row t i = t.row i := fun _ _ ↦ rfl
  simp only [jumpRun, readK, branchE, takenE, Machine.readS, Machine.rowS, MachineM.bind_apply,
    MachineM.monadLift_apply, MachineM.ite_apply, MachineM.pure_apply, gLogOrS_seg, hread, hrow,
    ProverAsm.Model.Execute.Except.pure_eq', ProverAsm.Model.Execute.Except.bind_assoc',
    ProverAsm.Model.Execute.Except.ok_bind']

end

end ProverX64V3Clmul.Execute.SegWalk.Jump
