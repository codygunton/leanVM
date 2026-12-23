module

public import ProverX64V3Clmul.Execute.SegWalk.Held
public import ProverX64V3Clmul.Execute.SegWalk.GLog.Model

/-!
# `walk::<Segment>`'s `Deref` handler: the model's step, split at the machine's calls

`runOpS` of `Op.deref o1 o2 o3 mode` on a segment's machine (`deref_step`), as the code runs it
(`Deref/Contract.lean` places each part at its directives):

1. `a1 = fp + o1`, an `OutOfMemory` past `MAX_CELLS`; `read(a1)` (`SegMem.read`): the word `p`;
   `p` not in the base field a `WildPointer` (`asBase`);
2. `a2` (`a2Res`): `g_log_below(p, MAX_CELLS)` plus `o2` if below `MAX_CELLS`, else (or on a miss)
   `g_log_below(p · g^o2, MAX_CELLS)`, a miss a `WildPointer`;
3. `a3 = fp + o3`, an `OutOfMemory` past `MAX_CELLS`;
4. the mode's write (`writeOf`): `deref_cell(a2, a3)`, or `put(a2, g^(pc + 2))`,
   `put(a2, g^fp)` after `g_note` of the exponent;
5. `bump(a2)`, `bump(a3)`, `row(3)` (`bumpsRow`).

The step is proved over any `Machine M` (`deref_apply`), where the kernel cannot unfold
`gLogBelow`: on `SegMem`, a proof step that reduces a `match` on `g_log_below`'s result, or
rewrites under one, made the kernel evaluate `SegMem.gLogBelow` (out of memory at 9 GB).
`deref_step` instantiates it and rewrites only the instance's projections.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref

open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (Machine MachineM runOpS cellAt maxCells Fault Run Plan asBase)
open ProverAsm.Model.Execute.Except (ok_bind' bind_assoc')
open ProverAsm.Model.Segments (SegMem instMachineSegMemOfGPowTableOfSharedGPowTable)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-! ### The step on any machine -/

section Generic

variable {M : Type} [Machine M]

/-- **`DEREF`'s `a2` from the first `g_log_below`'s result `q`**: the base's exponent plus `o2`,
or the exponent of `p · g^o2`, a miss a `WildPointer`. -/
def a2Res (q : Option Nat × M) (pAddr : K) (o2 : Nat) (p : E) : Except Fault (Nat × M) :=
  match q with
  | (some b, s') =>
    if b + o2 < maxCells then .ok (b + o2, s')
    else gLogRes (Machine.gLogBelow s' (pAddr * g ^ o2) maxCells) (.wildPointer p)
  | (none, s') => gLogRes (Machine.gLogBelow s' (pAddr * g ^ o2) maxCells) (.wildPointer p)

/-- **`DEREF`'s write by its mode** on a machine: `deref_cell`, or `g^(pc + 2)`, `g^fp` into
`a2` after `g_note` of the exponent. -/
def writeM (mode : DerefMode) (pc fp : Nat) (t : M) (a2 a3 : Nat) : Except Fault M :=
  match mode with
  | .cell => Machine.derefCell t a2 a3
  | .pc => Machine.put (Machine.gPow (Machine.gNote t (pc + 2)) (pc + 2)).2 a2
      (ofK (Machine.gPow (Machine.gNote t (pc + 2)) (pc + 2)).1)
  | .fp => Machine.put (Machine.gPow (Machine.gNote t fp) fp).2 a2
      (ofK (Machine.gPow (Machine.gNote t fp) fp).1)

/-- **`DEREF`'s counts and row** on a machine. -/
def bumpsRowM (t : M) (a2 a3 : Nat) : M :=
  Machine.row (Machine.bump (Machine.bump t a2).2 a3).2 3

/-- **`DEREF` after `a2`**: `cell_at(fp, o3)`, the write, the counts and the row, the pc
advanced. -/
def tailM (ks : Array KeccakState) (r : Run) (o3 : Nat) (mode : DerefMode) (q : Nat × M) :
    Except Fault ((Run × Array KeccakState) × M) :=
  (cellAt r.fp o3).bind fun a3 ↦ (writeM mode r.pc r.fp q.2 q.1 a3).bind fun t ↦
    .ok (({ r with pc := r.pc + 1 }, ks), bumpsRowM t q.1 a3)

omit [Machine M] in
theorem lift_apply' {α : Type} (x : Except Fault α) (m : M) :
    (liftM x : MachineM M α) m = x.bind fun a ↦ .ok (a, m) := rfl

theorem readS_apply (c : Nat) (t : M) :
    Machine.readS c t = .ok ((Machine.read t c).1, (Machine.read t c).2.2) := rfl
theorem derefCellS_apply (a b : Nat) (t : M) :
    Machine.derefCellS a b t = (Machine.derefCell t a b).bind fun t' ↦ .ok ((), t') := by
  unfold Machine.derefCellS
  cases Machine.derefCell t a b <;> rfl
theorem putS_apply (c : Nat) (v : E) (t : M) :
    Machine.putS c v t = (Machine.put t c v).bind fun t' ↦ .ok ((), t') := by
  unfold Machine.putS
  cases Machine.put t c v <;> rfl
theorem bumpS_apply (c : Nat) (t : M) : Machine.bumpS c t = .ok ((), (Machine.bump t c).2) := rfl
theorem rowS_apply (k : Nat) (t : M) : Machine.rowS k t = .ok ((), Machine.row t k) := rfl
theorem gNotePowS_apply (k : Nat) (t : M) :
    Machine.gNotePowS k t = .ok (Machine.gPow (Machine.gNote t k) k) := rfl

set_option hygiene false in
/-- **`DEREF`'s tail on a machine**: from the `do` block after `a2`, `tailM` (on the step's
`r`, `o3`, `mode`). -/
local macro "deref_tail" : tactic => `(tactic| (
  rw [MachineM.bind_apply, lift_apply']
  unfold tailM
  rcases cellAt r.fp o3 with f | a3
  · rfl
  simp only [ok_bind']
  cases mode <;>
    simp only [writeM, MachineM.bind_apply, derefCellS_apply, gNotePowS_apply, putS_apply,
      ok_bind', bind_assoc', bumpS_apply, rowS_apply, MachineM.pure_apply, bumpsRowM]))

/-- **The model's `DEREF` on any machine**, in the code's order. -/
theorem deref_apply (plan : Plan) (ks : Array KeccakState) (r : Run) (o1 o2 o3 : Nat)
    (mode : DerefMode) (s : M) :
    runOpS plan ks r (.deref o1 o2 o3 mode) s =
      (cellAt r.fp o1).bind fun a1 ↦
        match asBase (Machine.read s a1).1 with
        | none => .error (.wildPointer (Machine.read s a1).1)
        | some pAddr =>
          (a2Res (Machine.gLogBelow (Machine.read s a1).2.2 pAddr maxCells) pAddr o2
            (Machine.read s a1).1).bind (tailM ks r o3 mode) := by
  rw [runOpS]
  dsimp only
  rw [MachineM.bind_apply, lift_apply']
  rcases cellAt r.fp o1 with f | a1
  · rfl
  simp only [ok_bind']
  rw [MachineM.bind_apply, readS_apply, ok_bind']
  dsimp only
  rcases asBase (Machine.read s a1).1 with _ | pAddr
  · exact MachineM.throw_apply _ _
  dsimp only
  rw [MachineM.bind_apply, gLogBelowS_apply, ok_bind']
  rcases Machine.gLogBelow (Machine.read s a1).2.2 pAddr maxCells with ⟨_ | b, s2⟩
  · dsimp only [a2Res]
    rw [MachineM.bind_apply, gLogOrS_apply]
    rcases gLogRes (Machine.gLogBelow s2 (pAddr * g ^ o2) maxCells)
      (Fault.wildPointer (Machine.read s a1).1) with f | ⟨a2, s3⟩
    · rfl
    · simp only [ok_bind']
      deref_tail
  · dsimp only [a2Res]
    rw [MachineM.ite_apply]
    by_cases hb : b + o2 < maxCells
    · rw [ite_eq_left hb, ite_eq_left hb, MachineM.bind_apply, MachineM.pure_apply]
      simp only [ok_bind']
      deref_tail
    · rw [ite_eq_right hb, ite_eq_right hb, MachineM.bind_apply, gLogOrS_apply]
      rcases gLogRes (Machine.gLogBelow s2 (pAddr * g ^ o2) maxCells)
        (Fault.wildPointer (Machine.read s a1).1) with f | ⟨a2, s3⟩
      · rfl
      · simp only [ok_bind']
        deref_tail

end Generic

/-! ### On a segment's machine -/

section Seg

variable (t : SegMem GPow)

/-- Each projection of the segment's machine through its instance's equation, so that no check
unfolds a `SegMem` operation. -/
theorem read_seg (c : Nat) : Machine.read t c = t.read c :=
  congrArg (fun i : Machine (SegMem GPow) ↦ @Machine.read _ i t c)
    (instMachineSegMemOfGPowTableOfSharedGPowTable.eq_1 (T := GPow))
theorem derefCell_seg (a b : Nat) : Machine.derefCell t a b = .ok (t.derefCell a b) :=
  congrArg (fun i : Machine (SegMem GPow) ↦ @Machine.derefCell _ i t a b)
    (instMachineSegMemOfGPowTableOfSharedGPowTable.eq_1 (T := GPow))
theorem put_seg (c : Nat) (v : E) : Machine.put t c v = .ok (t.put c v) :=
  congrArg (fun i : Machine (SegMem GPow) ↦ @Machine.put _ i t c v)
    (instMachineSegMemOfGPowTableOfSharedGPowTable.eq_1 (T := GPow))
theorem bump_seg (c : Nat) : Machine.bump t c = t.bump c :=
  congrArg (fun i : Machine (SegMem GPow) ↦ @Machine.bump _ i t c)
    (instMachineSegMemOfGPowTableOfSharedGPowTable.eq_1 (T := GPow))
theorem row_seg (k : Nat) : Machine.row t k = t.row k :=
  congrArg (fun i : Machine (SegMem GPow) ↦ @Machine.row _ i t k)
    (instMachineSegMemOfGPowTableOfSharedGPowTable.eq_1 (T := GPow))
theorem gNote_seg (k : Nat) : Machine.gNote t k = t.gNote k :=
  congrArg (fun i : Machine (SegMem GPow) ↦ @Machine.gNote _ i t k)
    (instMachineSegMemOfGPowTableOfSharedGPowTable.eq_1 (T := GPow))
theorem gPow_seg (k : Nat) : Machine.gPow t k = t.gPow k :=
  congrArg (fun i : Machine (SegMem GPow) ↦ @Machine.gPow _ i t k)
    (instMachineSegMemOfGPowTableOfSharedGPowTable.eq_1 (T := GPow))

/-- **`DEREF`'s write by its mode** on a segment's machine: `deref_cell`, or `g^(pc + 2)`,
`g^fp` into `a2`. -/
def writeOf (mode : DerefMode) (pc fp : Nat) (s : SegMem GPow) (a2 a3 : Nat) : SegMem GPow :=
  match mode with
  | .cell => s.derefCell a2 a3
  | .pc => ((s.gNote (pc + 2)).gPow (pc + 2)).2.put a2 (ofK ((s.gNote (pc + 2)).gPow (pc + 2)).1)
  | .fp => ((s.gNote fp).gPow fp).2.put a2 (ofK ((s.gNote fp).gPow fp).1)

/-- **`DEREF`'s counts and row**: `bump(a2)`, `bump(a3)`, the row of table `3`. -/
def bumpsRow (s : SegMem GPow) (a2 a3 : Nat) : SegMem GPow := (((s.bump a2).2.bump a3).2).row 3

theorem writeM_seg (mode : DerefMode) (pc fp a2 a3 : Nat) :
    writeM mode pc fp t a2 a3 = .ok (writeOf mode pc fp t a2 a3) := by
  cases mode <;> simp only [writeM, writeOf, derefCell_seg, put_seg, gNote_seg, gPow_seg]

theorem bumpsRowM_seg (a2 a3 : Nat) : bumpsRowM t a2 a3 = bumpsRow t a2 a3 := by
  simp only [bumpsRowM, bumpsRow, bump_seg, row_seg]

/-- **`DEREF`'s tail on a segment's machine.** -/
theorem tailM_seg (ks : Array KeccakState) (r : Run) (o3 : Nat) (mode : DerefMode) (a2 : Nat) :
    tailM ks r o3 mode (a2, t) = (cellAt r.fp o3).bind fun a3 ↦
      .ok (({ r with pc := r.pc + 1 }, ks), bumpsRow (writeOf mode r.pc r.fp t a2 a3) a2 a3) := by
  simp only [tailM, writeM_seg, ok_bind', bumpsRowM_seg]

end Seg

/-- **The model's `DEREF`** on a segment's machine, in the code's order: the read, `a2Res` of the
first `g_log_below`, then `tailM` (`tailM_seg`). -/
theorem deref_step (plan : Plan) (ks : Array KeccakState) (r : Run) (o1 o2 o3 : Nat)
    (mode : DerefMode) (s : SegMem GPow) :
    runOpS (M := SegMem GPow) plan ks r (.deref o1 o2 o3 mode) s =
      (cellAt r.fp o1).bind fun a1 ↦
        match asBase (s.read a1).1 with
        | none => .error (.wildPointer (s.read a1).1)
        | some pAddr =>
          (a2Res ((s.read a1).2.2.gLogBelow pAddr maxCells) pAddr o2 (s.read a1).1).bind
            (tailM ks r o3 mode) := by
  rw [deref_apply]
  simp only [read_seg, gLogBelow_seg]

end

end ProverX64V3Clmul.Execute.SegWalk.Deref
