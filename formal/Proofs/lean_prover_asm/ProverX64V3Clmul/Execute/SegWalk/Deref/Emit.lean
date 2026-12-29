module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.Mid
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Counts
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Bump.After
public import ProverAsm.Model.Execute.EmitM

/-!
# `walk::<Segment>`'s `Deref` handler: the cells its row names, and their counts

- `deref_emit`: the emit (`runOpE`) of a `DEREF` that steps names `a1`, `a2`, `a3`, `a2` the cell
  the step's `g_log_below`s found (`a2Res`);
- `deref_counts`: the counts of the read and the two bumps are `readCountsN`'s of the three cells
  from the counts before the step (the `g_log_below`s and the write raise none).

`runOpE` is split as `runOpS` is (`Deref/Model.lean`, `Deref/Mid.lean`): on any machine
(`derefE_apply`, `derefE_readK`), then on a segment's by the instance's field lemmas; no check
reduces `SegMem.gLogBelow` (`Assemble.lean`'s kernel trap).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref

open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (Machine MachineM runOpE emitBase cellAt maxCells Fault Run Plan asBase)
open ProverAsm.Model.Execute.Except (ok_bind' error_bind' bind_assoc')
open ProverAsm.Model.Segments (SegMem segCnt)
open ProverAsm.Model.Trace (Emit cntBump readCountsN)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegWalk.Loop (Grow grow_gLogBelow grow_gNote grow_gPow grow_put
  grow_derefCell)

@[expose] public section

variable {M : Type} [Machine M]

/-- **`DEREF`'s tail with its emit**: `tailM`, the cells `fp + o1`, `a2`, `fp + o3`. -/
def tailE (prog : LeanIsaProgram) (ks : Array KeccakState) (r : Run) (o1 o3 : Nat)
    (mode : DerefMode) (q : Nat × M) : Except Fault (((Run × Array KeccakState) × Emit) × M) :=
  (tailM ks r o3 mode q).bind fun x ↦
    .ok ((x.1, { emitBase prog r with cells := [r.fp + o1, q.1, r.fp + o3] }), x.2)

/-- `DEREF` with its emit after the read (`contM`). -/
def contE (prog : LeanIsaProgram) (ks : Array KeccakState) (r : Run) (o1 o2 o3 : Nat)
    (mode : DerefMode) : K × E × M → Except Fault (((Run × Array KeccakState) × Emit) × M)
  | (a, p, s') =>
    (a2Res (Machine.gLogBelow s' a maxCells) a o2 p).bind (tailE prog ks r o1 o3 mode)

end

public section

section Generic

variable {M : Type} [Machine M]

set_option hygiene false in
/-- `DEREF`'s tail with its emit on a machine (`Deref/Model.lean`'s `deref_tail`). -/
local macro "derefE_tail" : tactic => `(tactic| (
  rw [MachineM.bind_apply, lift_apply']
  unfold tailE tailM
  dsimp only
  rcases cellAt r.fp o3 with f | a3
  · rfl
  simp only [ok_bind']
  cases mode <;>
    simp only [writeM, MachineM.bind_apply, derefCellS_apply, gNotePowS_apply, putS_apply,
      ok_bind', bind_assoc', bumpS_apply, rowS_apply, MachineM.pure_apply, bumpsRowM]))

/-- **The model's `DEREF` with its emit, on any machine** (`deref_apply`). -/
theorem derefE_apply (plan : Plan) (prog : LeanIsaProgram) (ks : Array KeccakState) (r : Run)
    (o1 o2 o3 : Nat) (mode : DerefMode) (s : M) :
    runOpE plan prog ks r (.deref o1 o2 o3 mode) s =
      (cellAt r.fp o1).bind fun a1 ↦
        match asBase (Machine.read s a1).1 with
        | none => .error (.wildPointer (Machine.read s a1).1)
        | some pAddr =>
          (a2Res (Machine.gLogBelow (Machine.read s a1).2.2 pAddr maxCells) pAddr o2
            (Machine.read s a1).1).bind (tailE prog ks r o1 o3 mode) := by
  rw [runOpE]
  dsimp only
  rw [MachineM.bind_apply, lift_apply']
  rcases h1 : cellAt r.fp o1 with f | a1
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
      derefE_tail
  · dsimp only [a2Res]
    rw [MachineM.ite_apply]
    by_cases hb : b + o2 < maxCells
    · rw [ite_eq_left hb, ite_eq_left hb, MachineM.bind_apply, MachineM.pure_apply]
      simp only [ok_bind']
      derefE_tail
    · rw [ite_eq_right hb, ite_eq_right hb, MachineM.bind_apply, gLogOrS_apply]
      rcases gLogRes (Machine.gLogBelow s2 (pAddr * g ^ o2) maxCells)
        (Fault.wildPointer (Machine.read s a1).1) with f | ⟨a2, s3⟩
      · rfl
      · simp only [ok_bind']
        derefE_tail

/-- The model's `DEREF` with its emit: `readM`, then `contE` (`deref_readK`). -/
theorem derefE_readK (plan : Plan) (prog : LeanIsaProgram) (ks : Array KeccakState) (r : Run)
    (o1 o2 o3 : Nat) (mode : DerefMode) (s : M) :
    runOpE plan prog ks r (.deref o1 o2 o3 mode) s =
      (readM s r.fp o1).bind (contE prog ks r o1 o2 o3 mode) := by
  rw [derefE_apply, readM]
  rcases cellAt r.fp o1 with f | a1
  · rfl
  simp only [ok_bind']
  unfold baseRes
  rcases asBase (Machine.read s a1).1 with _ | pAddr
  · rfl
  · simp only [ok_bind', contE]

/-- A `DEREF`'s tail that steps names its three cells. -/
theorem tailE_cells {prog : LeanIsaProgram} {ks ks' : Array KeccakState} {r r' : Run} {o1 o3 : Nat}
    {mode : DerefMode} {q : Nat × M} {e : Emit} {s' : M}
    (h : tailE prog ks r o1 o3 mode q = .ok (((r', ks'), e), s')) :
    e.cells = [r.fp + o1, q.1, r.fp + o3] := by
  unfold tailE at h
  rcases hx : tailM ks r o3 mode q with f | x <;> rw [hx] at h
  · rw [error_bind'] at h; cases h
  · rw [ok_bind'] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1.2]

end Generic

/-- **The cells a `DEREF`'s emit names**: `fp + o1`, the cell `a2` the step found, `fp + o3`. -/
theorem deref_emit {plan : Plan} {prog : LeanIsaProgram} {ks ks' : Array KeccakState} {r r' : Run}
    {o1 o2 o3 a2 : Nat} {mode : DerefMode} {s s1 s2 s' : SegMem GPow} {pAddr : K} {p : E}
    {e : Emit} (hrd : readE s r.fp o1 = .ok (pAddr, p, s1))
    (ha2 : a2Res (s1.gLogBelow pAddr maxCells) pAddr o2 p = .ok (a2, s2))
    (h : runOpE (M := SegMem GPow) plan prog ks r (.deref o1 o2 o3 mode) s =
      .ok (((r', ks'), e), s')) : e.cells = [r.fp + o1, a2, r.fp + o3] := by
  rw [derefE_readK, readM_seg, hrd, ok_bind', contE, gLogBelow_seg, ha2, ok_bind'] at h
  exact tailE_cells h

/-- **`a2`'s `g_log_below`s keep the counts.** -/
theorem a2Res_segCnt {s s2 : SegMem GPow} {pAddr : K} {o2 a2 : Nat} {p : E}
    (h : a2Res (s.gLogBelow pAddr maxCells) pAddr o2 p = .ok (a2, s2)) : segCnt s2 = segCnt s := by
  have g1 := grow_gLogBelow s pAddr maxCells
  generalize s.gLogBelow pAddr maxCells = q at h g1
  obtain ⟨b, s'⟩ := q
  have key : gLogRes (Machine.gLogBelow s' (pAddr * g ^ o2) maxCells) (.wildPointer p) =
      .ok (a2, s2) → segCnt s2 = segCnt s := by
    intro h
    rw [gLogBelow_seg] at h
    have g2 := grow_gLogBelow s' (pAddr * g ^ o2) maxCells
    generalize s'.gLogBelow (pAddr * g ^ o2) maxCells = q2 at h g2
    obtain ⟨_ | b2, s''⟩ := q2
    · unfold gLogRes at h; cases h
    · unfold gLogRes at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.2]
      exact Arith.segCnt_of_grow (g1.trans g2)
  rcases b with _ | b
  · unfold a2Res at h
    exact key h
  · unfold a2Res at h
    dsimp only at h
    split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.2]
      exact Arith.segCnt_of_grow g1
    · exact key h

/-- **The mode's write keeps the counts.** -/
theorem writeOf_segCnt (mode : DerefMode) (pc fp : Nat) (s : SegMem GPow) (a2 a3 : Nat) :
    segCnt (writeOf mode pc fp s a2 a3) = segCnt s := by
  cases mode
  · exact Arith.segCnt_of_grow (grow_derefCell s a2 a3)
  · exact Arith.segCnt_of_grow (((grow_gNote s (pc + 2)).trans (grow_gPow _ (pc + 2))).trans (grow_put _ a2 _))
  · exact Arith.segCnt_of_grow (((grow_gNote s fp).trans (grow_gPow _ fp)).trans (grow_put _ a2 _))

/-- **A bump's counts**: its cell's one more, the others kept. -/
theorem segCnt_bump (s : SegMem GPow) (c : Nat) :
    segCnt (RowKit.Bump.sB s c) = cntBump (segCnt s) c := funext fun k ↦ by
  unfold segCnt cntBump RowKit.Bump.sB
  rw [RowKit.slot_count_bump]
  split
  · rename_i h; rw [h]
  · rfl

/-- **The counts of the read and the two bumps** are the reads' of `a1`, `a2`, `a3` from the counts
before the step. -/
theorem deref_counts {s s1 s2 : SegMem GPow} {pAddr : K} {p : E} {fp o1 a1 a2 o2 : Nat}
    (ha1 : a1 = fp + o1) (hrd : readE s fp o1 = .ok (pAddr, p, s1))
    (ha2 : a2Res (s1.gLogBelow pAddr maxCells) pAddr o2 p = .ok (a2, s2)) (mode : DerefMode)
    (pc fp' a3 : Nat) :
    [segCnt s a1, segCnt (writeOf mode pc fp' s2 a2 a3) a2,
      segCnt (RowKit.Bump.sB (writeOf mode pc fp' s2 a2 a3) a2) a3] =
      readCountsN [a1, a2, a3] (segCnt s) := by
  subst ha1
  have h1 : segCnt s1 = cntBump (segCnt s) (fp + o1) := by
    unfold readE cellAt ProverAsm.Model.Execute.runAt at hrd
    split at hrd
    · change baseRes (s.read (fp + o1)).1 (s.read (fp + o1)).2.2 = _ at hrd
      unfold baseRes at hrd
      split at hrd
      · cases hrd
      · simp only [Except.ok.injEq, Prod.mk.injEq] at hrd
        rw [← hrd.2.2, Arith.segCnt_read]
    · change Except.error Fault.outOfMemory = _ at hrd
      cases hrd
  rw [segCnt_bump, writeOf_segCnt, a2Res_segCnt ha2, h1]
  rfl

end

#guard_axioms deref_emit
#guard_axioms deref_counts

end ProverX64V3Clmul.Execute.SegWalk.Deref
