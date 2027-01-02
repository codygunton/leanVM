import ProverX64V3Clmul.Runtime.Witness.Joint.Launch.Emits
import ProverX64V3Clmul.Execute.SegRun.Worker.OutRows
import ProverAsm.Heavy

/-!
# The rows of a segment's walk

- `seg_emit`: what an iteration of a segment hands the trace, for each program with the plan's kinds;
- **`seg_rows`**: the rows of the segment from the iteration `a`: eight jumps, with the fields `rowF a`.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint.Launch

open LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments hiding Stop
open ProverAsm.Model.Trace (Emit insAt)
open ProverX64V3Clmul.Execute.WalkMem (InsMatch tableOf rowFields)
open ProverX64V3Clmul.Execute.SegRun (passRows)

/-- **The step of the iteration `k`**, for the program `prog`. -/
def emP (prog : LeanIsaProgram) (k : Nat) : Emit := ⟨0, UInt32.ofNat (F k), insAt prog 0, [F k, F k, F k + 1], 0, Vector.replicate 4 0⟩

theorem seg_emit {a j : Nat} (hj : j < 8) (ha : a + 8 < 23) (prog : LeanIsaProgram) : passEmit (M := SegMem GPow) thePlan prog #[] (toSegMem (SegSt a j)) (runK (a + j) j j) = emP prog (a + j) := by
  obtain ⟨r0, c0, c1, h1, h0, hm⟩ := frame_ok (k := a + j) (by omega)
  obtain ⟨hint, rd0, rd1, rd2⟩ := seg_parts hj ha
  let r1 : Run := ⟨0, F (a + j), N0, j, #[⟨some ents, a + j + 1⟩], fun i ↦ if i = 0 then j + 1 else 0⟩
  have hbc : (fun i ↦ if i = 0 then (runK (a + j) j j).bytecodeCount i + 1 else (runK (a + j) j j).bytecodeCount i) = r1.bytecodeCount := by
    funext i
    by_cases hi : i = 0 <;> simp [runK, r1, hi]
  have jump : runOpE (M := SegMem GPow) thePlan prog #[] r1 (.jump 0 0 1) (SM (cellsP (a + j)) a (F (a + (j + 1))) (cntK j) 0 j) =
      .ok ((({ r1 with fp := F (a + j + 1) }, #[]), emP prog (a + j)), SM (cellsK (a + j + 1)) a (F (a + (j + 1))) 2 0 (j + 1)) := by
    unfold runOpE
    refine (sbind (lift_ok c0)).trans ((sbind (lift_ok c0)).trans ((sbind (lift_ok c1)).trans ((sbind (reads_ok rd0)).trans ((sbind (lift_ok inK_one)).trans ((sbind (reads_ok rd1)).trans
      ((sbind (lift_ok inK_one)).trans ((sbind (reads_ok rd2)).trans ((sbind (lift_ok (inK_ofK _))).trans ((sbind (a := ()) (s' := SM (cellsK (a + j + 1)) a (F (a + (j + 1))) 2 0 (j + 1)) ?_).trans ?_)))))))))
    · show Except.ok ((), (SM (cellsK (a + j + 1)) a (F (a + (j + 1))) 2 3 j).row 4) = _
      rw [SM_row]
    · rw [ite_eq_left (by decide)]
      exact (sbind (SM_log T0_lookup0 (by decide))).trans ((sbind (SM_log (T0_lookup (by omega)) hm)).trans rfl)
  have hst : stepAtE (M := SegMem GPow) thePlan prog #[] (runK (a + j) j j) (SM (cellsK (a + j)) a (if j = 0 then 0 else F (a + j)) (cntK j) 0 j) =
      .ok ((({ r1 with fp := F (a + j + 1) }, #[]), emP prog (a + j)), SM (cellsK (a + j + 1)) a (F (a + (j + 1))) 2 0 (j + 1)) := by
    unfold stepAtE
    refine (sbind (a := { runK (a + j) j j with streams := #[⟨some ents, a + j + 1⟩] }) (s' := SM (cellsP (a + j)) a (F (a + (j + 1))) (cntK j) 0 j) ?_).trans
      ((sbind (a := ()) (s' := SM (cellsP (a + j)) a (F (a + (j + 1))) (cntK j) 0 j) ?_).trans ?_)
    · show (runHintS (M := SegMem GPow) (runK (a + j) j j) theHint 0 (SM (cellsK (a + j)) a (if j = 0 then 0 else F (a + j)) (cntK j) 0 j) >>= pure) = _
      rw [hint]
      rfl
    · show Except.ok ((), (SM (cellsP (a + j)) a (F (a + (j + 1))) (cntK j) 0 j).gGrow (max 2 (F (a + j)))) = _
      rw [SM_grow (by unfold N0 at h0 ⊢; omega)]
    · show runOpE (M := SegMem GPow) thePlan prog #[] ⟨0, F (a + j), N0, j, #[⟨some ents, a + j + 1⟩], fun i ↦ if i = 0 then (runK (a + j) j j).bytecodeCount i + 1 else (runK (a + j) j j).bytecodeCount i⟩ (.jump 0 0 1) _ = _
      rw [hbc]
      exact jump
  show passEmit (M := SegMem GPow) thePlan prog #[] (SM (cellsK (a + j)) a (if j = 0 then 0 else F (a + j)) (cntK j) 0 j) (runK (a + j) j j) = _
  unfold passEmit walkStepE
  rw [ite_eq_right (by
    rintro (h | h)
    · have h : maxSteps ≤ j := h
      have : 1000 ≤ maxSteps := by decide
      omega
    · exact absurd h (by show ¬ (false = true); decide)), hst]
  rfl

/-- The row that the iteration `j` of the segment pushes. -/
theorem seg_rows_from {a : Nat} (ha : a + 8 < 23) (prog : LeanIsaProgram) : ∀ n j, j + n = 8 →
    SegRows thePlan prog (.at 0 0 (a + 8)) (SegSt a j) ((List.range' j n).map fun i ↦ ⟨emP prog (a + i), segCnt (toSegMem (SegSt a i)), (runK (a + i) i i).bytecodeCount⟩)
  | 0, j, h => by
    obtain rfl : j = 8 := by omega
    exact .done (.inr (.inl (seg_reached.trans (by simp))))
  | n + 1, j, h => by
    have hr := WalkRows.next (row := segPassRow thePlan prog) (stop := .at 0 0 (a + 8)) (seg_head (a := a) (j := j)) (seg_reached.trans (by simp; omega)) (seg_step (by omega) ha) (seg_rows_from ha prog n (j + 1) (by omega))
    have e : segPassRow thePlan prog (SegSt a j) = ⟨emP prog (a + j), segCnt (toSegMem (SegSt a j)), (runK (a + j) j j).bytecodeCount⟩ := by
      unfold segPassRow
      exact congrArg (fun x ↦ PassRow.mk x _ _) (seg_emit (by omega) ha prog)
    rw [e] at hr
    exact hr

/-- The count of a cell that the iteration takes is zero. -/
theorem seg_cnt {a j c : Nat} (hj : j < 8) (h1 : F (a + j) ≤ c) (h2 : c < F (a + 8)) : segCnt (toSegMem (SegSt a j)) c = 0 := by
  have ho : (SM (cellsK (a + j)) a (if j = 0 then 0 else F (a + j)) (cntK j) 0 j).own c = true := SM_own (by unfold F at *; omega) h2
  rw [SegSt_eq]
  unfold segCnt SegMem.slot
  rw [ho]
  show (cellsK (a + j) c).count = 0
  rw [cellsK_at h1]
  rfl

theorem jump_ins {prog : LeanIsaProgram} (h : InsMatch thePlan prog) : ∃ x y z, insAt prog 0 = .jump x y z := by
  have h0 : ProverX64V3Clmul.Execute.WalkMem.OpIns (.jump 0 0 1) (insAt prog 0) := h 0 Nat.one_pos
  generalize insAt prog 0 = i at h0
  cases i with
  | jump x y z => exact ⟨x, y, z, rfl⟩
  | _ => exact h0.elim

/-- **The rows of the segment** from the iteration `a`. -/
theorem seg_rows {a : Nat} (ha : a + 8 < 23) {prog : LeanIsaProgram} (h : InsMatch thePlan prog) : ∃ rs, SegRows thePlan prog (.at 0 0 (a + 8)) (SegSt a 0) rs ∧
    passRows 4 rs = (List.range 8).map (rowF a) ∧ ∀ j, j ≠ 4 → passRows j rs = [] := by
  obtain ⟨x, y, z, hi⟩ := jump_ins h
  refine ⟨_, seg_rows_from ha prog 8 0 rfl, ?_, fun j hj ↦ ?_⟩
  · unfold passRows
    rw [List.filter_eq_self.2 fun r hr ↦ by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
      show decide (tableOf (insAt prog 0) = 4) = true
      rw [hi]
      rfl, List.map_map, ← List.range_eq_range']
    refine List.map_congr_left fun i hr ↦ ?_
    have hlt := List.mem_range.1 hr
    have c0 := seg_cnt (a := a) (c := F (a + i)) hlt (Nat.le_refl _) (by unfold F; omega)
    have c1 := seg_cnt (a := a) (c := F (a + i) + 1) hlt (Nat.le_succ _) (by unfold F; omega)
    have e : ProverAsm.Model.Trace.readCountsN [F (a + i), F (a + i), F (a + i) + 1] (segCnt (toSegMem (SegSt a i))) = [0, 1, 0] := by
      simp only [ProverAsm.Model.Trace.readCountsN, ProverAsm.Model.Trace.cntBump, c0, c1, ↓reduceIte, Nat.succ_ne_self]
    have hc : ProverAsm.Model.Trace.rowCounts (emP prog (a + i)) (segCnt (toSegMem (SegSt a i))) = [0, 1, 0] := by
      unfold ProverAsm.Model.Trace.rowCounts emP
      dsimp only
      rw [hi, e]
      rfl
    have hf : (UInt32.ofNat (F (a + i))).toNat = F (a + i) := by
      rw [UInt32.toNat_ofNat']
      unfold F
      omega
    show rowFields (emP prog (a + i)) (ProverAsm.Model.Trace.rowCounts (emP prog (a + i)) (segCnt (toSegMem (SegSt a i)))) i = _
    rw [hc]
    unfold rowFields emP
    dsimp only
    rw [hi]
    show [(0, 4, 0), (4, 4, (UInt32.ofNat (F (a + i))).toNat), (8, 4, 0), (12, 4, 1), (16, 4, 0), (20, 4, i)] = _
    rw [hf]
    rfl
  · unfold passRows
    rw [List.filter_eq_nil_iff.2 fun r hr ↦ by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
      show ¬ decide (tableOf (insAt prog 0) = j) = true
      rw [hi]
      exact fun h ↦ hj (of_decide_eq_true h).symm]
    rfl

#guard_axioms seg_rows

end ProverX64V3Clmul.Runtime.Witness.Joint.Launch
