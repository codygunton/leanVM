module

public import ProverX64V3Clmul.Execute.ExecOnce.RunEnd.Published
public import ProverX64V3Clmul.Execute.ExecOnce.MemFull
public import ProverAsm.Model.Segments.PassCounts
public import ProverAsm.Model.Segments.RowsPc
public import ProverAsm.Model.Segments.SerialClean
public import ProverAsm.Model.Execute.CountBound
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): the recorded execution of a serial run

- `memCounting`: the memory's operations count;
- `serial_rows`: a serial walk to its halt counts its rows' cells and pcs, a step a row;
- **`runExec_serial`**: for a serial walk from the start of a run to its halt, `runExec` is the recorded execution (`runExec_published`, its premises from the walk).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.Execute (WalkState Mem Plan ExecError maxSteps walkStep_eq_M walkStepM_counts walkStepM_bc walkStepM_passEmit_pc walkHead_pc_le walkStep_steps Counting walk_cnt_le)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Trace (Emit RowSet esCnt esBc)
open ProverAsm.Model.Segments (Walk WalkRows execInterp memEmit startMem run0 walk_clean)
open ProverX64V3Clmul.Execute.WalkMem (runExec)
open LeanVM.Semantics (LeanIsaProgram)
open LeanVM.Parameters (E)

public section

/-- **The memory's operations count.** -/
theorem memCounting {T : Type} [ProverAsm.Model.Execute.GPowTable T] : Counting (M := Mem T) Mem.cnt where
  ensure _ c := Mem.cnt_ensure c
  written _ _ := rfl
  get _ _ := rfl
  read _ c i := congrFun (Mem.cnt_read c) i
  put _ _ _ _ h := Mem.cnt_put h
  bump _ c i := congrFun (Mem.cnt_bump c) i
  derefCell _ _ _ _ h := Mem.cnt_derefCell h
  row _ _ := rfl
  gNote _ _ := rfl
  gGrow _ _ := rfl
  gPow _ _ := rfl
  gLogBelow _ _ _ := rfl

/-- **A serial walk to its halt**: one row a step, each row's pc in the program, the counts those of the rows, the steps in the limit. -/
theorem serial_rows {plan : Plan} {prog : LeanIsaProgram} {x : WalkState GPow} {r : Except ExecError (Bool × WalkState GPow)}
    (hw : Walk (execInterp plan) .never x r) : ∀ {y : WalkState GPow} {es : List Emit}, r = .ok (false, y) →
      WalkRows (execInterp plan) (memEmit plan prog) .never x es → x.2.1.steps ≤ maxSteps →
      x.2.1.steps + es.length = y.2.1.steps ∧ y.2.1.steps ≤ maxSteps ∧ (∀ e ∈ es, e.pc.toNat ≤ plan.prog.size - 1) ∧
        (∀ c, y.1.cnt c = x.1.cnt c + esCnt es c) := by
  induction hw with
  | @halt s hh =>
    intro y es he hr hs
    cases he
    cases hr with
    | done _ => exact ⟨rfl, hs, fun _ h ↦ (List.not_mem_nil h).elim, fun c ↦ by simp [esCnt]⟩
    | next h1 => rw [hh] at h1; cases h1
  | fault => intro y es he; cases he
  | stopped => intro y es he; cases he
  | fail => intro y es he; cases he
  | @next s t r hh hrc hst _ ih =>
    intro y es he hr hs
    cases hr with
    | done h =>
      rcases h with h | h | ⟨e, h⟩
      · exact absurd hh h
      · rw [hrc] at h; cases h
      · rw [hst] at h; cases h
    | @next _ t' rs _ _ hst' hr' =>
      obtain rfl : t = t' := Except.ok.inj (hst.symm.trans hst')
      have hw : ProverAsm.Model.Execute.walkStep plan s.2.2 s.1 s.2.1 = .ok t := hst
      have hM : ProverAsm.Model.Execute.walkStepM plan s.2.2 s.1 s.2.1 = .ok t := (walkStep_eq_M plan s.2.2 s.1 s.2.1).trans hw
      obtain ⟨s1, s2⟩ := walkStep_steps (m' := t.1) (r' := t.2.1) (ks' := t.2.2) hw
      obtain ⟨q1, q2, q3, q4⟩ := ih he hr' (by omega)
      have hhd : ProverAsm.Model.Execute.walkHead plan s.2.1 = .ok false := hh
      refine ⟨by rw [List.length_cons]; omega, q2, fun e he' ↦ ?_, fun c ↦ ?_⟩
      · rcases List.mem_cons.mp he' with rfl | he'
        · show (ProverAsm.Model.Execute.passEmit plan prog s.2.2 s.1 s.2.1).pc.toNat ≤ _
          rw [walkStepM_passEmit_pc prog hM, UInt32.toNat_ofNat']
          exact (Nat.mod_le _ _).trans (walkHead_pc_le hhd)
        · exact q3 e he'
      · have h1 := walkStepM_counts memCounting prog hM c
        have h2 : esCnt (memEmit plan prog s :: rs) c = (memEmit plan prog s).cells.count c + esCnt rs c := by
          simp [esCnt, List.flatMap_cons, List.count_append]
        rw [q4 c, h2, h1, Nat.add_assoc]
        rfl

/-- The start of a run counts nothing and has nothing past `used`. -/
theorem start_zero {plan : Plan} {v0 v1 : E} {m : Mem GPow} (h : startMem GPow plan (v0, v1) = .ok m) : (∀ c, m.cnt c = 0) ∧ m.Clean := by
  rw [startMem_eq] at h
  cases h
  refine ⟨fun c ↦ ?_, fun c hc ↦ ?_⟩
  · show (pubCells v0 v1 c).count = 0
    unfold pubCells putC
    split
    · rfl
    · split <;> rfl
  · have hc' : max plan.mainFrame 2 ≤ c := hc
    show pubCells v0 v1 c = _
    unfold pubCells putC
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- **A cell's count is at most `cellBumps` a row.** -/
theorem esCnt_bound {plan : Plan} {prog : LeanIsaProgram} {x : WalkState GPow} {es : List Emit}
    (h : WalkRows (execInterp plan) (memEmit plan prog) .never x es) (c : Nat) : esCnt es c ≤ ProverAsm.Model.Execute.cellBumps * es.length := by
  induction h with
  | done _ => simp [esCnt]
  | @next s t rs hh _ hst _ ih =>
    have hw : ProverAsm.Model.Execute.walkStep plan s.2.2 s.1 s.2.1 = .ok t := hst
    have h1 := ProverAsm.Model.Execute.walkStep_cnt_le (m' := t.1) (r' := t.2.1) (ks' := t.2.2) hw c
    have h3 := walkStepM_counts memCounting prog ((walkStep_eq_M plan s.2.2 s.1 s.2.1).trans hw) c
    have h2 : esCnt (memEmit plan prog s :: rs) c = (ProverAsm.Model.Execute.passEmit plan prog s.2.2 s.1 s.2.1).cells.count c + esCnt rs c := by
      simp [esCnt, List.flatMap_cons, List.count_append, memEmit]
    rw [h2, List.length_cons, Nat.mul_succ]
    omega

/-- **The run of a serial walk is the recorded execution.** `hw`, `hr`: the walk from the start of a run to its halt, with its rows. -/
theorem runExec_serial {Block : Type} {plan : Plan} {prog : LeanIsaProgram} {v0 v1 : E} {m : Mem GPow} {y : WalkState GPow} {es : List Emit}
    (h0 : 0 < plan.prog.size) (hm : startMem GPow plan (v0, v1) = .ok m)
    (hw : Walk (execInterp plan) .never (m, run0 plan, #[]) (.ok (false, y))) (hr : WalkRows (execInterp plan) (memEmit plan prog) .never (m, run0 plan, #[]) es) :
    runExec (Block := Block) y.1 y.2.1.steps plan.prog.size y.2.1.bytecodeCount (cntMax y.1 y.2.1 plan.prog.size) es =
      (let e := ProverAsm.Model.Segments.toExecution y
       let bcs := Array.ofFn (n := plan.prog.size) fun i ↦ y.2.1.bytecodeCount i.val
       ⟨e.mem, e.cycles, e.memUsed, e.unconstrainedReads.toList,
        ⟨(ProverAsm.Model.Trace.record es ⟨RowSet.new, Array.replicate plan.prog.size 0, Array.replicate e.mem.len 0⟩).rows.toTables, bcs,
          1 + max (bcs.foldl max 0) y.1.counts⟩⟩) := by
  obtain ⟨z1, z2⟩ := start_zero hm
  obtain ⟨q1, q2, q3, q4⟩ := serial_rows hw rfl hr (Nat.zero_le _)
  have hcl : y.1.Clean := walk_clean hw z2
  have hlen : es.length ≤ maxSteps := by
    have : (run0 plan).steps = 0 := rfl
    have q1 : (run0 plan).steps + es.length = y.2.1.steps := q1
    omega
  have hms : maxSteps = 134217728 := by decide
  refine runExec_published (fun e he ↦ ⟨by have := q3 e he; omega, fun c hc ↦ ?_⟩) (fun c ↦ ?_) (by omega)
  · have hpos : 0 < esCnt es c := List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨e, he, hc⟩)
    refine Nat.lt_of_lt_of_le (Nat.lt_of_not_le fun hle ↦ ?_) (Nat.le_nextPowerOfTwo y.1.used)
    have h1 := q4 c
    have h2 : y.1.cnt c = 0 := by
      show (y.1.cells c).count = 0
      rw [hcl c hle]
      rfl
    omega
  · have := esCnt_bound hr c
    have hb := ProverAsm.Model.Execute.cellBumps_room
    have := Nat.mul_le_mul_left ProverAsm.Model.Execute.cellBumps hlen
    omega

#guard_axioms runExec_serial

end

end ProverX64V3Clmul.Execute.ExecOnce
