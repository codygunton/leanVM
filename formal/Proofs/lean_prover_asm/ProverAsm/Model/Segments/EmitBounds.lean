module

public import ProverAsm.Model.Segments.SerialClean
public import ProverAsm.Model.Execute.EmitCount
public import ProverAsm.Model.Execute.EmitKeccak
public import ProverAsm.Model.Trace.Counts

/-!
# The serial run's steps fit the trace's counters

The bounds `executeOnceSeg_record` takes of the serial run's steps (`walkEmits`):

- `walkEmits_length`: a run from step `r.steps` hands the trace at most `maxSteps - r.steps` steps;
- `emitOf_cells_le`: a step names at most 30 cells (a `KECCAK`'s 17 reads and 13 written cells);
- `walkEmits_esCnt_lt`, `walkEmits_esBc_lt`: so no cell is read `2^32` times and no pc runs
  `2^32` times (`30 · 2^27 < 2^32`);
- `walkEmits_pc_lt`: each step's pc is below the program's size;
- `walkEmits_cells_lt`: each step's cells lie below the final memory's `used` (`walk_cnt`: each
  is counted, and a cell at or past `used` is unwritten, its count zero, `Mem.Clean`).
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Semantics
open ProverAsm.Model.Execute (Mem Plan Run Op GPowTable LawfulGPowTable Arms maxSteps walk
  walkHead walkStep walkStep_steps walkEmits walkEmits_eq_step stepEmit stepFrom emitOf hintStep
  hintsFold_frame walk_cnt written_le)

@[expose] public section

variable {T : Type} [GPowTable T]

/-- **A step names at most 30 cells.** -/
theorem emitOf_cells_le (prog : LeanIsaProgram) (m : Mem T) (r : Run) (op : Op) :
    (emitOf prog m r op).cells.length ≤ 30 := by
  cases op with
  | keccak mo tail b8 cap out x flags =>
    have := written_le flags
    simp only [emitOf, List.length_append, List.length_map, List.length_range]
    omega
  | _ => simp [emitOf]

/-- A step's pc is the run's, as a `u32`. -/
theorem emitOf_pc (prog : LeanIsaProgram) (m : Mem T) (r : Run) (op : Op) :
    (emitOf prog m r op).pc = UInt32.ofNat r.pc := by
  cases op <;> rfl

theorem stepEmit_cells_le (plan : Plan) (prog : LeanIsaProgram) (m : Mem T) (r : Run) :
    (stepEmit plan prog m r).cells.length ≤ 30 := by
  unfold stepEmit
  split
  · exact emitOf_cells_le _ _ _ _
  · simp

/-- **A pass's step's pc** is the run's, where the hints keep it (`Arms.hintFrame`). -/
theorem stepEmit_pc [LawfulGPowTable T] (A : Arms T) (plan : Plan) (prog : LeanIsaProgram)
    (m : Mem T) (r : Run) : (stepEmit plan prog m r).pc.toNat ≤ r.pc := by
  unfold stepEmit stepFrom
  split
  · rename_i m1 r1 h
    split at h
    · rename_i m2 r2 hf
      cases h
      rw [emitOf_pc]
      show (BitVec.ofNat 32 _).toNat ≤ r.pc
      rw [BitVec.toNat_ofNat, ← (hintsFold_frame A hf).1]
      exact Nat.mod_le _ _
    · cases h
  · exact Nat.zero_le _

/-- **The steps a pass of the run hands the trace**: each is `stepEmit` of a state whose head
test passes and whose pass runs. -/
theorem walkEmits_mem (plan : Plan) (prog : LeanIsaProgram) (stop : ProverAsm.Model.Execute.Stop) :
    ∀ (ks : Array KeccakState) (m : Mem T) (r : Run), ∀ e ∈ walkEmits plan prog stop ks m r,
      ∃ (m1 : Mem T) (r1 : Run), walkHead plan r1 = .ok false ∧ e = stepEmit plan prog m1 r1
  | ks, m, r, e, he => by
    rcases hh : walkHead plan r with x | hd
    · rw [walkEmits, hh] at he; cases he
    cases hd
    · cases hs : plan.reached stop r
      · rcases hw : walkStep plan ks m r with x | ⟨m1, r1, ks1⟩
        · rw [walkEmits] at he
          simp only [hh, hs, Bool.false_eq_true, ↓reduceIte] at he
          split at he
          · cases he
          · rename_i y hy; rw [hw] at hy; cases hy
        · have := walkStep_steps hw
          rw [walkEmits_eq_step hh hs hw] at he
          rcases List.mem_cons.mp he with rfl | he
          · exact ⟨m, r, hh, rfl⟩
          · exact walkEmits_mem plan prog stop ks1 m1 r1 e he
      · rw [walkEmits] at he
        simp only [hh, hs, ↓reduceIte] at he
        cases he
    · rw [walkEmits] at he
      simp only [hh] at he
      cases he
termination_by _ _ r => maxSteps - r.steps
decreasing_by omega

/-- **The run hands the trace at most `maxSteps - r.steps` steps.** -/
theorem walkEmits_length (plan : Plan) (prog : LeanIsaProgram) (stop : ProverAsm.Model.Execute.Stop) :
    ∀ (ks : Array KeccakState) (m : Mem T) (r : Run),
      (walkEmits plan prog stop ks m r).length ≤ maxSteps - r.steps
  | ks, m, r => by
    rcases hh : walkHead plan r with x | hd
    · rw [walkEmits, hh]; simp
    cases hd
    · cases hs : plan.reached stop r
      · rcases hw : walkStep plan ks m r with x | ⟨m1, r1, ks1⟩
        · rw [walkEmits]
          simp only [hh, hs, Bool.false_eq_true, ↓reduceIte]
          split
          · simp
          · rename_i y hy; rw [hw] at hy; cases hy
        · obtain ⟨h1, h2⟩ := walkStep_steps hw
          rw [walkEmits_eq_step hh hs hw, List.length_cons]
          have := walkEmits_length plan prog stop ks1 m1 r1
          omega
      · rw [walkEmits]; simp [hh, hs]
    · rw [walkEmits]; simp [hh]
termination_by _ _ r => maxSteps - r.steps
decreasing_by have := walkStep_steps hw; omega

/-- A cell is read at most 30 times a step. -/
theorem esCnt_le (es : List Trace.Emit) (h : ∀ e ∈ es, e.cells.length ≤ 30) (c : Nat) :
    Trace.esCnt es c ≤ 30 * es.length := by
  unfold Trace.esCnt
  refine (List.count_le_length ..).trans ?_
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := h e List.mem_cons_self
    have h2 := ih fun e he ↦ h e (List.mem_cons_of_mem _ he)
    omega

/-- **No cell is read `2^32` times** in a run from step `r.steps`. -/
theorem walkEmits_esCnt_lt (plan : Plan) (prog : LeanIsaProgram) (stop : ProverAsm.Model.Execute.Stop)
    (ks : Array KeccakState) (m : Mem T) (r : Run) (c : Nat) :
    Trace.esCnt (walkEmits plan prog stop ks m r) c < 2 ^ 32 := by
  have h1 := esCnt_le (walkEmits plan prog stop ks m r) (fun e he ↦ by
    obtain ⟨m1, r1, -, rfl⟩ := walkEmits_mem plan prog stop ks m r e he
    exact stepEmit_cells_le plan prog m1 r1) c
  have h2 := walkEmits_length plan prog stop ks m r
  have hm : maxSteps = 134217728 := by decide
  omega

/-- **No pc runs `2^32` times** in a run from step `r.steps`. -/
theorem walkEmits_esBc_lt (plan : Plan) (prog : LeanIsaProgram) (stop : ProverAsm.Model.Execute.Stop)
    (ks : Array KeccakState) (m : Mem T) (r : Run) (i : Nat) :
    Trace.esBc (walkEmits plan prog stop ks m r) i < 2 ^ 32 := by
  have h1 : Trace.esBc (walkEmits plan prog stop ks m r) i ≤ (walkEmits plan prog stop ks m r).length :=
    List.countP_le_length
  have h2 := walkEmits_length plan prog stop ks m r
  have hm : maxSteps = 134217728 := by decide
  omega

/-- **Each step's pc lies below the program's size.** -/
theorem walkEmits_pc_lt [LawfulGPowTable T] (A : Arms T) (plan : Plan) (prog : LeanIsaProgram)
    (stop : ProverAsm.Model.Execute.Stop) (hpos : 0 < plan.prog.size) (ks : Array KeccakState) (m : Mem T) (r : Run) :
    ∀ e ∈ walkEmits plan prog stop ks m r, e.pc.toNat < plan.prog.size := by
  intro e he
  obtain ⟨m1, r1, hh, rfl⟩ := walkEmits_mem plan prog stop ks m r e he
  have hpc := stepEmit_pc A plan prog m1 r1
  refine lt_of_le_of_lt hpc ?_
  by_contra hge
  have h1 : ¬ (r1.pc = plan.prog.size - 1 ∧ r1.fp = 0) := fun h ↦ by omega
  have h2 : plan.prog.size - 1 < r1.pc := by omega
  simp [walkHead, h1, h2, throw, throwThe, MonadExceptOf.throw] at hh

/-- `walk` keeps nothing past `used`. -/
theorem walk_clean' (plan : Plan) (stop : ProverAsm.Model.Execute.Stop) :
    ∀ (ks : Array KeccakState) (m : Mem T) (r : Run) {b : Bool} {m' : Mem T} {r' : Run}
      {ks' : Array KeccakState}, walk plan stop ks m r = .ok (b, m', r', ks') → m.Clean →
      m'.Clean
  | ks, m, r, b, m', r', ks', h, hc => by
    rcases hh : walkHead plan r with x | hd
    · rw [walk, hh] at h; cases h
    cases hd
    · cases hs : plan.reached stop r
      · rcases hw : walkStep plan ks m r with x | ⟨m1, r1, ks1⟩
        · rw [walk] at h
          simp only [hh, hs, Bool.false_eq_true, ↓reduceIte] at h
          split at h
          · cases h
          · rename_i y hy; rw [hw] at hy; cases hy
        · have := walkStep_steps hw
          rw [ProverAsm.Model.Execute.walk_eq_step hh hs, hw] at h
          exact walk_clean' plan stop ks1 m1 r1 (by simpa [Except.bind] using h)
            (walkStep_clean hc hw)
      · rw [walk] at h
        simp only [hh, hs, ↓reduceIte] at h
        cases h
        exact hc
    · rw [walk] at h
      simp only [hh] at h
      cases h
      exact hc
termination_by _ _ r => maxSteps - r.steps
decreasing_by omega

/-- **Each step's cells lie below the final memory's `used`**: `walk_cnt` counts each, and a cell
at or past `used` is unwritten (`Mem.Clean`), its count zero. -/
theorem walkEmits_cells_lt (plan : Plan) (prog : LeanIsaProgram) (stop : ProverAsm.Model.Execute.Stop)
    {ks : Array KeccakState} {m : Mem T} {r : Run} {b : Bool} {m' : Mem T} {r' : Run}
    {ks' : Array KeccakState} (hw : walk plan stop ks m r = .ok (b, m', r', ks')) (hc : m.Clean) :
    ∀ e ∈ walkEmits plan prog stop ks m r, ∀ c ∈ e.cells, c < m'.used := by
  intro e he c hce
  have hadd := walk_cnt plan prog stop ks m r hw c
  have hcl := walk_clean' plan stop ks m r hw hc
  have hpos : 0 < ((walkEmits plan prog stop ks m r).flatMap (·.cells)).count c :=
    List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨e, he, hce⟩)
  by_contra hlt
  have h0 : m'.cells c = .unwritten := hcl c (Nat.le_of_not_lt hlt)
  have : m'.cnt c = 0 := by unfold Mem.cnt; rw [h0]; rfl
  omega

end

end ProverAsm.Model.Segments
