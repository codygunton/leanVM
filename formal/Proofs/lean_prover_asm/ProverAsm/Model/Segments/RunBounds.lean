module

public import ProverAsm.Model.Segments.CountsHit
public import ProverAsm.Model.Segments.UsedBound
import ProverAsm.Heavy

/-!
# A serial run's counts and cells are small

The Rust keeps a cell's access count, the highest count and an instruction's execution count in `u32`s; the model keeps them in `Nat`. They agree because no count
wraps: at each state that `walk::<Mem>` reaches from the start, the run made at most `maxSteps = 2^27` steps, each step reads at most 30 cells, and a cell's count is the
number of the reads of it, so at most `30 * 2^27 = 4026531840 < 2^32`.

- **`reach_counts`**: the three counts, at each reached state;
- **`walk_end_bounds`**: the same at the end of the run, and the cells that it covers are at most `MAX_CELLS = 2^28`.

These are facts of the serial run alone: no execution of the statement's executor and no replay are premises.
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (Mem Plan Run WalkState GPowTable LawfulGPowTable walkEmits)
open ProverAsm.Model.Trace (esCnt esBc)

public section

variable {T : Type} [GPowTable T]

/-- **The start's memory** has no count, only written links and cells below `MAX_CELLS`. -/
theorem startMem_facts {plan : Plan} (hf : plan.mainFrame < Execute.maxCells) {v0 v1 : E} {m : Mem T} (h : startMem T plan (v0, v1) = .ok m) :
    m.SerialOk ∧ (m.cnt = fun _ ↦ 0) ∧ m.CountsHit ∧ m.Small := by
  have hh := startMem_countsHit h
  unfold startMem at h
  rcases h0 : (initMem T plan).put 0 v0 with e | m1
  · rw [h0] at h; cases h
  rw [h0] at h
  change Except.mapError _ (m1.put 1 v1) = _ at h
  have h1 : m1.put 1 v1 = .ok m := Execute.mapError_eq_ok h
  have h2 : 2 < Execute.maxCells := by decide
  have hi : (initMem T plan).Small := mem_ensure_small ⟨Nat.zero_le _, fun _ _ hp ↦ absurd hp List.not_mem_nil⟩ (by omega)
  refine ⟨((Mem.serialOk_new _).ensure _).put h0 |>.put h1, ?_, hh, mem_put_small (mem_put_small hi (by omega) h0) (by omega) h1⟩
  rw [Mem.cnt_put h1, Mem.cnt_put h0]
  unfold initMem
  rw [Mem.cnt_ensure]
  rfl

omit [GPowTable T] in
/-- The state at which a walk ends is reached. -/
theorem walk_reaches {S Er : Type} {I : Interp S Er} {stop : Stop} {s t : S} {b : Bool} (h : Walk I stop s (.ok (b, t))) : Reaches I s t := by
  generalize hr : (Except.ok (b, t) : Except Er (Bool × S)) = r at h
  induction h with
  | halt => cases hr; exact .refl _
  | fault => cases hr
  | stopped => cases hr; exact .refl _
  | fail => cases hr
  | next hh _ hs _ ih => exact .step hh hs (ih hr)

/-- The counts of a first part of the serial run's steps. -/
theorem prefix_small {plan : Plan} {prog : LeanIsaProgram} {m : Mem T} {rs rest : List Trace.Emit}
    (h : walkEmits plan prog .never #[] m (run0 plan) = rs ++ rest) : (∀ c, esCnt rs c ≤ 30 * 2 ^ 27) ∧ ∀ i, esBc rs i ≤ 2 ^ 27 := by
  obtain ⟨h1, h2⟩ := Execute.walkEmits_len plan prog .never #[] m (run0 plan) (Nat.zero_le _)
  rw [h] at h1 h2
  rw [List.length_append] at h1
  have h3 : Execute.maxSteps = 2 ^ 27 := by decide
  have h27 : rs.length ≤ 2 ^ 27 := by omega
  have hsum : (rs.map (·.cells.length)).sum ≤ 30 * rs.length := by
    have := List.sum_le_length_nsmul (rs.map (·.cells.length)) 30 fun n hn ↦ by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hn
      exact h2 e (List.mem_append_left _ he)
    simpa [Nat.mul_comm] using this
  exact ⟨fun c ↦ (Trace.esCnt_le rs c).trans (hsum.trans (Nat.mul_le_mul_left _ h27)), fun i ↦ List.countP_le_length.trans h27⟩

/-- **No count wraps**: at each state that the serial run reaches, each cell's count, the highest count and each instruction's count are at most
`30 * 2^27 = 4026531840 < 2^32`. -/
theorem reach_counts [LawfulGPowTable T] [SharedGPowTable T] {plan : Plan} (prog : LeanIsaProgram) (hsz : plan.prog.size ≤ 2 ^ 29)
    (hf : plan.mainFrame < Execute.maxCells) {v0 v1 : E} {m : Mem T} (hm : startMem T plan (v0, v1) = .ok m) {x : WalkState T}
    (h : Reaches (execInterp plan) (m, run0 plan, #[]) x) :
    (∀ c, (x.1.cells c).count ≤ 4026531840) ∧ x.1.counts ≤ 4026531840 ∧ ∀ i, x.2.1.bytecodeCount i ≤ 2 ^ 27 := by
  obtain ⟨hso, hc0, hh, -⟩ := startMem_facts hf hm
  obtain ⟨rs, hrs⟩ := h.rows (serialRow plan prog)
  obtain ⟨h1, -, h3, h4⟩ := reachRows_count hsz hrs hso.1
  obtain ⟨p1, p2⟩ := prefix_small (reachRows_walkEmits h1)
  have cell : ∀ c, (x.1.cells c).count ≤ 4026531840 := fun c ↦ by
    have e : (x.1.cells c).count = m.cnt c + esCnt (rs.map (·.emit)) c := congrFun h3 c
    rw [e, congrFun hc0 c, Nat.zero_add]
    exact p1 c
  have hit : x.1.CountsHit := by
    clear hrs h1 h3 h4 cell p1 p2
    generalize hs : (m, run0 plan, #[]) = s at h
    have hs1 : s.1.CountsHit := by subst hs; exact hh
    clear hs
    induction h with
    | refl => exact hs1
    | step _ hst _ ih => exact ih (Execute.walkStepM_pres mem_countsHit_preserves hs1 ((Execute.walkStep_eq_M _ _ _ _).trans hst))
  refine ⟨cell, hit.elim (fun h ↦ by omega) fun ⟨k, hk⟩ ↦ hk ▸ cell k, fun i ↦ ?_⟩
  have e : x.2.1.bytecodeCount i = 0 + esBc (rs.map (·.emit)) i := congrFun h4 i
  rw [e, Nat.zero_add]
  exact p2 i

/-- **The end of a serial run**: the counts, and at most `MAX_CELLS` cells. -/
theorem walk_end_bounds [LawfulGPowTable T] [SharedGPowTable T] [LogLt T] {plan : Plan} (prog : LeanIsaProgram) (hsz : plan.prog.size ≤ 2 ^ 29)
    (hf : plan.mainFrame < Execute.maxCells) {v0 v1 : E} {m : Mem T} (hm : startMem T plan (v0, v1) = .ok m) {y : WalkState T} {b : Bool}
    (h : Walk (execInterp plan) .never (m, run0 plan, #[]) (.ok (b, y))) :
    y.1.used ≤ 2 ^ 28 ∧ (∀ c, (y.1.cells c).count ≤ 4026531840) ∧ y.1.counts ≤ 4026531840 ∧ ∀ i, y.2.1.bytecodeCount i ≤ 2 ^ 27 :=
  ⟨(memWalk_small h (startMem_facts hf hm).2.2.2).1, reach_counts prog hsz hf hm (walk_reaches h)⟩

end

end ProverAsm.Model.Segments

#guard_axioms ProverAsm.Model.Segments.reach_counts
#guard_axioms ProverAsm.Model.Segments.walk_end_bounds
