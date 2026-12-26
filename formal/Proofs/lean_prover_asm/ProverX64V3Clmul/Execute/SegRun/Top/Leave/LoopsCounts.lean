module

public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.RowCounts
public import ProverAsm.Model.Segments.LoopsCounts
public import ProverAsm.Model.Segments.SerialInv
public import ProverAsm.Model.Execute.CountBound
import ProverAsm.Heavy

/-!
# A run with segments keeps the counts in range (the model)

`loops_countsOk`: from a state whose counts are in range (`WalkMem.CountsOk`: no cell's access count above
`counts`, `counts` at most `30` a step, no pc's count above the steps, nothing past `used`), a run of
`segments::run` (`LoopsRows`) ends in one. So `SegRunPost`'s returned state has `CountsLe`, from the entry's
(`SegRunPre.counts`). No serial run is assumed to succeed: it holds after an unwritten read too.

- a serial pass: `CountsOk.step`. The highest count rises only to a count of the pass (`HiCnt.preserves`), and a
  pass raises a cell's by at most `cellBumps`;
- a dispatch: `dispatch_countsOk`, from the merges' counts (`CntInv.merged`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Leave

open ProverAsm.Model.Execute (WalkState Plan Run Mem walkStep walkStep_eq_M walkStepM_pres walkStep_cnt_le
  walkStep_steps walkStep_bc cellBumps cellBumps_eq Preserves GPowTable)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments
open ProverAsm.Model.Trace (Emit CountRow esCnt esBc)
open ProverX64V3Clmul.Execute.WalkMem (CountsOk)

/-! ## A serial pass -/

variable {T : Type}

/-- The highest count is at most every bound of the cells' counts that is at least `C`. -/
def HiCnt (C : Nat) (m : Mem T) : Prop := ∀ B, C ≤ B → (∀ k, (m.cells k).count ≤ B) → m.counts ≤ B

theorem HiCnt.same {C : Nat} {m m' : Mem T} (h : HiCnt C m) (hs : Mem.SameCounts m m') : HiCnt C m' :=
  fun B hC hB ↦ by
    rw [hs.2]
    exact h B hC fun k ↦ by rw [← hs.1 k]; exact hB k

/-- For any table of `g`'s powers: its steps are opaque here, so that the kernel does not run them. -/
theorem HiCnt.preserves [GPowTable T] (C : Nat) : Preserves (M := Mem T) (HiCnt C) where
  ensure m c h := h.same (Mem.sameCounts_ensure m c)
  written _ _ h := h
  get _ _ h := h
  read m c h := fun B hC hB ↦ by
    change (m.read c).2.2.counts ≤ B
    change ∀ k, ((m.read c).2.2.cells k).count ≤ B at hB
    rw [Mem.read_counts]
    simp only [ProverAsm.Model.Execute.read_cells] at hB
    refine max_le (h B hC fun k ↦ ?_) ?_
    · have := hB k
      split at this
      · subst_vars
        dsimp only at this
        omega
      · exact this
    · simpa using hB c
  put m c v m' h hs := h.same (Mem.sameCounts_put hs)
  bump m c h := fun B hC hB ↦ by
    change (m.bump c).2.counts ≤ B
    change ∀ k, ((m.bump c).2.cells k).count ≤ B at hB
    rw [Mem.bump_counts]
    simp only [ProverAsm.Model.Execute.bump_cells] at hB
    refine max_le (h B hC fun k ↦ ?_) ?_
    · have := hB k
      split at this
      · subst_vars
        dsimp only at this
        omega
      · exact this
    · simpa using hB c
  derefCell m a b m' h hs := by
    change m.derefCell a b = .ok m' at hs
    unfold Mem.derefCell at hs
    split at hs
    · exact h.same (Mem.sameCounts_put hs)
    · split at hs
      · exact h.same (Mem.sameCounts_put hs)
      · cases hs
        exact h.same ((Mem.sameCounts_linkTo m a b).trans (Mem.sameCounts_linkTo _ b a))
  row _ _ h := h
  gNote _ _ h := h
  gGrow _ _ h := h
  gPow _ _ h := h
  gLogBelow _ _ _ h := h

/-- A pass's primitives keep every count at most the highest. -/
theorem countsLe_preserves [GPowTable T] : Preserves (M := Mem T) Mem.CountsLe where
  ensure m c h := (Mem.sameCounts_ensure m c).countsLe h
  written _ _ h := h
  get _ _ h := h
  read _ c h := h.read c
  put _ _ _ _ h hs := h.put hs
  bump _ c h := h.bump c
  derefCell _ _ _ _ h hs := h.derefCell hs
  row _ _ h := h
  gNote _ _ h := h
  gGrow _ _ h := h
  gPow _ _ h := h
  gLogBelow _ _ _ h := h

public section

variable {plan : Plan} {prog : LeanVM.Semantics.LeanIsaProgram} {threads : Nat} {s v w x y : WalkState GPow}
  {p : Prediction Arg} {n : Nat}

/-- **A serial pass keeps the counts in range.** -/
theorem countsOk_step (h : CountsOk x.1 x.2.1) (hs : walkStep plan x.2.2 x.1 x.2.1 = .ok (y.1, y.2.1, y.2.2)) :
    CountsOk y.1 y.2.1 := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
  have hT : HiCnt x.1.counts y.1 := walkStepM_pres (HiCnt.preserves x.1.counts) (m := x.1) (fun B hC _ ↦ hC)
    ((walkStep_eq_M plan x.2.2 x.1 x.2.1).trans hs)
  have hC : y.1.CountsLe := walkStepM_pres countsLe_preserves h1
    ((walkStep_eq_M plan x.2.2 x.1 x.2.1).trans hs)
  have hst := walkStep_steps hs
  have hst : y.2.1.steps = x.2.1.steps + 1 := hst.1
  refine ⟨⟨hC, ?_, fun i ↦ ?_⟩, walkStep_clean h4 hs⟩
  · refine (hT (x.1.counts + 10) (Nat.le_add_right _ _) fun k ↦ ?_).trans (by omega)
    have hk : (y.1.cells k).count ≤ (x.1.cells k).count + cellBumps := walkStep_cnt_le hs k
    rw [cellBumps_eq] at hk
    exact hk.trans (Nat.add_le_add_right (h1 k) 10)
  · rw [walkStep_bc hs, hst]
    have := h3 i
    dsimp only
    split <;> omega

/-- The serial run keeps the counts in range. -/
theorem countsOk_reaches (h : Reaches (execInterp plan) x y) (hx : CountsOk x.1 x.2.1) : CountsOk y.1 y.2.1 := by
  induction h with
  | refl => exact hx
  | step _ hst _ ih => exact ih (countsOk_step hx hst)

/-- A serial walk keeps the counts in range, halted or stopped. -/
theorem countsOk_walk {stop : Stop} {b : Bool} (h : Walk (execInterp plan) stop x (.ok (b, y)))
    (hx : CountsOk x.1 x.2.1) : CountsOk y.1 y.2.1 := by
  generalize hr : (Except.ok (b, y) : Except ProverAsm.Model.Execute.ExecError (Bool × WalkState GPow)) = r at h
  induction h with
  | halt => cases hr; exact hx
  | fault => cases hr
  | stopped => cases hr; exact hx
  | fail => cases hr
  | next _ _ hst _ ih => exact ih (countsOk_step hx hst) hr

/-! ## A dispatch -/

/-- **A merged dispatch keeps the counts in range.** -/
theorem dispatch_countsOk (hsz : plan.prog.size ≤ 2 ^ 32)
    (hq : prep (execDriver plan) threads s (.ready p n v)) (hv : CountsOk v.1 v.2.1)
    {s' : WalkState GPow} {gs : List SegOut} {rows : List CountRow}
    (hr : RunSegs (segMachine plan) p (bounds n (segmentCount n threads)) 0
      (dispatchStart plan v p n) (some (s', gs)))
    (hd : Dispatch (segMachine plan) p (bounds n (segmentCount n threads)) (dispatchStart plan v p n) (some w))
    (hrows : SegsCountRows plan prog p (bounds n (segmentCount n threads)) (segmentCount n threads) 0
      (dispatchStart plan v p n) s' (fun _ ↦ 0) rows) : CountsOk w.1 w.2.1 := by
  obtain ⟨⟨hvl, hc30, hbc⟩, hvc⟩ := hv
  generalize hx : (some w : Option (WalkState GPow)) = r at hd
  cases hd with
  | failed => cases hx
  | @ran s2 gs2 hr2 =>
    have he := RunSegs.det hr hr2
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨mf, hmf, rfl⟩ := Option.map_eq_some_iff.mp hx.symm
    rw [show (bounds n (segmentCount n threads)).length - 1 = segmentCount n threads by
      rw [bounds_length]; omega] at hmf
    obtain ⟨J, j1, j2⟩ := CntInv.merged hsz hq hvl hvc hr hrows .here (Nat.zero_le _)
      (by rw [List.drop_zero]; exact hmf) (CntInv.start hvl hc30 hvc hr)
    rw [List.drop_zero] at j1 j2
    have hno : ∀ k, ¬ Later p (bounds n (segmentCount n threads)) (segmentCount n threads) k :=
      fun k ⟨j, h1, h2, _⟩ ↦ by rw [bounds_length] at h2; omega
    have hst : s'.2.1.steps = v.2.1.steps := by rw [(runSegs_get hr).1]; rfl
    refine ⟨⟨fun k ↦ J.le k (hno k), J.bound, fun i ↦ ?_⟩, fun k hk ↦ J.clean k (hno k) hk⟩
    show mf.2.1.bytecodeCount i + (gs.map (·.1.bytecodeCount i)).sum ≤ mf.2.1.steps
    have h1 : v.2.1.bytecodeCount i ≤ v.2.1.steps := hbc i
    have h2 : mf.2.1.bytecodeCount i = v.2.1.bytecodeCount i := congrFun J.bc i
    have := (j2 i).2
    omega

/-! ## The run -/

/-- **A run with segments keeps the counts in range**, so no cell's access count is above `counts` where
`segments::run` returns. -/
theorem loops_countsOk (hsz : plan.prog.size ≤ 2 ^ 32) {rows : List CountRow}
    (h : LoopsRows plan prog threads x y rows) (hx : CountsOk x.1 x.2.1) : CountsOk y.1 y.2.1 := by
  induction h with
  | done hw _ => exact countsOk_walk hw hx
  | brk hw _ hq _ =>
    have hq' := prep_serial hq
    rw [execDriver_toInterp] at hq'
    exact countsOk_walk hq' (countsOk_walk hw hx)
  | cont hw _ _ hrr _ ih => exact ih (countsOk_reaches (hw.reaches.trans hrr.reaches) hx)
  | dispatch hw _ hq hrr hd hrs hsr _ ih =>
    exact ih (dispatch_countsOk hsz hq (countsOk_reaches (hw.reaches.trans hrr.reaches) hx) hrs hd hsr)

end

#guard_axioms loops_countsOk

end ProverX64V3Clmul.Execute.SegRun.Top.Leave
