module

public import ProverEnd.SerialValid
public import ProverAsm.Contract.Prove.ReplayRowsOf
public import ProverAsm.Model.Segments.Stale.Runs
public import ProverAsm.Contract.Prove.SegSerial
public import LeanVM.Guest.Logic
public import Spec.Data.AdviceHints
public import Spec.Guest.Node
import ProverAsm.Model.Execute.MarkPops
import LeanVM.Prover.ExecuteCompleteLog
import ProverAsm.Model.Shim.AdviceCtx
import ProverAsm.Model.Execute.Arms
import LeanVM.Guest.PageCount.MainTail
import LeanVM.Guest.PageCount.TailHints
import LeanVM.Guest.Mode.HintsCtx
import LeanVM.Semantics.Lemmas
import ProverAsm.Heavy

/-!
# The exact page count of each halting guest run

**`guest_grows`**: `GrowsAfterMarks` for the aggregation guest, its hint table, any input and any witness streams, for each halting serial run, **with an unwritten read (status 17) or not**. So **`guest_pages`**: `execute_once` ends with the serial run's page count, whatever the threads.

One premise, `ReachesCall`: each valid execution of the guest reaches `main`'s last call (pc 12027), with `1` in cell 46 of `main`'s frame.

It goes on the states of `execute_once` themselves (`serial_valid`), not on the statement's executor, which stops at an unwritten read.
-/

namespace ProverEnd.Guest

open ProverAsm.Contract.Prove (SerialRun onePlan prog_size run_pages_exact)
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Guest
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (WalkState RHint Run gInj arms)
open ProverAsm.Model.Segments (Reaches execInterp run0 GrowsAfterMarks RunSteps)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Model (popsHint)

public section

/-- **Each valid execution of the guest reaches `main`'s last call**, with `1` in cell 46 of `main`'s frame. -/
@[expose] def ReachesCall : Prop :=
  ∀ {input : PublicInput} {t : Execution guestProgram}, ValidExecution guestProgram input t →
    ∃ k, SafeReached guestProgram t.memory k ⟨addressOfIndex 12027, 1⟩ ∧ t.memory.read (addressOfIndex 46) = some 1

end

/-- A hint that is no `witnessStack` and no `witnessHeap` pops no stream. -/
private theorem popsHint_false {h : Exec.Hint} (h1 : ∀ s b n, h ≠ .witnessStack s b n) (h2 : ∀ s p lo n, h ≠ .witnessHeap s p lo n) : popsHint h = false := by
  cases h <;> first | rfl | exact (h1 _ _ _ rfl).elim | exact (h2 _ _ _ _ rfl).elim

/-- The halting registers of a program with `2 ^ k` slots. -/
private theorem final_of {prog : LeanIsaProgram} {k : ℕ} (h : prog.logSize = k) : Registers.final prog = ⟨addressOfIndex (2 ^ k - 1), 1⟩ := by
  subst h
  rfl

/-- A run halts after one number of steps only. -/
private theorem halts_once {prog : LeanIsaProgram} {κ : ℕ} {L : MemoryImage κ} {r : Registers K} {a b : ℕ} (ha : run prog L a r = some (Registers.final prog))
    (hb : run prog L b r = some (Registers.final prog)) : a = b := by
  have key : ∀ {a b : ℕ}, run prog L a r = some (Registers.final prog) → run prog L b r = some (Registers.final prog) → ¬ a < b := by
    intro a b ha hb hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
    rw [Nat.add_assoc, run_add, ha] at hb
    have hb : run prog L (d + 1) (Registers.final prog) = some (Registers.final prog) := hb
    rw [run_succ_of_eq rfl] at hb
    cases hb
  exact Nat.le_antisymm (Nat.le_of_not_lt (key hb ha)) (Nat.le_of_not_lt (key ha hb))

/-! ## The guest's states by number -/

/-- **Where a halting run of the guest is**: from step `j` on in `main`'s last instructions, `statement_digest` or the halting slot, at step `j + 1` at pc 12028, and that is before its end. -/
private theorem states_of {prog : LeanIsaProgram} (hprog : prog = guestProgram) (hA : ReachesCall) {input : PublicInput} {t : Execution prog} (hval : ValidExecution prog input t) {pcOf : ℕ → ℕ} {fpOf : ℕ → ℕ}
    (hrun : ∀ i ≤ t.stepCount, pcOf i < 2 ^ 19 ∧ run prog t.memory i ⟨addressOfIndex 0, 1⟩ = some ⟨addressOfIndex (pcOf i), addressOfIndex (fpOf i)⟩) :
    ∃ j, j + 1 < t.stepCount ∧ pcOf (j + 1) = 12028 ∧ ∀ i ≤ t.stepCount, j ≤ i → (12027 ≤ pcOf i ∧ pcOf i < 12048 ∨ 46572 ≤ pcOf i ∧ pcOf i < 46760) ∨ pcOf i = 2 ^ 19 - 1 := by
  subst hprog
  obtain ⟨k, ⟨hsafe, j, hj⟩, h46⟩ := hA hval
  obtain ⟨rfl, h1, hpath⟩ := main_tail h46 hsafe
  have pcAt : ∀ i ≤ t.stepCount, ∀ {pc : ℕ} {fp : K}, run guestProgram t.memory i ⟨addressOfIndex 0, 1⟩ = some ⟨addressOfIndex pc, fp⟩ → pc < 2 ^ 63 → pcOf i = pc := by
    intro i hi pc fp h hlt
    have h2 := congrArg Registers.pc (Option.some.inj ((hrun i hi).2.symm.trans h))
    have h3 := (hrun i hi).1
    exact Exec.gpow_inj (by omega) hlt h2
  have after : ∀ (d : ℕ) {r : Registers K}, run guestProgram t.memory d ⟨addressOfIndex 12027, 1⟩ = some r → run guestProgram t.memory (j + d) ⟨addressOfIndex 0, 1⟩ = some r := by
    intro d r h
    rw [run_add, hj]
    exact h
  have hend : run guestProgram t.memory t.stepCount ⟨addressOfIndex 0, 1⟩ = some (Registers.final guestProgram) := by
    rw [show addressOfIndex 0 = (1 : K) from pow_zero g]
    exact hval.2
  have hjn : j + 209 = t.stepCount := halts_once (after 209 hsafe) hend
  refine ⟨j, by omega, pcAt (j + 1) (by omega) (after 1 h1) (by omega), fun i hi hji ↦ ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hji
  rcases Nat.lt_or_ge d 209 with hd | hd
  · obtain ⟨pc, fp, h2, h3⟩ := hpath d hd
    rw [pcAt (j + d) hi (after d h2) (by omega)]
    exact Or.inl h3
  · obtain rfl : d = 209 := by omega
    have h2 := after 209 hsafe
    rw [final_of guest_logSize] at h2
    exact Or.inr (pcAt (j + 209) hi h2 (by omega))

/-! ## The serial walk's states by number -/

section Walk

variable {plan : ProverAsm.Model.Execute.Plan} {s t y : WalkState GPow}

private theorem step_steps (h : (execInterp plan).step s = .ok t) : t.2.1.steps = s.2.1.steps + 1 :=
  (ProverAsm.Model.Execute.walkStep_steps (T := GPow) (ks := s.2.2) (m := s.1) (r := s.2.1) (m' := t.1) (r' := t.2.1) (ks' := t.2.2) h).1

private theorem steps_le (h : Reaches (execInterp plan) s t) : s.2.1.steps ≤ t.2.1.steps := by
  induction h with
  | refl => exact le_rfl
  | step _ hst _ ih => have := step_steps hst; omega

private theorem nextFree_le (h : Reaches (execInterp plan) s t) : s.2.1.nextFree ≤ t.2.1.nextFree := by
  induction h with
  | refl => exact le_rfl
  | step _ hst _ ih => exact (ProverAsm.Model.Execute.interpStep_nextFree (arms GPow) hst).trans ih

/-- On the way from `s` to `y` there is a state after each number of steps between theirs. -/
private theorem state_at (h : Reaches (execInterp plan) s y) : ∀ {n : ℕ}, s.2.1.steps ≤ n → n ≤ y.2.1.steps →
    ∃ t, Reaches (execInterp plan) s t ∧ Reaches (execInterp plan) t y ∧ t.2.1.steps = n := by
  induction h with
  | refl s => exact fun h1 h2 ↦ ⟨s, .refl s, .refl s, by omega⟩
  | @step s u y hh hst hr ih =>
    intro n h1 h2
    have h3 := step_steps hst
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact ⟨s, .refl s, .step hh hst hr, rfl⟩
    · obtain ⟨t, h4, h5, h6⟩ := ih (by omega) h2
      exact ⟨t, .step hh hst h4, h5, h6⟩

private theorem reaches_trans (h : Reaches (execInterp plan) s t) (h' : Reaches (execInterp plan) t y) : Reaches (execInterp plan) s y := by
  induction h with
  | refl => exact h'
  | step hh hst _ ih => exact .step hh hst (ih h')

/-- A reservation covers its cells at once. -/
private theorem allocate_covers {m m' : ProverAsm.Model.Execute.Mem GPow} {r r' : Run} {ptr size : ℕ} (h0 : 0 < size) (e : ProverAsm.Model.Execute.allocate m r ptr size = .ok (m', r')) :
    r.nextFree < m'.used := by
  unfold ProverAsm.Model.Execute.allocate at e
  obtain ⟨cell, -, e⟩ := Exec.bind_ok.1 e
  obtain ⟨nf, hnf, e⟩ := Exec.bind_ok.1 e
  have hnf : nf = r.nextFree + size := by
    unfold ProverAsm.Model.Execute.runAt at hnf
    split at hnf
    · cases hnf; rfl
    · cases hnf
  obtain ⟨m1, h1, e⟩ := Exec.bind_ok.1 e
  cases e
  have h2 := ProverAsm.Model.Segments.Stale.put_used_le h1
  rw [ite_eq_left (show r.nextFree < nf by omega), ProverAsm.Model.Execute.Mem.used_ensure] at h2
  omega

/-- No operation uncovers a cell. -/
private theorem used_preserves {T : Type} [ProverAsm.Model.Execute.GPowTable T] (N : ℕ) : ProverAsm.Model.Execute.Preserves (M := ProverAsm.Model.Execute.Mem T) fun m ↦ N ≤ m.used := by
  have he : ∀ (m : ProverAsm.Model.Execute.Mem T) (c : ℕ), m.used ≤ (m.ensure c).used := fun m c ↦ by
    rw [ProverAsm.Model.Execute.Mem.used_ensure]; exact le_max_left _ _
  exact {
    ensure := fun m c h ↦ h.trans (he m c)
    written := fun _ _ h ↦ h
    get := fun _ _ h ↦ h
    read := fun m c h ↦ by
      show N ≤ (ProverAsm.Model.Execute.Mem.read _ c).2.2.used
      rw [ProverAsm.Model.Execute.read_used]
      exact h.trans (he m c)
    put := fun _ _ _ _ h hs ↦ h.trans (ProverAsm.Model.Segments.Stale.put_used_le hs)
    bump := fun m c h ↦ by
      show N ≤ (ProverAsm.Model.Execute.Mem.bump _ c).2.used
      rw [ProverAsm.Model.Execute.bump_used]
      exact h.trans (he m c)
    derefCell := fun m a b m' h hs ↦ by
      rcases ProverAsm.Model.Segments.Stale.derefCell_cases (m := m) hs with ⟨-, hs⟩ | ⟨-, -, hs⟩ | ⟨-, -, rfl⟩
      · exact h.trans (ProverAsm.Model.Segments.Stale.put_used_le hs)
      · exact h.trans (ProverAsm.Model.Segments.Stale.put_used_le hs)
      · rw [(ProverAsm.Model.Segments.Stale.link_spec m a b).2.2.2.2.2.2]
        exact h.trans (by omega)
    row := fun _ _ h ↦ h
    gNote := fun _ _ h ↦ h
    gGrow := fun _ _ h ↦ h
    gPow := fun _ _ h ↦ h
    gLogBelow := fun _ _ _ h ↦ h }

/-- The pass at a `pc` whose one hint is a reservation covers a cell at the old free pointer. -/
private theorem step_covers {ptr size sid : ℕ} (h0 : 0 < size) (hh : plan.hintsAt s.2.1.pc = [(.alloc ptr size, sid)]) (h : (execInterp plan).step s = .ok t) : s.2.1.nextFree < t.1.used := by
  obtain ⟨m, r, ks⟩ := s
  have h : ProverAsm.Model.Execute.walkStep plan ks m r = .ok t := h
  unfold ProverAsm.Model.Execute.walkStep at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i m2 r2 ks2 hp
  cases h
  rw [ProverAsm.Model.Execute.stepAt_eq, show plan.hintsAt r.pc = _ from hh] at hp
  obtain ⟨⟨m1, r1⟩, h1, h2⟩ := Exec.bind_ok.1 hp
  rw [List.foldlM_cons] at h1
  obtain ⟨p, h3, h4⟩ := Exec.bind_ok.1 h1
  cases h4
  have h3 : ProverAsm.Model.Execute.runHint m r (.alloc ptr size) sid = .ok (m1, r1) := h3
  have h5 : r.nextFree < m1.used := allocate_covers h0 h3
  have h6 := congrArg (Except.map fun y : ProverAsm.Model.Execute.Mem GPow × Run × Array KeccakState ↦ ((y.2.1, y.2.2), y.1)) h2
  rw [← ProverAsm.Model.Execute.runOp_eq_M] at h6
  exact ProverAsm.Model.Execute.runOpS_pres (used_preserves (r.nextFree + 1)) plan ks _ _ _ _ _ (show _ ≤ (m1.gGrow _).used from h5) h6

/-- The same for the last state of a run that goes on from there. -/
private theorem run_covers {ptr size sid : ℕ} (h0 : 0 < size) (hh : plan.hintsAt s.2.1.pc = [(.alloc ptr size, sid)]) (h : Reaches (execInterp plan) s y)
    (hn : s.2.1.steps < y.2.1.steps) : s.2.1.nextFree < y.1.used := by
  cases h with
  | refl => omega
  | step _ hst hr => exact ProverAsm.Model.Segments.reaches_used hr (step_covers h0 hh hst)

end Walk

public section

variable {x : Input} {program : ProverAsm.Model.Shim.Program} {m : ProverAsm.Model.Execute.Mem GPow} {y y' : WalkState GPow} {es es' : List Emit}

/-- **Each halting serial run of the guest covers a cell after each state at a marked `pc`**, with an unwritten read or not. -/
theorem guest_grows (hA : ReachesCall) (hv : ValidInput x) (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hprog : x.prog = guestProgram) (hhints : x.adv.hints = Data.adviceHints)
    (h : SerialRun x program m y es) : GrowsAfterMarks (onePlan program) (m, run0 (onePlan program), #[]) y := by
  intro s hs hmark
  obtain ⟨hgood, henc, hwit, -, hctx, -⟩ := hsp.context hv
  have hnd : (program.decoded.witness.map (·.1)).Nodup := by rw [hwit]; exact hv.2.2.2.2
  obtain ⟨C, hC⟩ := ProverAsm.Model.Execute.ctxOf_ok gInj hgood henc program.decoded.witness
  obtain ⟨hP, -⟩ := ProverAsm.Model.Execute.planNew_rel gInj hgood henc hnd hC
  have hC' : Exec.Ctx.of x.prog x.adv = .ok C := hctx.symm.trans hC
  have hlog : x.prog.logSize = 19 := by rw [hprog]; exact guest_logSize
  have hsize : (onePlan program).prog.size = 2 ^ 19 := by obtain ⟨h1, h2, -⟩ := prog_size hv hsp; rw [h1, h2, hlog]
  obtain ⟨t, hval, hsteps, hrun⟩ := serial_valid hv hsp h
  rw [hlog] at hrun
  have hy := ProverAsm.Model.Segments.walk_reaches h.walk
  have hints : ∀ {pc : ℕ}, pc < 2 ^ 19 → C.hints[pc]?.getD [] = Mode.hintsAt Data.adviceHints pc := fun hpc ↦ by
    rw [Mode.ctx_hints hC' (by rw [hhints]; exact Mode.adviceHints_incr) (by rw [hlog]; exact hpc), hhints]
  -- the state after each number of steps
  have hat : ∀ i, ∃ s, i ≤ t.stepCount → Reaches (execInterp (onePlan program)) (m, run0 (onePlan program), #[]) s ∧ Reaches (execInterp (onePlan program)) s y ∧ s.2.1.steps = i := fun i ↦ by
    by_cases hi : i ≤ t.stepCount
    · obtain ⟨s, h1⟩ := state_at hy (n := i) (Nat.zero_le i) (hsteps ▸ hi)
      exact ⟨s, fun _ ↦ h1⟩
    · exact ⟨y, fun h ↦ absurd h hi⟩
  choose σ hσ using hat
  obtain ⟨j, hjn, hcall, htail⟩ := states_of hprog hA hval (pcOf := fun i ↦ (σ i).2.1.pc) (fpOf := fun i ↦ (σ i).2.1.fp) fun i hi ↦ by
    obtain ⟨h1, -, h3⟩ := hσ i hi
    obtain ⟨-, h4, h5⟩ := hrun _ h1
    rw [h3] at h5
    exact ⟨h4, h5⟩
  -- the marked state is before the call
  obtain ⟨hle, hpc, hruns⟩ := hrun s hs
  have hsj : s.2.1.steps < j := by
    by_contra hge
    have hi : s.2.1.steps ≤ t.stepCount := hsteps ▸ hle
    have h2 := htail _ hi (Nat.le_of_not_lt hge)
    obtain ⟨h3, -, h5⟩ := hσ _ hi
    obtain ⟨-, h6, h7⟩ := hrun _ h3
    rw [h5, hruns] at h7
    have h8 : s.2.1.pc = (σ s.2.1.steps).2.1.pc := Exec.gpow_inj (by omega) (by omega) (congrArg Registers.pc (Option.some.inj h7))
    obtain ⟨h', h9, h10⟩ := ProverAsm.Model.Execute.mark_pops hgood hP hmark
    rw [hints hpc, h8] at h9
    obtain ⟨n1, n2⟩ := tail_hints h2 h9
    rw [popsHint_false n1 n2] at h10
    cases h10
  -- the state at the call's next step is after it
  have hsy : Reaches (execInterp (onePlan program)) s y := ProverAsm.Model.Segments.walk_reaches (ProverAsm.Model.Segments.Stale.Reaches.never hs h.walk)
  obtain ⟨u, hsu, huy, hu⟩ := state_at hsy (n := j + 1) (by omega) (by omega)
  have hupc : u.2.1.pc = 12028 := by
    obtain ⟨h3, -, h5⟩ := hσ (j + 1) (by omega)
    obtain ⟨-, h6, h7⟩ := hrun _ h3
    obtain ⟨-, h8, h9⟩ := hrun u (reaches_trans hs hsu)
    rw [h5] at h7
    rw [hu, h7] at h9
    exact (Exec.gpow_inj (by omega) (by omega) (congrArg Registers.pc (Option.some.inj h9)).symm).trans hcall
  have hhu : ∃ sid, (onePlan program).hintsAt u.2.1.pc = [(.alloc 131 271, sid)] := by
    have h1 := hP.hints 12028 (show 12028 < (onePlan program).prog.size by rw [hsize]; omega)
    rw [hints (by omega), call_hints] at h1
    rw [hupc]
    change List.Forall₂ _ ((onePlan program).hintsAt 12028) _ at h1
    generalize (onePlan program).hintsAt 12028 = l at h1 ⊢
    cases h1 with
    | cons h1 h2 =>
      cases h2
      rename_i a
      obtain ⟨a, sid⟩ := a
      change ProverAsm.Model.Execute.HintRel _ a sid _ at h1
      cases h1
      exact ⟨_, rfl⟩
  obtain ⟨sid, hhu⟩ := hhu
  exact lt_of_le_of_lt (nextFree_le hsu) (run_covers (by omega) hhu huy (by omega))

/-- **`execute_once` ends with the serial run's page count on each halting run of the guest**, whatever the threads, with an unwritten read or not. -/
theorem guest_pages (hA : ReachesCall) (hv : ValidInput x) (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hprog : x.prog = guestProgram) (hhints : x.adv.hints = Data.adviceHints)
    (h : SerialRun x program m y es) {threads : Nat} {segments : Bool} (h' : RunSteps GPow (onePlan program) x.prog threads segments (x.input.word0, x.input.word1) y' es') : y'.1.pages = y.1.pages :=
  run_pages_exact hv hsp h (guest_grows hA hv hsp hprog hhints h) h'

end

end ProverEnd.Guest

#guard_axioms ProverEnd.Guest.guest_grows
#guard_axioms ProverEnd.Guest.guest_pages
#guard_axioms LeanVM.Guest.main_tail
#guard_axioms LeanVM.Guest.call_hints
#guard_axioms LeanVM.Guest.tail_hints
