module

public import ProverAsm.Model.Segments.Lanes
public import ProverAsm.Model.Segments.RunBounds
import ProverAsm.Heavy

/-!
# A run with segments ends as the serial run

Where the statement's executor halts, two runs of `execute_once` on one input, each with segments or without them, end alike (`RunSteps.same`): the same cells,
`used`, highest count, unwritten reads, steps, instruction counts, trace steps and `KECCAK` states in their order. The memory's pages are not in `SameEnd`: a dispatch reserves
pages up to the loop's last heap cell, which no run needs to touch. `runs_end`: each run ends in a state related to the one end of the statement's run.

- `Mem.Tight`: the serial memory has no page past the one of its last cell, so the pages of the serial run are the fewest (`Mem.Tight.le`);
- **`loops_no_error`**: `segments::run` does not fail there.
-/

namespace ProverAsm.Model.Execute.Mem

variable {T : Type} {m m' : Mem T}

@[expose] public section

/-- **No page past the one of the last cell covered.** -/
def Tight (m : Mem T) : Prop := m.pages * page < m.used + page

end

public section

theorem Tight.ensure (h : m.Tight) (c : Nat) : (m.ensure c).Tight := by
  unfold Mem.ensure
  split
  · rename_i hc
    show max m.pages (c / page + 1) * page < c + 1 + page
    have h1 : m.pages * page < m.used + page := h
    have h2 := Nat.div_mul_le_self c page
    rcases Nat.le_total m.pages (c / page + 1) with hl | hl
    · rw [Nat.max_eq_right hl, Nat.add_mul, Nat.one_mul]
      omega
    · rw [Nat.max_eq_left hl]
      omega
  · exact h

theorem Tight.store {c : Nat} {v : LeanVM.Parameters.E} {b : Bool} (h : m.Tight) (hs : m.store c v = .ok (b, m')) : m'.Tight := by
  rw [Execute.store_eq] at hs
  split at hs
  · cases hs
  · cases hs
    exact h.ensure c

theorem Tight.spreadTo {v : LeanVM.Parameters.E} : ∀ {ps todo todo' : List Nat} {m m' : Mem T}, m.Tight → Mem.spreadTo v ps (todo, m) = .ok (todo', m') → m'.Tight
  | [], _, _, _, _, h, hs => by cases hs; exact h
  | p :: ps, todo, todo', m, m', h, hs => by
    rw [spreadTo_cons] at hs
    split at hs
    · cases hs
    · rename_i b m1 hst
      exact (h.store hst).spreadTo hs

theorem Tight.spreadLoop {v : LeanVM.Parameters.E} : ∀ (n : Nat) {todo : List Nat} {m m' : Mem T}, m.Tight → Mem.spreadLoop v n todo m = .ok m' → m'.Tight
  | 0, _, _, _, h, hs => by cases hs; exact h
  | n + 1, todo, m, m', h, hs => by
    rcases todo with _ | ⟨q, todo⟩
    · rw [spreadLoop_nil] at hs; cases hs; exact h
    · rw [spreadLoop_cons] at hs
      split at hs
      · cases hs
      · rename_i todo1 m1 hst
        exact Tight.spreadLoop n (Tight.spreadTo (m := m.setLinks q []) h hst) hs

theorem Tight.put {c : Nat} {v : LeanVM.Parameters.E} (h : m.Tight) (hs : m.put c v = .ok m') : m'.Tight := by
  rw [Execute.put_eq] at hs
  split at hs
  · cases hs
  · rename_i b m1 hst
    have h1 := h.store hst
    split at hs
    · exact Tight.spreadLoop _ h1 hs
    · cases hs; exact h1

theorem Tight.linkTo (h : m.Tight) (x y : Nat) : (m.linkTo x y).Tight := by
  have h1 := h.ensure x
  unfold Mem.linkTo
  dsimp only
  split <;> exact h1

theorem Tight.derefCell {a b : Nat} (h : m.Tight) (hs : m.derefCell a b = .ok m') : m'.Tight := by
  unfold Mem.derefCell at hs
  split at hs
  · exact h.put hs
  · split at hs
    · exact h.put hs
    · cases hs
      exact (h.linkTo a b).linkTo b a

/-- **A tight memory has the fewest pages** of those that cover its cells. -/
theorem Tight.le (h : m.Tight) {P : Nat} (hP : m.used ≤ P * page) : m.pages ≤ P := by
  have h1 : m.pages * page < m.used + page := h
  have h2 : m.pages * page < (P + 1) * page := by rw [Nat.add_mul, Nat.one_mul]; omega
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right h2)

end

end ProverAsm.Model.Execute.Mem

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (Mem Plan Run WalkState GPowTable LawfulGPowTable Preserves walkStep_eq_M walkStepM_pres walk walkEmits GInj Arms PlanRel StRelG StreamRel
  ExecError LanesAt lanesAt_nil maxIndex)
open ProverAsm.Model.Trace (CountRow)

@[expose] public section

/-- **Two runs end alike**, but for the memory's links, pages and table. `lanes`: the `KECCAK` states, in their order. -/
structure SameEnd {T : Type} (y y' : WalkState T) : Prop where
  cells : y'.1.cells = y.1.cells
  used : y'.1.used = y.1.used
  counts : y'.1.counts = y.1.counts
  reads : y'.1.unwrittenReads = y.1.unwrittenReads
  steps : y'.2.1.steps = y.2.1.steps
  bc : y'.2.1.bytecodeCount = y.2.1.bytecodeCount
  lanes : y'.2.2 = y.2.2

end

public section

variable {T : Type} [GPowTable T]

theorem mem_tight_preserves : Preserves (M := Mem T) Mem.Tight where
  ensure _ c h := h.ensure c
  written _ _ h := h
  get _ _ h := h
  read _ c h := by
    have h1 := h.ensure c
    show (Mem.read _ c).2.2.pages * _ < (Mem.read _ c).2.2.used + _
    rw [Execute.read_pages, Execute.read_used]
    exact h1
  put _ _ _ _ h hs := h.put hs
  bump _ c h := by
    have h1 := h.ensure c
    show (Mem.bump _ c).2.pages * _ < (Mem.bump _ c).2.used + _
    rw [Execute.bump_pages, Execute.bump_used]
    exact h1
  derefCell _ _ _ _ h hs := h.derefCell hs
  row _ _ h := h
  gNote _ _ h := h
  gGrow _ _ h := h
  gPow _ _ h := h
  gLogBelow _ _ _ h := h

/-- What each operation of the serial memory keeps, a serial piece keeps. -/
theorem reaches_pres {P : Mem T → Prop} (hP : Preserves (M := Mem T) P) {plan : Plan} {x t : WalkState T} (h : Reaches (execInterp plan) x t) (hx : P x.1) : P t.1 := by
  induction h with
  | refl => exact hx
  | step _ hst _ ih => exact ih (walkStepM_pres hP hx ((walkStep_eq_M _ _ _ _).trans hst))

/-- The start's memory is tight. -/
theorem startMem_tight {plan : Plan} {v0 v1 : E} {m : Mem T} (h : startMem T plan (v0, v1) = .ok m) : m.Tight := by
  unfold startMem at h
  rcases h0 : (initMem T plan).put 0 v0 with e | m1
  · rw [h0] at h; cases h
  rw [h0] at h
  change Except.mapError _ (m1.put 1 v1) = _ at h
  have h1 : m1.put 1 v1 = .ok m := Execute.mapError_eq_ok h
  have hn : (Mem.new (GPowTable.new (max (plan.prog.size + 2) plan.mainFrame) : T)).Tight := by
    show 0 * Execute.page < 0 + Execute.page
    decide
  exact ((hn.ensure _).put h0).put h1

variable [SharedGPowTable T] [LawfulGPowTable T] [LawfulSharedGPowTable T] {names : Array String} {C : Exec.Ctx} {plan : Plan} {prog : LeanIsaProgram}

/-- **A run with segments keeps `CountsHit`**: a merge leaves the serial memory's cells and highest count. -/
theorem loopsRows_countsHit (hg : GInj) (A : Arms T) (hP : PlanRel names plan C) (hsz : plan.prog.size ≤ 2 ^ 29) (hpos : 0 < plan.prog.size)
    {threads : Nat} {s y : WalkState T} {rows : List CountRow} (h : LoopsRows plan prog threads s y rows) :
    ∀ {σ : Exec.St}, StRelG names C s.1 s.2.1 σ → s.1.SerialOk → (∃ σf, specRun C σ = .ok σf) → s.1.CountsHit → y.1.CountsHit := by
  have hsz' : plan.prog.size ≤ maxIndex := le_trans hsz (Nat.pow_le_pow_right (by decide) (by decide))
  induction h with
  | done hw _ => exact fun _ _ _ hh ↦ walk_countsHit hw hh
  | brk hw _ hq _ =>
    intro _ _ _ _ hh
    have hq' := prep_serial hq
    rw [execDriver_toInterp] at hq'
    exact walk_countsHit hq' (walk_countsHit hw hh)
  | cont hw _ _ hrr _ ih =>
    intro σ hσ hc hok hh
    have hr := hw.reaches.trans hrr.reaches
    obtain ⟨σu, he, hu⟩ := reaches_run hg A hP hsz hpos hr hσ hok
    exact ih hu (reaches_serialOk hr hc) (he ▸ hok) (reaches_pres mem_countsHit_preserves hr hh)
  | dispatch hw _ hq hrr hd hrsg hsr _ ih =>
    intro σ hσ hc hok hh
    have hrv := hw.reaches.trans hrr.reaches
    obtain ⟨σv, hev, hv⟩ := reaches_run hg A hP hsz hpos hrv hσ hok
    have hcv := reaches_serialOk hrv hc
    obtain ⟨t', ht', hwr, hgw, -⟩ := dispatch_countRows A hsz' prog hv hcv hq hd hrsg hsr
    obtain ⟨σt, het, htr⟩ := reaches_run hg A hP hsz hpos ht' hv (hev ▸ hok)
    refine ih (StRelG.of_rel htr hwr hgw) (Mem.SerialOk.of_rel (reaches_serialOk ht' hcv) hwr) (het ▸ hev ▸ hok) ?_
    have h1 := reaches_pres mem_countsHit_preserves (hrv.trans ht') hh
    unfold Mem.CountsHit at h1 ⊢
    rw [hwr.1.cells, hwr.1.counts]
    exact h1

/-- **The end of each run is related to the one end of the statement's run**, with segments or without them. -/
theorem runs_end {pi : PublicInput} (hlog : prog.logSize < 30) {adv : Exec.Advice} (hC : Exec.Ctx.of prog adv = .ok C)
    (hP : PlanRel names plan C) (hstr : StreamRel names C plan.streams ∅) (hmf : plan.mainFrame = adv.mainFrame)
    {e : LeanVM.Semantics.Execution prog} (hex : Exec.execute prog pi adv = .ok e) {m : Mem T} (hm : startMem T plan (pi.word0, pi.word1) = .ok m) :
    ∃ σf : Exec.St, ∀ {threads : Nat} {segments : Bool} {y : WalkState T} {es : List Trace.Emit}, RunSteps T plan prog threads segments (pi.word0, pi.word1) y es →
      StRelG names C y.1 y.2.1 σf ∧ y.1.SerialOk ∧ y.1.CountsHit := by
  have hs : plan.prog.size = 2 ^ prog.logSize := hP.size.trans (Execute.Ctx.of_size hC)
  have hsz : plan.prog.size ≤ 2 ^ 29 := by
    rw [hs]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hpos : 0 < plan.prog.size := by rw [hs]; exact Nat.two_pow_pos _
  obtain ⟨σ, hσ, hso, -, σf, hσf, -⟩ := start_tracks hlog hC hP hstr hmf hex hm
  have hh := startMem_countsHit hm
  have hg := Execute.gInj
  have A := Execute.arms T
  refine ⟨σf, fun {threads segments y es} h ↦ ?_⟩
  obtain ⟨m', hm', hrun⟩ := h
  obtain rfl : m = m' := Except.ok.inj (hm.symm.trans hm')
  cases segments with
  | true =>
    obtain ⟨rows, hrows, rfl⟩ := hrun
    obtain ⟨-, h2, σ', h3, h4⟩ := loopsRows_lanes hg A hP hsz hpos hrows hσ hso ⟨σf, hσf⟩ (lanesAt_nil m)
    obtain rfl := Except.ok.inj (h3.symm.trans hσf)
    exact ⟨h4, h2, loopsRows_countsHit hg A hP hsz hpos hrows hσ hso ⟨_, hσf⟩ hh⟩
  | false =>
    obtain ⟨⟨b, hw⟩, -⟩ := hrun
    have hW := walk_never (T := T) plan #[] m (run0 plan)
    rw [hw] at hW
    change Walk _ _ _ (.ok (b, y)) at hW
    cases b with
    | true => exact absurd hW never_stops
    | false =>
      obtain ⟨σ', h3, h4⟩ := halts_run hg A hP hsz hpos hW hσ ⟨σf, hσf⟩
      obtain rfl := Except.ok.inj (h3.symm.trans hσf)
      exact ⟨h4, walk_serialOk hW hso, walk_countsHit hW hh⟩

/-- **Two runs on one input end alike, with the same steps.** -/
theorem RunSteps.same {pi : PublicInput} (hlog : prog.logSize < 30) {adv : Exec.Advice} (hC : Exec.Ctx.of prog adv = .ok C)
    (hP : PlanRel names plan C) (hstr : StreamRel names C plan.streams ∅) (hmf : plan.mainFrame = adv.mainFrame)
    {e : LeanVM.Semantics.Execution prog} (hex : Exec.execute prog pi adv = .ok e) {threads threads' : Nat} {segments segments' : Bool} {y y' : WalkState T}
    {es es' : List Trace.Emit} (h : RunSteps T plan prog threads segments (pi.word0, pi.word1) y es)
    (h' : RunSteps T plan prog threads' segments' (pi.word0, pi.word1) y' es') : SameEnd y y' ∧ es' = es := by
  obtain ⟨⟨m, hm, he⟩, hb, hc, hl, -⟩ := h.ends hlog hC hP hstr hmf hex
  obtain ⟨⟨m', hm', he'⟩, hb', hc', hl', -⟩ := h'.ends hlog hC hP hstr hmf hex
  obtain rfl : m = m' := Except.ok.inj (hm.symm.trans hm')
  obtain rfl : es' = es := he'.trans he.symm
  obtain ⟨σf, hall⟩ := runs_end hlog hC hP hstr hmf hex hm
  obtain ⟨r, ho, hh⟩ := hall h
  obtain ⟨r', ho', hh'⟩ := hall h'
  have hcell : y'.1.cells = y.1.cells := funext fun c ↦ by
    have h1 : (y'.1.cells c).word = (y.1.cells c).word := (r'.1.mem.word c).trans (r.1.mem.word c).symm
    have h2 : (y'.1.cells c).state = (y.1.cells c).state := (r'.1.mem.state c).trans (r.1.mem.state c).symm
    have h3 : (y'.1.cells c).count = (y.1.cells c).count := congrFun (hc'.trans hc.symm) c
    generalize y'.1.cells c = a at h1 h2 h3 ⊢
    generalize y.1.cells c = b at h1 h2 h3 ⊢
    cases a
    cases b
    cases h1
    cases h2
    cases h3
    rfl
  -- the highest count is a cell's, and none is above it
  have hle : ∀ {u v : Mem T}, u.cells = v.cells → u.CountsHit → v.SerialOk → u.counts ≤ v.counts := fun {u v} huv hu hv ↦ by
    rcases hu with hu | ⟨k, hu⟩
    · omega
    · rw [← hu, huv]
      exact hv.2.1 k
  refine ⟨⟨hcell, r'.1.mem.used.trans r.1.mem.used.symm, Nat.le_antisymm (hle hcell hh' ho) (hle hcell.symm hh ho'), r'.1.mem.reads.trans r.1.mem.reads.symm,
    r'.1.steps.trans r.1.steps.symm, hb'.trans hb.symm, ?_⟩, rfl⟩
  have e1 := hl.eq
  have e2 := hl'.eq
  rw [hcell] at e2
  exact Array.toList_inj.1 (e2.trans e1.symm)

/-- **`segments::run` does not fail where the statement's executor halts.** -/
theorem loops_no_error {pi : PublicInput} (hlog : prog.logSize < 30) {adv : Exec.Advice} (hC : Exec.Ctx.of prog adv = .ok C)
    (hP : PlanRel names plan C) (hstr : StreamRel names C plan.streams ∅) (hmf : plan.mainFrame = adv.mainFrame)
    {e : LeanVM.Semantics.Execution prog} (hex : Exec.execute prog pi adv = .ok e) {m : Mem T} (hm : startMem T plan (pi.word0, pi.word1) = .ok m)
    {threads : Nat} {err : ExecError} : ¬ Loops (execDriver plan) (segMachine plan) threads (m, run0 plan, #[]) (.error err) := fun h ↦ by
  have hs : plan.prog.size = 2 ^ prog.logSize := hP.size.trans (Execute.Ctx.of_size hC)
  have hsz : plan.prog.size ≤ 2 ^ 29 := by
    rw [hs]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hpos : 0 < plan.prog.size := by rw [hs]; exact Nat.two_pow_pos _
  obtain ⟨σ, hσ, hso, -, σf, hσf, -⟩ := start_tracks hlog hC hP hstr hmf hex hm
  have hD : DispatchSoundRel names C plan (segMachine (T := T) plan) threads :=
    dispatchSoundRel_segMachine (Execute.arms T) (le_trans hsz (Nat.pow_le_pow_right (by decide) (by decide)))
  obtain ⟨e', he', -⟩ := loops_spec Execute.gInj (Execute.arms T) hP hsz hpos hD h (K := specKeccaks C σ) (σ := σ) (.inl ⟨hσ, by simp⟩) (.inr hso)
  rw [hσf] at he'
  cases he'

end

end ProverAsm.Model.Segments

#guard_axioms ProverAsm.Model.Segments.RunSteps.same
#guard_axioms ProverAsm.Model.Segments.loops_no_error
