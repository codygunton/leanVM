module

public import ProverAsm.Model.Segments.SegEmitsTail
public import ProverAsm.Model.Segments.SegRowsSim
public import ProverAsm.Model.Segments.WalkRowsEmits
public import ProverAsm.Model.Segments.WalkRowsNever
public import ProverX64V3Clmul.Execute.SegRun.Top.Cuts

/-!
# The rows of a pass of `segments::run`'s loop, before its dispatch

`PassRows c s y u es'`: from the loop's head at `s` the pass walked to the mark's state `y` and on to `u`; the steps `es'` pushed since the entry are the
emits of the rows of the passes before it, of the walk to `y` and of the walks from `y` to `u`. Each walk keeps it (`PassRows.next`); at the pass's end
it gives the rows of a run that ends there (`PassRows.brk`) or goes on (`PassRows.contE`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open ProverAsm.Model.Execute (WalkState walkEmits)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments
open ProverAsm.Model.Trace (CountRow Emit)

@[expose] public section

/-- **The rows of a pass so far**, from the loop's head at `s`, through the mark's state `y`, at `u`. -/
def PassRows [Kraken.Labels] (c : Ctx) (s y u : WalkState GPow) (es' : List Emit) : Prop :=
  ∃ rs rs1 rs2 : List CountRow, es' = (rs ++ rs1 ++ rs2).map (·.emit) ∧
    (∀ z rs'', LoopsRows c.plan c.prog c.threads s z rs'' → LoopsRows c.plan c.prog c.threads c.x0 z (rs ++ rs'')) ∧
    WalkRows (execInterp c.plan) (serialRow c.plan c.prog) .first s rs1 ∧
    ReachRows (execInterp c.plan) (serialRow c.plan c.prog) y u rs2

end

public section

variable [Kraken.Labels] {c : Ctx} {s y u v : WalkState GPow} {es' : List Emit}

/-- **From the mark's state on.** -/
theorem PassRows.reaches (h : PassRows c s y u es') : Reaches (execInterp c.plan) y u := by
  obtain ⟨_, _, _, _, _, _, h⟩ := h
  exact h.reaches

/-- At the mark: the walk from the loop's head. -/
theorem PassRows.first (h : ContE c s es') (hcl : s.1.Clean) (hw : Walk (execInterp c.plan) .first s (.ok (true, y))) :
    PassRows c s y y (es' ++ walkEmits c.plan c.prog .first s.2.2 s.1 s.2.1) := by
  obtain ⟨rs, rfl, hE⟩ := h
  obtain ⟨rs1, h1, e1⟩ := walk_rows_emits (prog := c.prog) hw hcl
  refine ⟨rs, rs1, [], ?_, hE, h1, .refl _⟩
  rw [List.append_nil, List.map_append, e1]
  rfl

/-- A walk that goes on to `v`. -/
theorem PassRows.next {stop : Stop} (h : PassRows c s y u es') (hcl : u.1.Clean)
    (hw : Walk (execInterp c.plan) stop u (.ok (true, v))) :
    PassRows c s y v (es' ++ walkEmits c.plan c.prog (toExecStop stop) u.2.2 u.1 u.2.1) := by
  obtain ⟨rs, rs1, rs2, rfl, hE, h1, h2⟩ := h
  obtain ⟨rs3, h3, e3⟩ := walk_rows_emits (prog := c.prog) hw hcl
  refine ⟨rs, rs1, rs2 ++ rs3, ?_, hE, h1, h2.trans (h3.reach hw)⟩
  rw [← List.append_assoc, List.map_append (l₂ := rs3), e3]

/-- **The pass goes on without a dispatch** at `u`. -/
theorem PassRows.contE (h : PassRows c s y u es') (hw : Walk (execInterp c.plan) .first s (.ok (true, y)))
    (hp : prep (execDriver c.plan) c.threads y (.exit (.cont u))) : ContE c u es' := by
  obtain ⟨rs, rs1, rs2, rfl, hE, h1, h2⟩ := h
  refine ⟨rs ++ rs1 ++ rs2, rfl, fun z rs'' hz ↦ ?_⟩
  have := hE z _ (.cont hw h1 hp h2 hz)
  simpa only [List.append_assoc] using this

/-- **The program ends in a walk of the pass** from `u`, at `v`. -/
theorem PassRows.brk {stop : Stop} (h : PassRows c s y u es') (hcl : u.1.Clean) (hw : Walk (execInterp c.plan) .first s (.ok (true, y)))
    (hw' : Walk (execInterp c.plan) stop u (.ok (false, v))) (hp : prep (execDriver c.plan) c.threads y (.exit (.brk v))) :
    ∃ rows : List CountRow, es' ++ walkEmits c.plan c.prog (toExecStop stop) u.2.2 u.1 u.2.1 = rows.map (·.emit) ∧
      LoopsRows c.plan c.prog c.threads c.x0 v rows := by
  obtain ⟨rs, rs1, rs2, rfl, hE, h1, h2⟩ := h
  obtain ⟨rs3, h3, e3⟩ := walk_rows_emits (prog := c.prog) hw' hcl
  have key : ∀ {a b : WalkState GPow} {l l' : List CountRow}, ReachRows (execInterp c.plan) (serialRow c.plan c.prog) a b l →
      WalkRows (execInterp c.plan) (serialRow c.plan c.prog) .never b l' →
      WalkRows (execInterp c.plan) (serialRow c.plan c.prog) .never a (l ++ l') := by
    intro a b l l' h h'
    induction h with
    | refl => exact h'
    | step hh hs _ ih => exact .next hh rfl hs (ih h')
  refine ⟨rs ++ (rs1 ++ (rs2 ++ rs3)), ?_, hE v _ (.brk hw h1 hp (key h2 (h3.never_of_halt hw')))⟩
  rw [← e3, ← List.map_append]
  simp only [List.append_assoc]

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
