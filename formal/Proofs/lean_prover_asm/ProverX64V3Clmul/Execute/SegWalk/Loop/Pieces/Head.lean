module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.Pieces.HeadCD
public import ProverX64V3Clmul.Execute.SegWalk.Loop.Pieces.HeadEF

/-!
# `walk::<Segment>`'s loop head (x86-64): `Pieces.head`

From the loop's head (`HeadSt`) the head's stages run in turn:

- at `.LBB520_1` (123), the halt test (`head_a`): the write-back, the error exit, or on to 131;
  at `.LBB520_4` (131) the pc is below the last slot, and the model's head test is `false`;
- the pc's `at` entry and the stop's kind (`head_b`): `Stop::First` (`head_c`) and `Stop::At`
  (`head_d`) to the write-back, or on to the step limit at 175, as no list and `Stop::Never` are;
- the step limit (`head_e`): the error exit, the dispatch without a list, or the list (`head_f`):
  the dispatch without hints, or the hint loop's body.

`head_piece` is `Pieces.head`, for the runtime `rt` and stack `S` whose `ExecError::new` holds
its contract (`ExecErrorNewSpec` for the handlers' stack `S - (walkFrame + 8)`, `Ctx.hS`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Model.Segments (segInterp reached)

public section

variable [Host] {E : RunCfg} {k : Nat} {c : Ctx} {a : Start}

/-- **From the step limit** (175): the error exit, a stop, or a pass's first state. -/
theorem head_ef (hR : E.Ok) (hF : E.Full) (hCI : CallIn E c a) (hpl : Placed code k) {n : Nat} (hE : HeadFails c a n → ExecErrorNewE E c.rt c.hS)
    {st : MachineState}
    (h : HeadMid k c a 175 n (fun s ↦ reached (segInterp c.plan) c.stop (xOf a s) = false) st) :
    Eventually E.tr (fun st ↦ (HeadEnds c a n ∧ ExitSt k c a st) ∨ (HeadFails c a n ∧ ErrSt k c a st) ∨ (HeadFails c a n ∧ E.Stp st) ∨
      ∃ s0 : LS, s0.r.steps = n ∧ (TopSt k c a s0 0 st ∨ (c.plan.hintsAt s0.r.pc = [] ∧ DispSt k c a s0 st))) st :=
  (head_e hR hF hCI hpl hE h).bindR fun st' h' ↦ by
    rcases h' with h' | h' | ⟨s0, hs0, h'⟩ | h'
    · exact .done _ (.inr (.inl h'))
    · exact .done _ (.inr (.inr (.inl h')))
    · exact .done _ (.inr (.inr (.inr ⟨s0, hs0, .inr h'⟩)))
    · exact (head_f hR hCI hpl h').monoR fun _ h ↦ h.elim False.elim
        fun h ↦ .inr (.inr (.inr h))

/-- **Past the halt test** (131): the stop test, then the step limit on. -/
theorem head_131 (hR : E.Ok) (hF : E.Full) (hCI : CallIn E c a) (hpl : Placed code k) {n : Nat} (hE : HeadFails c a n → ExecErrorNewE E c.rt c.hS)
    {st : MachineState} (h : At131 k c a n st) :
    Eventually E.tr (fun st ↦ (HeadEnds c a n ∧ ExitSt k c a st) ∨ (HeadFails c a n ∧ ErrSt k c a st) ∨ (HeadFails c a n ∧ E.Stp st) ∨
      ∃ s0 : LS, s0.r.steps = n ∧ (TopSt k c a s0 0 st ∨ (c.plan.hintsAt s0.r.pc = [] ∧ DispSt k c a s0 st))) st := by
  have hcd : ∀ st', ((HeadEnds c a n ∧ ExitSt k c a st') ∨ False ∨
      HeadMid k c a 175 n (fun s ↦ reached (segInterp c.plan) c.stop (xOf a s) = false) st') →
      Eventually E.tr (fun st ↦ (HeadEnds c a n ∧ ExitSt k c a st) ∨ (HeadFails c a n ∧ ErrSt k c a st) ∨ (HeadFails c a n ∧ E.Stp st) ∨
        ∃ s0 : LS, s0.r.steps = n ∧ (TopSt k c a s0 0 st ∨ (c.plan.hintsAt s0.r.pc = [] ∧ DispSt k c a s0 st))) st' := by
    rintro st' (h' | h' | h')
    · exact .done _ (.inl h')
    · exact h'.elim
    · exact head_ef hR hF hCI hpl hE h'
  refine (head_b hR hCI hpl h).bindR fun st' h' ↦ ?_
  rcases h' with h' | h' | h' | h'
  · exact h'.elim
  · exact head_ef hR hF hCI hpl hE h'
  · exact (head_c hR hCI hpl h').bindR hcd
  · exact (head_d hR hCI hpl h').bindR hcd

/-- **The loop's head**: from `HeadSt`, the write-back, the error exit, a stop, or a pass's first
state. -/
theorem head_step (hR : E.Ok) (hF : E.Full) (hCI : CallIn E c a) (hpl : Placed code k) {n : Nat} (hE : HeadFails c a n → ExecErrorNewE E c.rt c.hS)
    {st : MachineState} (h : HeadSt k c a n st) :
    Eventually E.tr (fun st ↦ (HeadEnds c a n ∧ ExitSt k c a st) ∨ (HeadFails c a n ∧ ErrSt k c a st) ∨ (HeadFails c a n ∧ E.Stp st) ∨
      ∃ s0 : LS, s0.r.steps = n ∧ (TopSt k c a s0 0 st ∨ (c.plan.hintsAt s0.r.pc = [] ∧ DispSt k c a s0 st))) st := by
  obtain ⟨s, hI, hn, hrbp, hr10, ⟨hpc, -, hrax⟩ | ⟨hpc, hlt⟩⟩ := h
  · refine (head_a hR hF hCI hpl hE hI hn hrbp hr10 hpc hrax).bindR fun st' h' ↦ ?_
    rcases h' with h' | h' | h' | h'
    · exact .done _ (.inl h')
    · exact .done _ (.inr (.inl h'))
    · exact .done _ (.inr (.inr (.inl h')))
    · exact head_131 hR hF hCI hpl hE h'
  · exact head_131 hR hF hCI hpl hE ⟨hpc, s, hI, hn, hrbp, hr10, walkHead_go (by omega) fun h ↦ by omega⟩

/-- **`Pieces.head`**, for the kits `K`, `LK`, the runtime `rt` and the walk's stack `S` whose
`ExecError::new` holds its contract for the handlers' stack (`Ctx.hS`). -/
theorem head_piece {K : SegRun.WalkKit ProverAsm.Model.Hints.GPow} {LK : LoopKit} {rt : Runtime} {S : Nat}
    (hR : E.Ok) (hF : E.Full) (hE : ExecErrorNewE E rt (S - (walkFrame + 8))) (hpl : Placed code k) :
    ∀ (c : Ctx) a n st, c.Is K LK rt S → CallIn E c a → HeadSt k c a n st →
      Eventually E.tr (fun st ↦ ExitSt k c a st ∨ ErrSt k c a st ∨ E.Stp st ∨
        ∃ s0 : LS, s0.r.steps = n ∧ (TopSt k c a s0 0 st ∨ DispSt k c a s0 st)) st :=
  fun c _ _ _ ⟨_, _, hrt, hS⟩ hCI h ↦
    (head_step hR hF hCI hpl (fun _ ↦ by unfold Ctx.hS; rw [hrt, hS]; exact hE) h).monoR fun _ h ↦ h.imp And.right (Or.imp And.right (Or.imp And.right fun ⟨s0, hn, h⟩ ↦ ⟨s0, hn, h.imp_right And.right⟩))

end

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Loop.head_piece

end ProverX64V3Clmul.Execute.SegWalk.Loop
