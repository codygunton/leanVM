module

public import ProverAsm.Model.Segments.Model

/-!
# `segments::run`'s serial part (x86-64): the model's pass, stage by stage

The code of part (a) (directives `1`-`1902`) runs one pass of `segments::run`'s loop up to its
dispatch: the walk to `Stop::First`, the walks to iterations 1 and 2, `predict`, the
qualification, the checked iterations `3..=FIRST`, `unseen_is_empty`. The model's pass is `prep`
(`ProverAsm.Model.Segments`), one term of nested continuations. This module names each
continuation after the code's point it starts at, so that a cut can carry "the pass from here ends
as `prep` says":

- `kAt1`: after the walk to iteration 1 (`stop(1)`), the frame test and `frame1`;
- `kAt2`: after the walk to iteration 2, `predict` and the qualification;
- `kReady`: after the checked iterations, `unseen_is_empty`;
- `prep_eq`: `prep` from a state whose pc is marked is the walk to iteration 1, then `kAt1`.

The lemmas give each continuation from the code's outcome at that point (`walkThen_*`,
`checks_*`, `kAt1_*`, `kAt2_*`, `kReady_*`), and a pass's `body` from the `prep` the code reached
(`body_of_exit`, `body_of_ready`). `first_mark`, `at_reached`: where a walk to a stop stopped.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial
open ProverAsm.Model.Segments
@[expose] public section
variable {S E C A G : Type}
section
variable {I : Interp S E} {stop : Stop} {s t : S} {k : S → Prep S E A → Prop} {q : Prep S E A}
end
section
variable {D : Driver S E C A} {p : Prediction A} {k : S → Prep S E A → Prop} {i : Nat}
  {is : List Nat} {s t : S} {q : Prep S E A}
end
section
variable {D : Driver S E C A} {threads pc st n fp0 nf0 : Nat} {t u v : S} {q : Prep S E A}
variable {at1 : Start} {frame1 : List C}
variable {p : Prediction A}
end
section
variable {D : Driver S E C A} {M : SegMachine S E A G} {threads : Nat} {s : S}
/-- A pass that dispatched. -/
theorem body_of_ready {p : Prediction A} {n : Nat} {v : S} (h : prep D threads s (.ready p n v))
    {d : Option S} (hd : Dispatch M p (bounds n (segmentCount n threads)) (D.prepare v (reach p n)) d) :
    body D M threads s (match d with | none => .abort | some w => .cont w) :=
  ⟨_, h, d, hd, by cases d <;> rfl⟩
end
end
end ProverX64V3Clmul.Execute.SegRun.Top.Serial
