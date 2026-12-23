module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.Inv
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Print` handler (x86-64): `HintOk`

`RHint::Print` (`.LBB520_77`, tag `15`) is never run: the plan has no print hint
(`SegWalkPre.noPrint`, which `Compiled.Good.planNew_noPrint` gives from the statement's input), so
a handler's entry in `HintPre` is never one of `Print`'s (`HintPre.noPrint`), as walk::<Mem>'s
`E1.Print.hintOk_print`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Print

open ProverAsm.Runtime
open ProverAsm.Model.Execute (RHint)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.SegWalk.Loop
open ProverX64V3Clmul.Execute.WalkMem (hintTag)

/-- **`Print`'s handler** (`RHint`'s tag `15`): no entry meets `HintPre`. -/
public theorem hintOk_print [Host] {K : WalkKit GPow} {LK : LoopKit} {rt : Runtime} {S : Nat} :
    Loop.HintOk K LK rt S 15 := by
  intro k hpl c s i n hp sp h sid m hc ht H
  cases h <;> simp [hintTag] at ht
  exact absurd H.noPrint (by simp [RHint.isPrint])

#guard_axioms hintOk_print

end ProverX64V3Clmul.Execute.SegWalk.Print
