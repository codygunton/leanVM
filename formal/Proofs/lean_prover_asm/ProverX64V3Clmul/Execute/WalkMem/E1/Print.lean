module

public import ProverX64V3Clmul.Execute.WalkMem.Handler
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `Print` handler (x86-64): `HintOk`

`RHint::Print` (`.LBB484_83`, tag `15`) is never run: the plan has no print hint (`PlanWF`'s
`Plan.NoPrint`, which `Compiled.Good.planNew_noPrint` gives from the statement's input), so a
handler's entry in `HintPre` is never one of `Print`'s (`HintPre.noPrint`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E1.Print

open ProverAsm.Runtime
open ProverAsm.Model.Execute (RHint)

/-- **`Print`'s handler** (`RHint`'s tag `15`): no entry meets `HintPre`. -/
public theorem hintOk_print [Host] {K : MemWalkKit} {rt : Runtime} {S : Nat} :
    HintOk K rt S 15 := by
  intro k hpl c s L i n hp sp h sid m hK hrt hS ht H
  cases h <;> simp [hintTag] at ht
  exact absurd H.noPrint (by simp [RHint.isPrint])

#guard_axioms hintOk_print

end ProverX64V3Clmul.Execute.WalkMem.E1.Print
