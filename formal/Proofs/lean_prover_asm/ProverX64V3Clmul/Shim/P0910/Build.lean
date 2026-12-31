module

public import ProverX64V3Clmul.Shim.P0910.BuildStatement
import ProverAsm.Heavy

/-!
# P.09 and P.10: the build in one execution of Prove (form B)

`p09`, `p10`: `P09` and `P10` are the statement of `prove_build_each` with the random keys for memory with the path's constant
(`prove_build_each_ends`, `startEnds_masked`). The premises left, the ends that the frozen texts have not and the three
constants whose meaning changed are listed in `P0910/BuildStatement.lean`.
-/

namespace ProverAsm.Wave0.Build

open ProverX64V3Clmul.Execute.ExecOnce (prove_build_each_ends)
open ProverX64V3Clmul.Shim.StartK (startEnds_masked)

public section

/-- `BuildEach`, by `prove_build_each_ends` with `start`'s contract at Prove's call from `startEnds_masked`. -/
theorem buildEach [Host] : BuildEach :=
  fun {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} hmd hl hm hp hcd hpl hks hke L E hlk hxo hT0 B hge h1 h2 h3 I hMx hv hρ hrk hex Rp hparts
      {_} hr h0 ↦
    prove_build_each_ends hmd hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ (startEnds_masked hl B hT0 hrk I.image) hex Rp hparts hr h0

/-- **P.09, form B**: `P09`. -/
theorem p09 [Host] : P09 := buildEach

/-- **P.10, form B**: `P10`. -/
theorem p10 [Host] : P10 := buildEach

end

#guard_axioms buildEach
#guard_axioms p09
#guard_axioms p10

end ProverAsm.Wave0.Build
