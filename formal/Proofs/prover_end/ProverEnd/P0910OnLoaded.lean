module

public import ProverEnd.P0910OnLoadedStatement
import ProverEnd.BuildOnLoaded
import ProverAsm.Heavy

/-!
# P.09 and P.10 in a process that loaded a checked file (form B)

`p09OnLoaded`, `p10OnLoaded`: `P09OnLoaded` and `P10OnLoaded` are the statement of `prove_build_on_loaded_masked`. The premises left, the ends that
the frozen texts have not and the three constants whose meaning changed are listed in `P0910OnLoadedStatement.lean`.
-/

namespace ProverAsm.Wave0.Build

-- a witness in the imports has a concrete `Host`; these theorems are for every host and for every layout
set_option linter.concreteInstances false

public section

/-- `BuildOnLoaded`, by `prove_build_on_loaded_masked`. -/
theorem buildOnLoaded : BuildOnLoaded := fun hX hok ↦ ProverEnd.prove_build_on_loaded_masked hX hok

/-- **P.09, form B, in a process that loaded a checked file**: `P09OnLoaded`. -/
theorem p09OnLoaded : P09OnLoaded := buildOnLoaded

/-- **P.10, form B, in a process that loaded a checked file**: `P10OnLoaded`. -/
theorem p10OnLoaded : P10OnLoaded := buildOnLoaded

end

#guard_axioms buildOnLoaded
#guard_axioms p09OnLoaded
#guard_axioms p10OnLoaded

end ProverAsm.Wave0.Build
