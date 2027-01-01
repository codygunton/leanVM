module

public import ProverX64V3Clmul.Shim.P0910.BuildStatement
import ProverAsm.Heavy

/-!
# P.09 and P.10: the build in one execution of Prove (form B)

`p09`, `p10`: `P09` and `P10` are the statement of `prove_build_on`. The premises left, the ends that the frozen texts have not and the three
constants whose meaning changed are listed in `P0910/BuildStatement.lean`.
-/

namespace ProverAsm.Wave0.Build

open ProverX64V3Clmul.Execute.ExecOnce (prove_build_on)

public section

/-- `BuildEach`, by `prove_build_on`.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). -/
theorem buildEach [Host] : BuildEach :=
  fun {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} hmd hl hm hp hcd hpl hks hke L E hlk hxo hT0 B hge h1 h2 h3 _ I hMx hv hρ hex Rp hparts
      {_} hr h0 {_ _} hL hmask ↦
    prove_build_on hmd hl hm hp hcd hpl hks hke L E hlk hxo hT0 B hge h1 h2 h3 I hMx hv hρ hex Rp hparts hr h0 hL hmask

/-- **P.09, form B**: `P09`.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). -/
theorem p09 [Host] : P09 := buildEach

/-- **P.10, form B**: `P10`.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). -/
theorem p10 [Host] : P10 := buildEach

end

#guard_axioms buildEach
#guard_axioms p09
#guard_axioms p10

end ProverAsm.Wave0.Build
