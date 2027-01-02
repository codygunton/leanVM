module

public import ProverX64V3Clmul.Shim.P0910.BuildStatement
import ProverAsm.Heavy

/-!
# P.09 and P.10: the build in one execution of Prove

`p09`, `p10`: `P09` and `P10` are the statement of `prove_build_first_on`. `P0910/BuildStatement.lean` lists the premises left and the ends beside the
window and the packet.
-/

namespace ProverAsm.Wave0.Build

open ProverX64V3Clmul.Execute.ExecOnce (prove_build_first_on)

public section

/-- `BuildEach`, by `prove_build_first_on`.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). -/
theorem buildEach [Host] : BuildEach :=
  fun {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} hmd hl hm hp hcd hpl hks hke L E hlk hxo hT0 B hge hA h1 h2 h3 _ I hMx hv hρ hex Rp hparts
      {_} hr hbase h0 {_ _} hL hmask hP ↦
    prove_build_first_on hmd hl hm hp hcd hpl hks hke L E hlk hxo hT0 B hge hA h1 h2 h3 I hMx hv hρ hex Rp hparts hr hbase h0 hL hmask hP

/-- **P.09**: `P09`.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). -/
theorem p09 [Host] : P09 := buildEach

/-- **P.10**: `P10`.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). -/
theorem p10 [Host] : P10 := buildEach

end

#guard_axioms buildEach
#guard_axioms p09
#guard_axioms p10

end ProverAsm.Wave0.Build
