module

public import ProverAsm.Runtime.OpenSite
public import ProverAsm.Heavy
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Transform

/-!
# `transform`'s deep pass: the window from the opening to `drain`'s call, the certificate

Directives 1066 to 1077, with the wake loop (1468 to 1496). Other threads run from 1066 on. The atomic steps are the
`lock incq` of the pool's generation (1067) and the `xchgl` of a worker's parker word. `Open.check` accepts another step
only when it reads and writes what `QuietOpen` allows it. The site holds the pool in RBX and has no slot of its own. R12
is the loop's index.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

@[expose] public section

def dpCert : Open.Cert := ⟨1077, 1479, [.r12], [], [], [(".LAdditiveNttF64Transform_242", 1468),
  (".LAdditiveNttF64Transform_244", 1478), (".LAdditiveNttF64Transform_243", 1474),
  (".LAdditiveNttF64Transform_170", 1075), (".LAdditiveNttF64Transform_294", 1800)]⟩

/-- At the read of worker `t + 1`'s flag (1479). -/
def dpHead : Open.St := Open.cutOf dpCert AdditiveNttF64Transform.code 60 1066 (Open.openSt .rbx [] dpCert)

/-- The callee-saved registers at `drain`'s call. -/
def dpFin : Open.Vals := Open.finalsOf dpCert AdditiveNttF64Transform.code 60 [] dpHead

end

public section

theorem dp_check : Open.check dpCert dpFin AdditiveNttF64Transform.code dpHead 60 1066
    (Open.openSt .rbx [] dpCert) = true := by
  decide +kernel

theorem dp_fixed : dpFin.fixed dpCert = true := by
  decide +kernel

/-- At `drain`'s call RBX is the pool, and RBP is as at the opening. -/
theorem dp_regs : dpFin.regs.lookup .rbx = some (.var 1) ∧ dpFin.regs.lookup .rbp = some (.var 27) := by
  decide +kernel

end

end ProverX64V3Clmul.Ntt.Transform
