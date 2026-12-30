module

public import ProverAsm.Runtime.OpenSite
public import ProverAsm.Heavy
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Transform

/-!
# `transform`'s transpose: the window from the opening to `drain`'s call, the certificate

Directives 335 to 346, with the wake loop (977 to 1006). Other threads run from 335 on. The atomic steps are the
`lock incq` of the pool's generation (336) and the `xchgl` of a worker's parker word. `Open.check` accepts another step
only when it reads and writes what `QuietOpen` allows it. The site holds the pool in RBX and has no slot of its own. R13
is the loop's index, and R12 holds `syscall`'s address.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

@[expose] public section

def tcCert : Open.Cert := ⟨346, 989, [.r13], [], [], [(".LAdditiveNttF64Transform_153", 977),
  (".LAdditiveNttF64Transform_155", 988), (".LAdditiveNttF64Transform_154", 984),
  (".LAdditiveNttF64Transform_56", 344), (".LAdditiveNttF64Transform_284", 1724)]⟩

/-- At the read of worker `t + 1`'s flag (989). -/
def tcHead : Open.St := Open.cutOf tcCert AdditiveNttF64Transform.code 60 335 (Open.openSt .rbx [] tcCert)

/-- The callee-saved registers at `drain`'s call. -/
def tcFin : Open.Vals := Open.finalsOf tcCert AdditiveNttF64Transform.code 60 [] tcHead

end

public section

theorem tc_check : Open.check tcCert tcFin AdditiveNttF64Transform.code tcHead 60 335 (Open.openSt .rbx [] tcCert) =
    true := by
  decide +kernel

theorem tc_fixed : tcFin.fixed tcCert = true := by
  decide +kernel

/-- At `drain`'s call RBX is the pool, and RBP is as at the opening. -/
theorem tc_regs : tcFin.regs.lookup .rbx = some (.var 1) ∧ tcFin.regs.lookup .rbp = some (.var 27) := by
  decide +kernel

end

end ProverX64V3Clmul.Ntt.Transform
