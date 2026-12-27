module

public import ProverAsm.Runtime.OpenSite
public import ProverAsm.Heavy
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Transform

/-!
# `transform`'s `hand_over`: the window from the opening to `drain`'s call, the certificate

Directives 1275 to 1286, with the wake loop (1438 to 1468). Other threads run from 1275 on. The atomic steps are the
`lock incq` of the pool's generation (1276) and the `xchgl` of a worker's parker word. `Open.check` accepts another step
only when it reads and writes what `QuietOpen` allows it. The site holds the pool in RBX and has no slot of its own. R15
is the loop's index, and R13 holds `syscall`'s address.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

@[expose] public section

def haCert : Open.Cert := ⟨1286, 1450, [.r15], [], [], [(".LAdditiveNttF64Transform_236", 1438),
  (".LAdditiveNttF64Transform_238", 1449), (".LAdditiveNttF64Transform_237", 1445),
  (".LAdditiveNttF64Transform_208", 1284), (".LAdditiveNttF64Transform_274", 1646)]⟩

/-- At the read of worker `t + 1`'s flag (1450). -/
def haHead : Open.St := Open.cutOf haCert AdditiveNttF64Transform.code 60 1275 (Open.openSt .rbx [] haCert)

/-- The callee-saved registers at `drain`'s call. -/
def haFin : Open.Vals := Open.finalsOf haCert AdditiveNttF64Transform.code 60 [] haHead

end

public section

theorem ha_check : Open.check haCert haFin AdditiveNttF64Transform.code haHead 60 1275
    (Open.openSt .rbx [] haCert) = true := by
  decide +kernel

theorem ha_fixed : haFin.fixed haCert = true := by
  decide +kernel

/-- At `drain`'s call RBX is the pool, and RBP is as at the opening. -/
theorem ha_regs : haFin.regs.lookup .rbx = some (.var 1) ∧ haFin.regs.lookup .rbp = some (.var 27) := by
  decide +kernel

end

end ProverX64V3Clmul.Ntt.Transform
