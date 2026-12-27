module

public import ProverAsm.Runtime.OpenSite
public import ProverAsm.Heavy
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Transform

/-!
# `transform`'s first dispatch: the window from the opening to `drain`'s call, the certificate

Directives 648 to 659, with the wake loop (730 to 757). Other threads run from 648 on. The atomic steps are the
`lock incq` of the pool's generation (649) and the `xchgl` of a worker's parker word (748). `Open.check` accepts another
step only when it reads and writes what `QuietOpen` allows it. The workers' flags and `Once` words may change at any
time. The site holds the pool in R14 and has no slot of its own. R13 is the loop's index.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

@[expose] public section

def poCert : Open.Cert := ⟨659, 740, [.r13], [], [], [(".LAdditiveNttF64Transform_120", 730),
  (".LAdditiveNttF64Transform_122", 739), (".LAdditiveNttF64Transform_121", 735),
  (".LAdditiveNttF64Transform_103", 657), (".LAdditiveNttF64Transform_250", 1513)]⟩

/-- At the read of worker `t + 1`'s flag (740). -/
def poHead : Open.St := Open.cutOf poCert AdditiveNttF64Transform.code 60 648 (Open.openSt .r14 [] poCert)

/-- The callee-saved registers at `drain`'s call. -/
def poFin : Open.Vals := Open.finalsOf poCert AdditiveNttF64Transform.code 60 [] poHead

end

public section

theorem po_check : Open.check poCert poFin AdditiveNttF64Transform.code poHead 60 648 (Open.openSt .r14 [] poCert) =
    true := by
  decide +kernel

theorem po_fixed : poFin.fixed poCert = true := by
  decide +kernel

/-- At `drain`'s call R14 is the pool, RBP and R12 are as at the opening. -/
theorem po_regs : poFin.regs.lookup .r14 = some (.var 1) ∧ poFin.regs.lookup .rbp = some (.var 27) ∧
    poFin.regs.lookup .r12 = some (.var 32) := by
  decide +kernel

end

end ProverX64V3Clmul.Ntt.Transform
