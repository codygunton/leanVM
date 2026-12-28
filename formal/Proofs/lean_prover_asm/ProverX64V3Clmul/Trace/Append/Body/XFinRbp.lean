module

public import ProverX64V3Clmul.Trace.Append.Body.XOpenCert
public import ProverAsm.Heavy

/-!
# RBP at `drain`'s call in the `XOR` window's certificate (x86-64)

The certificate's value of RBP at `drain`'s call (`xfin`) is the opening's RBP (variable `20 + 7`): the window does not change it.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

public section

theorem xfin_rbp : xfin.regs.lookup .rbp = some (.var 27) := by decide +kernel

end

#guard_axioms xfin_rbp

end ProverX64V3Clmul.Trace.Append.Body
