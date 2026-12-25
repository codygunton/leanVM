module

public import ProverAsm.Bus.X64.LayoutTables.EMul.Exit
public import ProverAsm.Bus.X64.LayoutTables.Clmul.Exit
import ProverAsm.Heavy

/-!
# `<E as Mul>::mul`'s contract from the placed code

`emul_spec` takes `clmul`'s contract as a hypothesis. `emul_closed` takes it from `clmul`'s placed code
(`clmul_spec`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.EMul

open NativeRustcX64

public section

/-- **`<verifier::field::E as Mul>::mul` meets its contract**, placed (`k`) with `clmul` (`kM`): 128 bytes of stack
and `clmul`'s 48. -/
theorem emul_closed [Host] {k kM S : Nat} (hp : Placed ProverX64V3Clmul.Verifier.MulMul.code k)
    (hpM : Placed ProverX64V3Clmul.Verifier.FieldClmul.code kM) (hS : 48 + 128 ≤ S) : EMulSpec S :=
  emul_spec hp (Clmul.clmul_spec hpM (Nat.le_refl 48)) hS

end

#guard_axioms emul_closed

end ProverAsm.Bus.X64.LayoutTables.EMul
