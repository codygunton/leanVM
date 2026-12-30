module

public import ProverX64V3Clmul.KeccakGkr.RowsSums.PairIn12
import all ProverX64V3Clmul.KeccakGkr.RowsSums.Ctl12
import all ProverX64V3Clmul.KeccakGkr.RowsSums.Pair12

/-!
# `Closure12`: the names at the start of a pair's code and of a single row's

`look_nil`: at the code's start the ghosts are the names' own.
-/

namespace ProverX64V3Clmul.KeccakGkr.RowsSums.C12

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift)
open ProverX64V3Clmul.KeccakGkr.OpenRowsAndSumsClosure12 (code)

public section

variable [Host] {x : Cx} {A : OpenAddrs} {I : OpenIn} {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop} {t p : Nat}

omit [Host] in
/-- At the code's start the ghosts are the names' own. -/
theorem look_nil {g : Nat → BitVec 64} : ∀ j l, look [] j = some l → g j = den (limbN (elG g)) l := fun j l hj ↦ by
  unfold look at hj
  split at hj
  · rename_i hc
    cases hj
    rw [den_v]
    show _ = limbN (elG g) (j - 100) ^^^ 0#64
    rw [BitVec.xor_zero, limbN_in g (by omega)]
    exact congrArg g (by omega)
  · cases hj

end

end ProverX64V3Clmul.KeccakGkr.RowsSums.C12
