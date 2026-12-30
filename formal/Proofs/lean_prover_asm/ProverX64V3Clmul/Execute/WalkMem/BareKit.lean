module

public import ProverX64V3Clmul.Execute.WalkMem.BareAt
public import ProverX64V3Clmul.Execute.WalkMem.Contract
import ProverAsm.Heavy

/-!
# A program without functions and lines (x86-64)

`ExecError::new` prints the name of the function that has the faulting `pc`. `Bare d ma`: the program of the `Mem` at `ma` has no function ranges and no source lines, so an error's
text has no name of the input. `BareKit K`: each plan that the kit `K` reads is of such a program.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- **The program of the `Mem` at `ma`**, whose pointer is at `728`, has none. -/
def Bare (d : DataMem) (ma : BitVec 64) : Prop := ∀ p : BitVec 64, WordAt d (ma + 728#64) 8 p.toNat → BareAt d p

/-- **Each plan that the kit reads** is of a program that has none. -/
def BareKit (K : MemWalkKit) : Prop := ∀ d pl plan prog ph, K.Shared d pl plan prog ph → BareAt d ph.program

end

end ProverX64V3Clmul.Execute.WalkMem
