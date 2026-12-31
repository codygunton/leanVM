import ProverAsm.Commit.X64.TwiddleCorrect
import ProverAsm.Heavy

/-!
# C4.02's target against `twiddle_correct`

`Deployment.C4.Target.C402` is the statement of `ProverAsm.Commit.X64.twiddle_correct`, under its file's opens, so that
theorem proves it (`c402`). No text was fixed in advance for this row.
-/

namespace Deployment.C4.Target
open NativeRustcX64 ProverX64V3Clmul.Ntt.AdditiveNttF64Twiddle
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

/-- C4.02 — `AdditiveNttF64::twiddle`. The text was not fixed in advance: it repeats the landed statement.
Row: "Both twiddle size ranges and radix-8, radix-4 and single layers agree with the reference on each lane."
Not covered: the statement is `twiddle`'s contract for both size ranges; it says nothing of the radix-8, radix-4 and
single layers. -/
def C402 [Host] : Prop := ∀ {k : Nat}, Placed code k → TwiddleSpec

/-- **`twiddle`'s contract**, in the row's target. -/
theorem c402 [Host] : Deployment.C4.Target.C402 := ProverAsm.Commit.X64.twiddle_correct

#guard_axioms C402
#guard_axioms c402

end Deployment.C4.Target
