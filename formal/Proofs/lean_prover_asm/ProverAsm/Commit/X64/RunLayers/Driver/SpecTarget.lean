import ProverAsm.Commit.X64.RunLayers.Driver.Spec
import ProverAsm.Heavy

/-!
# C4.03: the corrected text against the landed one

`Deployment.C4.Target.C403` is C4.03's corrected text: the statement of
`ProverAsm.Commit.X64.RunLayers.Driver.run_layers_runs` under its file's opens, so that theorem proves it (`c403`). The text
that was fixed first is `RunLayersSpec` with the precondition of `Statement/Commit/X64.lean` at `eb503720c4`
(`drafts/wave1/C4.03.md`). Its port, word for word, and its derivation from the landed end are at commit 01e853b145.
-/

namespace Deployment.C4.Target
open NativeRustcX64 LeanVM.Parameters
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

/-- **C4.03: `run_layers` meets its contract**, its code, its closures' and `twiddle`'s placed, given the contracts of the C library's memory
functions with `Sm` bytes of stack and `Sm + 1824 ≤ S`. The text was corrected on 31 December 2026.

**The reason.** The text that was fixed first, `RunLayersSpec S` under the frozen `RunLayersPre`, can not be proved: its precondition does not
say that `memcpy`'s GOT slot is off the buffer and the source, that the stack arguments do not wrap around from the return address on, or
that they are apart from the buffer, or that the C library's fixed bytes are in place, and the pinned code calls `memcpy` through that slot
and reads those arguments while it writes the buffer. At commit 01e853b145, where the contracts did not yet ask for the fixed bytes, a
theorem derives the fixed text from the landed end with exactly the first three as hypotheses. It also named no placed code and no
contract of the C library.

**Where it is weaker than the first text.** Its precondition (today's `RunLayersPre`) asks the four clauses more: `memcpy`'s slot (`GotAt`),
the stack arguments not wrapping, the stack arguments apart from the buffer, and the fixed bytes of `rt` (`DataRule`). It has the placed code of `run_layers`, its three closures
and `twiddle`, `MemSpecs rt Sm` and `Sm + 1824 ≤ S` as premises.

**Where it is stronger.** `run_layers` returns (`Spec`): the first text's form (`SpecOrStop`) also allows a run that ends at a stop entry. The post
(`RunLayersPost`) is the first text's. -/
def C403 [Host] : Prop :=
  ∀ {rt : Runtime} {k kO kQ kL kT S : Nat},
    Placed ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers.code k →
    Placed ProverX64V3Clmul.Ntt.RunLayersClosure2.code kO →
    Placed ProverX64V3Clmul.Ntt.RunLayersClosure3.code kQ →
    Placed ProverX64V3Clmul.Ntt.RunLayersClosure4.code kL →
    Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Twiddle.code kT → ∀ {Sm : Nat}, MemSpecs rt Sm →
    Sm + 1824 ≤ S → ∀ a, Spec (Kraken.label! runLayersLabel) (RunLayersPre rt S a) (RunLayersPost S a)

/-- **`run_layers`' contract**, in the row's corrected text. -/
theorem c403 [Host] : Deployment.C4.Target.C403 :=
  fun hp hpO hpQ hpL hpT _ hM hS ↦ ProverAsm.Commit.X64.RunLayers.Driver.run_layers_runs hp hpO hpQ hpL hpT hM hS

#guard_axioms c403

end Deployment.C4.Target
