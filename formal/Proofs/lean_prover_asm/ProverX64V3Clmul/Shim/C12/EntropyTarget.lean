import ProverAsm.Runtime.X64.Hrk.Entropy
import ProverAsm.Heavy

/-!
# C12.17 (entropy): the corrected text against the landed one

`Deployment.C12.Target.entropyReturnFrame` is C12.17's corrected entropy text: the statement of
`ProverAsm.Runtime.Hrk.entropy_returnsOrFails`, whose conclusion is `EntropyReturnsOrFails`; that theorem proves it
(`entropyReturnFrame_holds`).
-/

namespace Deployment.C12.Target
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk

/-- C12.17 · The text was corrected on 31 December 2026. The old fixed text (`drafts/targets/C12.17Other.lean`,
`entropyReturnFrame`) was too weak to prove: it placed none of the six functions that the run of `hashmap_random_keys`
enters and took no contract of the C library or the kernel, and it left out the end in which no random bytes come.
The corrected text places the six functions, takes the library's and kernel's contracts that main already states
(`HrkLibc`) and a stack of `832 + S0` bytes, and concludes `EntropyReturnsOrFails`: the call returns with the old
frame facts (and, beyond them, `OS_FUNCTIONS` as before or std's table, `OsStep`), or it stops at one of the two named
failure sites (`AtEntropyFailure`). It is weaker in its premises and in admitting the stop; stronger in that the run
itself, not a supplied return, gives the end, and nothing is said of the two result words, as before. -/
def entropyReturnFrame [Host] {rt : Runtime} (R : Retries rt) (S S0 : Nat) (e : BitVec 64) (V : Seen)
    (k kn kd ko ki kc : Nat) : Prop :=
  832 + S0 ≤ S →
  NativeRustcX64.Placed ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code k →
  NativeRustcX64.Placed ProverX64V3Clmul.Isa.ErrorError.code kn →
  NativeRustcX64.Placed ProverX64V3Clmul.Runtime.DeviceInit.code kd →
  NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FileOpenC.code ko →
  NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki →
  NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code kc → HrkLibc R S0 e V →
  EntropyReturnsOrFails rt S

theorem entropyReturnFrame_holds [Host] {rt : Runtime} (R : Retries rt) (S S0 : Nat) (e : BitVec 64) (V : Seen)
    (k kn kd ko ki kc : Nat) : Deployment.C12.Target.entropyReturnFrame R S S0 e V k kn kd ko ki kc :=
  fun hS hp hpn hpd hpo hpi hpc hL => entropy_returnsOrFails hS hp hpn hpd hpo hpi hpc hL

#guard_axioms entropyReturnFrame_holds

end Deployment.C12.Target
