module

public import ProverX64V3Clmul.Runtime.RealRun.Setup
public import ProverAsm.Runtime.X64.Topology.All

/-!
# `SetupCode` from the check `setupCodeB`

Apart from `Setup.lean`, so that the real-run program does not import the setup's proofs.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Topo ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime

public section

/-- **`SetupCode` from its check.** -/
theorem setupCode_of [Host] (h : setupCodeB = true) : SetupCode := by
  have h' := placedAll_of h
  refine { init := ?_, closure := ?_, core := ?_, mount := { find := ?_, openC := ?_, intr := ?_, reserve := ?_, grow := ?_, utf8 := ?_, trim := ?_, memchr := ?_, split := ?_, strip := ?_, starts := ?_, next := ?_, eq := ?_, asPath := ?_, parse := ?_, toVec := ?_ }, format := { inner := ?_, write := ?_, writeStr := ?_, reserve := ?_, grow := ?_, pad := ?_, padIntegral := ?_, writePrefix := ?_, strVerifier := ?_, strCore := ?_, string := ?_, usize := ?_, u32 := ?_ }, alloc := ?_, once := ?_, keys := ?_, error := ?_, device := ?_, fromVec := ?_, cstrNew := ?_, cstrOpen := ?_, cstrStat := ?_, statx := ?_, metadata := ?_, kind := ?_, fsExists := ?_, capacity := ?_, probeRef := ?_, probeFile := ?_, toEnd := ?_, fileRead := ?_, readInner := ?_, quota := ?_, mount0 := ?_, mount1 := ?_, nextBack := ?_, boundary := ?_, pop := ?_, trim := ?_, hashOne := ?_, hashWrite := ?_, rehash := ?_, reserveUsize := ?_, growUsize := ?_ }
  all_goals exact h' _ (by simp [setupCodes])

end

end ProverX64V3Clmul.Runtime.RealRun
