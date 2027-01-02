module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Launch
import ProverAsm.Heavy

/-!
# The serial passes, the merge and `finish` stop only at a failed allocation (x86-64)

`RunStops.narrow`: so it is where the model's run gives no error and the merge has no capacity overflow (`BareMerge`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Execute.SegRun.Top.Merge (BareMerge)
open ProverX64V3Clmul.Runtime (AllocAbort)

public section

/-- **The call's own stops.** `herr`: the model's run gives no error. -/
theorem RunStops.narrow [Host] {Stp : MachineState → Prop} {c : Ctx} {tls cell : BitVec 64} {off Sd : Nat} (L : CallLib c tls cell off Sd) (hb : BareMerge c) (herr : ∀ e, ¬ c.Run' c.x0 (.error e))
    (hst : ∀ st, AllocAbort st → Stp st) : RunStops Stp c where
  serial hc h := hst _ (h.abort fun ⟨_, he⟩ ↦ herr _ (he.run hc))
  next hs := fun ⟨_, _, _, _, _, _, _, _, _, _, hA, hsi, hls, hob⟩ ↦
    (ran_next L.code L.join.lib L.merge L.drop L.finish hA hsi hls hob hs).mono fun _ h ↦ h.imp_right (·.imp_right fun h ↦ hst _ (h.abort fun h ↦ h hb))

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Serial.RunStops.narrow
