module

public import ProverX64V3Clmul.Execute.SegRun.Top.OnceRuns
public import ProverX64V3Clmul.Execute.SegRun.Top.RunFits
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.ClaimNarrow
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.JoinStopLeast
import ProverX64V3Clmul.Execute.SegRun.Top.Serial.LaunchNarrow
import ProverAsm.Heavy

/-!
# `segments::run` stops only at a failed allocation (x86-64)

The narrow instance of `KitStops`: where the model's run stays within what the code can do (`RunFits`), the program has no names and the shared reads have no long one (`FewKit`), the claims, the serial
passes, the merge and `finish` stop only at a failed allocation (`AllocAbort`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial
open ProverX64V3Clmul.Runtime (AllocAbort)

public section

variable [Host] {Stp : MachineState → Prop}

/-- **All stops of the runs of a plan that fits**, with a kit for few reads. -/
theorem KitStops.narrow {rt : Runtime} {off Sc : Nat} {plan : ProverAsm.Model.Execute.Plan} {x0 : WalkState GPow} (hf : RunFits plan x0) (hst : ∀ st, AllocAbort st → Stp st) :
    KitStops FewKit AllocAbort Stp rt off Sc plan x0 := by
  rintro c _ _ _ ⟨hb, hn⟩ - rfl rfl L F
  obtain ⟨_, hps⟩ := F.closure
  exact ⟨Prep.claimRuns_narrow hps F.code F.claimRoom F.table hb hn hf.room, .narrow L hb (fun _ ↦ hf.noErr _ _) hst⟩

theorem ClaimStops.narrow (hst : ∀ st, AllocAbort st → Stp st) : ClaimStops AllocAbort Stp := ⟨Prep.allocAbort_ok, fun _ h ↦ h, hst⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.KitStops.narrow
