module

public import ProverX64V3Clmul.Execute.SegRun.Top.OnceRuns
public import ProverX64V3Clmul.Execute.SegRun.Top.RunFits
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.MergePlaced
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.ClaimNarrow
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.JoinStopLeast
import ProverX64V3Clmul.Execute.SegRun.Top.Serial.LaunchNarrow
import ProverX64V3Clmul.Execute.WalkMem.HolesOfLib
import ProverAsm.Heavy

/-!
# `segments::run` stops only at a failed allocation (x86-64)

The narrow instance of `KitStops`: where the model's run stays within what the code can do (`RunFits`), the program has few bytes of names and lines and the shared reads have no long one (`FewKit`), the claims, the serial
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

/-- **All stops of the runs of a plan that fits**, with a kit for few reads. `hp`, `hR`: the placed code of the merge's callees and the C library, for `Mem::conflict` and `Mem::spread`. -/
theorem KitStops.narrow [WalkMem.SitesLaw] {rt : Runtime} {off Sc : Nat} {plan : ProverAsm.Model.Execute.Plan} {x0 : WalkState GPow} (hp : Merge.MergePlaced) (hR : LibSpecs rt rt.budget) (hf : RunFits plan x0) (hst : ∀ st, AllocAbort st → Stp st) :
    KitStops FewKit AllocAbort Stp rt off Sc plan x0 := by
  rintro c _ _ _ ⟨hb, hn⟩ rfl rfl rfl L F
  obtain ⟨_, hps⟩ := F.closure
  have hS : c.rt.budget + 1008 ≤ c.S + WalkMem.walkFrame := by
    have h1 := F.claimRoom
    have h2 := F.room
    omega
  exact ⟨Prep.claimRuns_narrow hps F.code F.claimRoom F.table hb.short hn hf.room, .narrow L ⟨hb.short, WalkMem.memConflictBareHole_of_lib hp.mem hR (by omega), WalkMem.memSpreadBareHole_of_lib hp.mem hR hS⟩ (fun _ ↦ hf.noErr _ _) hst⟩

theorem ClaimStops.narrow (hst : ∀ st, AllocAbort st → Stp st) : ClaimStops AllocAbort Stp := ⟨Prep.allocAbort_ok, fun _ h ↦ h, hst⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.KitStops.narrow
