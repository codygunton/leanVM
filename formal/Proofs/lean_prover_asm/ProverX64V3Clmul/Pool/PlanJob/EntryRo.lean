module

public import ProverX64V3Clmul.Execute.ExecOnce.EntryProducers
public import ProverX64V3Clmul.Execute.ExecOnce.MemNew
public import ProverX64V3Clmul.Pool.PlanJob.Site

/-!
# The constants of `Plan::new` and of `GPow::new` at `execute_once`'s entry

- `EoPlanRo.of_statics`: the closure's constants, from the statics (`ExecOnceStatics`);
- `HintRo.of_statics`: `GPow::new`'s, in every memory that agrees with the entry's on `constRegs`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions stackRegion)
open ProverX64V3Clmul.Execute.WalkMem (constRegs)

public section

variable [Host] {c : Call} {objs : List Region}

/-- **The constants of `Plan::new`'s closure at the entry.** -/
theorem _root_.ProverX64V3Clmul.Pool.PlanJob.EoPlanRo.of_statics
    (h : ExecOnceStatics c.σ c.m0.dmem (stackRegion c.m0 (c.S + frameSize)) objs) :
    ProverX64V3Clmul.Pool.PlanJob.EoPlanRo c := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, hd, ha⟩ := planConsts_of_statics (f := c.fr) h
  exact ⟨⟨h1, h2, h3, h4, h5⟩, hd, ha⟩

/-- **`GPow::new`'s constants at the entry**, for memory facts `M` that keep the entry's bytes of `constRegs`. -/
theorem HintRo.of_statics {M : DataMem → Prop}
    (h : ExecOnceStatics c.σ c.m0.dmem (stackRegion c.m0 (c.S + frameSize)) objs)
    (hM : ∀ d, M d → ∀ q, InRegions constRegs q → d.get? q = c.m0.dmem.get? q) : HintRo c M := by
  obtain ⟨h1, h2, h3⟩ := hintConsts_of_statics (f := c.fr) h
  exact ⟨h1, h2, fun d hd ↦ h3 d (hM d hd)⟩

end

end ProverX64V3Clmul.Execute.ExecOnce
