module

public import ProverX64V3Clmul.Execute.SegRun.Top.Pin
public import ProverX64V3Clmul.Execute.SegRun.Top.Rebase
import ProverAsm.Heavy

/-!
# The cuts of a dispatch do not depend on `Ctx.pin` (x86-64)

`Ctx.pin` is a device of the merge's proof. A statement about a call `c` that holds with one `pin` holds with each other one:

- `atRan_pinned`, `atFin_pinned`, `atSite_pinned`, `poolSite_pinned`, `sofar_pinned`: each cut of the frozen endpoints, both ways;
- `Ctx.pinned_pinned`, `Ctx.pinned_pin`: a second `pin` replaces the first, and the call's own `pin` gives the call back;
- `Ctx.rebase_pinned`, `eq_rebase_pinned`: the call after a setup of the pool, and an equality with it.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg)
open ProverX64V3Clmul.Execute.SegRun.Top.Merge (AtRan)
open ProverX64V3Clmul.Hints (GPowHdr)

public section

section
variable [Kraken.Labels] {c c' : Ctx} {f g : BitVec 64 → Prop} {σ1 : RtState} {pn : List Region}

theorem Ctx.pinned_pinned : (c.pinned f).pinned g = c.pinned g := rfl

theorem Ctx.pinned_pin : (c.pinned f).pinned c.pin = c := rfl

theorem Ctx.rebase_pinned : (c.rebase σ1 pn).pinned f = (c.pinned f).rebase σ1 pn := rfl

/-- The call after a setup of the pool has the call's own `pin`. -/
theorem Ctx.rebase_pin : (c.rebase σ1 pn).pin = c.pin := rfl

/-- **An equality with the call after a setup** says the same of the calls without their `pin`, and that the two have the same `pin`. -/
theorem eq_rebase_pinned : c' = c.rebase σ1 pn ↔ c'.pinned f = (c.pinned f).rebase σ1 pn ∧ c'.pin = c.pin :=
  ⟨fun h ↦ by subst h; exact ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ ↦ by
    have h := congrArg (·.pinned c'.pin) h1
    rw [show ((c'.pinned f).pinned c'.pin) = c' from rfl, h2] at h
    exact h⟩

end

variable [Host] {c : Ctx} {f : BitVec 64 → Prop} {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat} {es : List ProverAsm.Model.Trace.Emit}
  {bl own lv : List Region} {σ : RtState} {tb : Option GPowHdr} {st : MachineState} {P : PoolPlace} {l : Nat → BitVec 64 × Nat} {d : DataMem}

theorem sofar_pinned : Sofar (c.pinned f) σ lv tb d ↔ Sofar c σ lv tb d := ⟨.unpin, .pinned⟩

theorem poolSite_pinned : PoolSite (c.pinned f) P σ l tb lv d ↔ PoolSite c P σ l tb lv d := ⟨.unpin, .pinned⟩

/-- **The pool's site** (`AtSite`). -/
theorem atSite_pinned : AtSite (c.pinned f) P σ l tb lv d ↔ AtSite c P σ l tb lv d := ⟨.unpin, .pinned⟩

/-- **The workers' join** (2131). -/
theorem atRan_pinned : AtRan (c.pinned f) s t yp p n es bl own σ tb st ↔ AtRan c s t yp p n es bl own σ tb st :=
  ⟨fun h ↦ AtRan.pinned (c := c.pinned f) (f := c.pin) h, .pinned⟩

/-- **`finish`'s entry** (3625). -/
theorem atFin_pinned : AtFin (c.pinned f) s t yp p n es bl own σ tb st ↔ AtFin c s t yp p n es bl own σ tb st :=
  ⟨.unpin, fun h ↦ AtFin.unpin (c := c.pinned f) (f := c.pin) h⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.eq_rebase_pinned
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.atSite_pinned
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.atRan_pinned
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.atFin_pinned
