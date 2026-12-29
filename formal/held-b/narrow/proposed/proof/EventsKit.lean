import ProverX64V3Clmul.Execute.Wave0.Execution
import ProverX64V3Clmul.Execute.ExecOnce.RowsHeld

/-!
# `EventsAt` is `rowsHeld`'s `Held` (a check of the Wave 0 draft, x86-64)

`executionSeed` asks for `HeldLaws` whose `Held` is `EventsAt`. This is a check against a byte copy of the draft, not a
part of the proof.
-/

namespace Wave0.EventsKit

open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.WalkMem

/-- **`rowsHeld` holds the target's graph.** -/
theorem held_events : rowsHeld.Held = Wave0.Execution.EventsAt := rfl

#guard_axioms held_events

end Wave0.EventsKit
