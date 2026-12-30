module

public import ProverAsm.Model.Segments.SizesBy
public import ProverAsm.Model.Segments.E3Facts
public import ProverAsm.Model.Execute.GPow
public import ProverAsm.Model.Execute.Plan
import ProverAsm.Heavy

/-!
# What `walk::<Mem>` needs of its model state (x86-64)

- `WalkIn stop x`: a `Stop::At` names one of the run's streams, and the run's lists are within its steps;
- `WalkIn.at_mark`: a stop at the stream of a mark, from the plan's bounds; `streams_reaches`: a serial piece keeps the number of streams.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open ProverAsm.Model.Execute (Plan PlanWF Stop WalkState interpMark)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (SizesBy Reaches execInterp reaches_entries)

@[expose] public section

/-- **What the walk needs of its model state besides `WalkMemPre`**: a `Stop::At` names one of the run's streams (else `walk`'s
bounds check of `streams[stream]` panics, where the model reads no stream), and the run's lists are within its steps (else a `Vec`'s growth
overflows its capacity, a panic too). -/
structure WalkIn (stop : Stop) (x : WalkState GPow) : Prop where
  stopIn : ∀ p q n, stop = .at p q n → q < x.2.1.streams.size
  sizes : SizesBy x

end

public section

variable {plan : Plan} {x y : WalkState GPow}

/-- **`Stop::First`** names no stream. -/
theorem WalkIn.first (hx : SizesBy x) : WalkIn .first x := ⟨nofun, hx⟩

/-- **`Stop::At` with the stream of a mark.** -/
theorem WalkIn.at_mark {pc pc' q n : Nat} (hwf : PlanWF plan) (hs : plan.streams.size ≤ x.2.1.streams.size)
    (hm : interpMark plan pc = some q) (hx : SizesBy x) : WalkIn (.at pc' q n) x where
  stopIn _ _ _ e := by
    cases e
    obtain ⟨l, hl, hq⟩ := Option.bind_eq_some_iff.mp hm
    exact Nat.lt_of_lt_of_le ((hwf.streams _ l hl).2 _ hq) hs
  sizes := hx

/-- **A serial piece keeps the number of streams.** -/
theorem streams_reaches (h : Reaches (execInterp plan) x y) : y.2.1.streams.size = x.2.1.streams.size := by
  simpa only [ProverAsm.Model.Execute.Run.entries, Array.size_map] using congrArg Array.size (reaches_entries h)

end

#guard_axioms WalkIn.at_mark

end ProverX64V3Clmul.Execute.WalkMem
