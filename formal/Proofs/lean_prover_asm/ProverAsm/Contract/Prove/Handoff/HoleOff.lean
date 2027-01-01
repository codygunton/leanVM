module

public import ProverAsm.Contract.Prove.Handoff.LateReturn
public import ProverAsm.Contract.Prove.HoldSeg
public import ProverAsm.Runtime.X64.HoleOff

/-!
# The prover's runtimes leave the hole unmapped

`prove_execution` runs at the runtime `segRt`, which holds the hole from `cpu::prove`'s entry, and Prove's code after the call at `lentRt`, which holds it from that call.
So `HoleOff`, which the dispatches with slots ask for, holds of both (`holeOff_segRt`, `holeOff_lentRt`).
-/

namespace ProverAsm.Contract.Prove

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Shim

public section

section
variable {rt : Runtime} {H : HoldSet}

/-- A runtime that holds the whole hole. -/
theorem holeOff_hold_hole (h : ∀ q, InHole q → H.F q) : HoleOff (rt.hold H) := by
  rintro _ d ⟨r, rfl, -, hH⟩ q hq
  rw [hH.same q (h q hq)]
  exact hH.hole q (h q hq) hq

/-- To hold more keeps it. -/
theorem _root_.ProverAsm.Runtime.HoleOff.hold (h : HoleOff rt) : HoleOff (rt.hold H) := by
  rintro _ d ⟨r, rfl, hr, -⟩
  exact h r d hr

theorem _root_.ProverAsm.Runtime.HoleOff.watch (h : HoleOff rt) (X : RtState → Prop) : HoleOff (rt.watch X) := fun σ d hi ↦ h σ d hi.1

theorem _root_.ProverAsm.Runtime.HoleOff.track (h : HoleOff rt) (L : List (BitVec 64 × Nat)) : HoleOff (rt.track L) := by
  rintro _ d ⟨r, rfl, hr⟩
  exact h r d hr

end

section
variable [Kraken.Labels] {rt : Runtime}

/-- **`prove_execution`'s runtime.** -/
theorem holeOff_segRt (Z : BitVec 64 → Prop) (σ0 : RtState) (m0 : MachineData) : HoleOff (EntryImage.segRt rt Z σ0 m0) :=
  (holeOff_hold_hole (H := EntryImage.segSet Z σ0 m0) fun _ h ↦ Or.inr h).watch _

/-- **The runtime of Prove's code after the call.** -/
theorem holeOff_lentRt (Sh : Shared) (K P : BitVec 64 → Prop) (N : BitVec 64 × Nat → Prop) (L : List (BitVec 64 × Nat)) (d : DataMem) : HoleOff (lentRt rt Sh K P N L d) :=
  ((holeOff_hold_hole fun _ h ↦ h).watch _).track L

end

#guard_axioms holeOff_segRt
#guard_axioms holeOff_lentRt

end

end ProverAsm.Contract.Prove
