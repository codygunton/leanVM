module

import ProverAsm.Heavy
public import ProverX64V3Clmul.Shim.Start.Kit
public import ProverX64V3Clmul.Shim.StartK.Contract
public import ProverAsm.Runtime.Hole

/-!
# What `start`'s walk keeps beside `SBase`

`SBase` does not say that the hole is left alone, nor that the statics are as at the entry. `SExtra c d` says both: `HoleKept c.m0 d` and `staticsIn c.m0.dmem` unchanged. It holds at the entry (`SExtra.entry`) and is kept by every leaf that changes only frame, `res` or output bytes that were data memory and are none of the statics (`SExtra.step`). It stops holding for `TABLES` at `Program::new`'s call, which may build it; from there `TabRet` (`Tables.lean`) says what is left.

Open: the walk through phases A to H that carries `SExtra`, and the callees' frames for it.
-/

namespace ProverX64V3Clmul.Shim.StartK

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Model.End
open ProverX64V3Clmul.Shim.Start (SC SBase LiveFrom)
open ProverAsm.Statement.TranscriptTier (InRegions)

@[expose] public section

variable [Kraken.Labels]

/-- The hole as at the entry, and the statics as at the entry. -/
def SExtra (c : SC) (d : MachineData) : Prop :=
  HoleKept c.m0 d ∧ AgreeOn c.m0.dmem d.dmem (staticsIn c.m0.dmem)

theorem SExtra.entry (c : SC) : SExtra c c.m0 := ⟨HoleKept.refl _, fun _ _ _ _ ↦ rfl⟩

/-- A leaf's step: the leaf changes only bytes of `W`, which are data memory, none of the statics (the frame, `res`, the output's words: `StartK.StartStatics` keeps the statics
apart from the stack and `[(res, 296), (outp, 32)]`). This is `leaf_base`'s `hsame` plus `writable_lim`'s `Held` and the statics' apartness. Phase A's leaves
(17 edges) and the return's leaf are all of this kind. -/
theorem SExtra.step {c : SC} {d d1 : MachineData} {W : BitVec 64 → Prop} (hx : SExtra c d)
    (hsame : ∀ a, ¬ W a → d1.dmem.get? a = d.dmem.get? a) (hmap : ∀ a, W a → (d.dmem.get? a).isSome)
    (hst : ∀ a, W a → ¬ InRegions (staticsIn c.m0.dmem) a) : SExtra c d1 := by
  refine ⟨hx.1.trans (HoleKept.of_sameOutside hsame hmap), fun r hr i hi ↦ ?_⟩
  have hn : ¬ W (r.1 + BitVec.ofNat 64 i) := fun hw ↦ hst _ hw ⟨r, hr, Start.inRange_ofs r.1 hi⟩
  rw [hsame _ hn]
  exact hx.2 r hr i hi

end

end ProverX64V3Clmul.Shim.StartK

#guard_axioms ProverX64V3Clmul.Shim.StartK.SExtra.entry
#guard_axioms ProverX64V3Clmul.Shim.StartK.SExtra.step
