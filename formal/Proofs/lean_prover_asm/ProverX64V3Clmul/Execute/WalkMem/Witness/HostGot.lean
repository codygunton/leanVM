module

public import ProverX64V3Clmul.Execute.WalkMem.Witness.Host

/-!
# The witness host's GOT

`host_got`: the runtime's GOT slots, `LibcWitness.lay`'s, by the kernel; `host_errno`: `__errno_location`'s.
-/

@[expose] public section

namespace ProverX64V3Clmul.Execute.WalkMem.Witness

open NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverX64V3Clmul.Hints ProverX64V3Clmul.Execute

/-- The runtime's GOT slots: the `j`-th of `runtimeSyms` at `gotW + 8 j`. -/
theorem host_got : ∀ l ∈ runtimeSyms,
    gotAddr l = gotW + BitVec.ofNat 64 (8 * runtimeSyms.idxOf l) := by
  have h := (X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).2.2
  have hc : ∀ l ∈ runtimeSyms, (Int64.ofNat ((lay.lookupGot l).getD 0)).toBitVec =
      gotW + BitVec.ofNat 64 (8 * runtimeSyms.idxOf l) := by decide +kernel
  have hs : ∀ l ∈ runtimeSyms, (lay.lookupGot l).isSome = true := by decide +kernel
  intro l hl
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hs l hl)
  unfold gotAddr
  rw [h l a ha]
  have := hc l hl
  rwa [ha, Option.getD_some] at this

/-- `__errno_location`'s GOT slot, after the runtime's 13. -/
theorem host_errno : gotAddr "__errno_location" = BitVec.ofNat 64 0xA068 := by
  have h := (X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).2.2
  have hs : lay.lookupGot "__errno_location" = some 0xA068 := by decide +kernel
  unfold gotAddr
  rw [h _ _ hs]
  rfl

end ProverX64V3Clmul.Execute.WalkMem.Witness

end
