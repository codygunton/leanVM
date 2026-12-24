module

public import Bridge.ProverAsm.StatementX64.BinaryX64

/-!
# The loader row's slot requirement (untrusted)

`loaderBounds_slot`: `LoaderBounds` requires the loader slot of EVERY loader-bound symbol, `abort`
included, so an image without one fails it rather than passing vacuously. The negative case: an image
without `abort`'s slot (here the empty file, which `x64LoaderSlot` cannot parse) does not meet
`LoaderBounds`. OWED here: `pltJmp_of_instance`, the direct step from `pltStubSec` at `x64PltStub`
(Kraken's `jmp (.mem rip-relative)` through `gotLabel "_Unwind_Resume"` at `x64LoaderSlot`) and from it
`PltJmp "_Unwind_Resume"` on the host of a `LinkedRuntimeInstance`.
-/

namespace ProverAsm.Statement.X64

open NativeRustcX64 NativeRustcX64.BinaryBridge

public section

/-- `LoaderBounds` gives every loader-bound symbol's slot. -/
theorem loaderBounds_slot {elfBytes : ByteArray} {bias : Nat} {loaded : Label → Nat}
    (h : LoaderBounds elfBytes bias loaded) {l : Label} (hl : l ∈ proverLoaderSyms) :
    (x64LoaderSlot elfBytes l).isSome := by
  obtain ⟨-, s, hs, -⟩ := h.2 l hl
  simp [hs]

end

#guard (x64LoaderSlot ByteArray.empty "abort").isNone

/-- An image without `abort`'s loader slot fails `LoaderBounds`. -/
example : ¬ LoaderBounds ByteArray.empty 0 (fun _ ↦ 0) := fun h ↦ by
  have hs := loaderBounds_slot h (l := "abort") (by simp [proverLoaderSyms, proverImportedStops])
  have h0 : x64LoaderSlot ByteArray.empty "abort" = none := by decide
  simp [h0] at hs

end ProverAsm.Statement.X64
