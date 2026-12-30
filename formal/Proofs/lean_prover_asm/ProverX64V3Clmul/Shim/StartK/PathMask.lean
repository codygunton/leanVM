module

public import ProverX64V3Clmul.Shim.StartK.Contract
public import ProverAsm.Runtime.X64.Hrk.Contract
import ProverAsm.Runtime.Ranges
import ProverAsm.Heavy

/-!
# The path's constant across `start`'s own writes

`hashmap_random_keys` tests its path `/dev/urandom` with the 16 bytes at `.LCPI1124_0` (`PathMaskAt`). They are among
what it only reads (`hrkReads`).

- `PathMaskAt.of_agree`: the value in memory that agrees on `hrkReads`;
- `PathMaskAt.of_static`: the value in memory that differs from a call of `start` only where `start` can write: `StaticsPre`
  keeps the constant off the statics memory, the slot, the output's struct, the runtime's memory and the stack.

`StartPreK` says only that the bytes are data memory. The value at `start`'s entry comes from the loaded file (`PathMaskLoaded`).
-/

namespace ProverX64V3Clmul.Shim.StartK

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk

public section

/-- The path's constant is among what `hashmap_random_keys` only reads. -/
theorem pathMask_reads [Kraken.Labels] : ((Kraken.label! ".LCPI1124_0").toBitVec, 16) ∈ hrkReads := by
  simp [hrkReads, hrkImageReads]

/-- **The value in memory that agrees on what `hashmap_random_keys` only reads.** -/
theorem _root_.ProverAsm.Runtime.Hrk.PathMaskAt.of_agree [Kraken.Labels] {d d' : DataMem} (h : PathMaskAt d)
    (e : AgreeOn d d' hrkReads) : PathMaskAt d' :=
  bytesAt_congr h fun i hi ↦ e _ pathMask_reads i hi

/-- **The value in memory that changed only where a call of `start` can write**: the runtime's memory, the stack, the
statics memory `SM`, the slot, the output's struct, and what was not data memory. -/
theorem _root_.ProverAsm.Runtime.Hrk.PathMaskAt.of_static [Host] {SM : BitVec 64 → Prop} {tb : BitVec 64} {σ : RtState}
    {m : MachineData} {S : Nat} {d : DataMem} (h : PathMaskAt m.dmem) (hp : StaticsPre SM tb σ m S)
    (hs : SameOutside m.dmem d fun p ↦ σ.own p ∨ scratchRet m S p ∨
      (SM p ∨ InRange (reg m .rdi) 296 p ∨ InRange (reg m .rdx) 32 p) ∨ (m.dmem.get? p).isNone) : PathMaskAt d := by
  obtain ⟨⟨-, -, -, -, -, -, ⟨-, -, -, -, -, -, hreg, -, -, -, -, -, hmap, -⟩, -⟩, -, hoff⟩ := hp
  refine bytesAt_congr h fun i hi ↦ hs _ ?_
  obtain ⟨h1, h2⟩ := (hreg _ (List.mem_append_right _ pathMask_reads)).2 i hi
  obtain ⟨h3, h4, h5⟩ := hoff _ ⟨_, pathMask_reads, ProverAsm.Runtime.inRange_add hi⟩
  rintro (hx | hx | (hx | hx | hx) | hx)
  · exact h2 hx
  · exact h1 hx
  · exact h3 hx
  · exact h4 hx
  · exact h5 hx
  · have := hmap i hi
    rw [Option.isNone_iff_eq_none.mp hx] at this
    cases this

end

#guard_axioms ProverAsm.Runtime.Hrk.PathMaskAt.of_agree
#guard_axioms ProverAsm.Runtime.Hrk.PathMaskAt.of_static

end ProverX64V3Clmul.Shim.StartK
