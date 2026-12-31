module

public import ProverAsm.Contract.Prove.ImageListsAll
public import ProverAsm.Runtime.X64.Hrk.Contract
import ProverAsm.Heavy

/-!
# Prove's image has the 16 bytes at `.LCPI1124_0`

The hand-written part of the image (`setupImage`) names the object without its bytes. The part that is written from the pinned assembly (`runAllObjects`) has them.
So `FileAt proveImageAll`, which the entry's `CallImage` has as its clause `file`, gives `PathMaskAt`.
-/

namespace ProverX64V3Clmul.Shim.StartK

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Contract.Prove.EntryImage

public section

theorem pathMask_table : (".LCPI1124_0", pathMask) ∈ proveImageAll.tables := by decide +kernel

/-- **The image in memory has the constant's bytes.** -/
theorem pathMask_of_image [Kraken.Labels] {d : DataMem} (h : FileAt proveImageAll d) : PathMaskAt d := (h.table _ pathMask_table).1

end

#guard_axioms pathMask_of_image

end ProverX64V3Clmul.Shim.StartK
