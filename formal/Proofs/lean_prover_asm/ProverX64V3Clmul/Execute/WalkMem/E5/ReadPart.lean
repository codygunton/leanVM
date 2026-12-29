module

public import ProverX64V3Clmul.Execute.WalkMem.Contract
public import ProverX64V3Clmul.Execute.SegWalk.Agree

/-!
# Part of `Read` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.WalkMem.E5.Read`:
`mem_blocks_pt`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

section
variable {d d' : DataMem} {ma : BitVec 64} {hm : MemHdrs} {x : Mem GPow}

/-- A block of the `Mem`'s page table, pages, links' table or links' `Vec`s is one of its blocks. -/
theorem mem_blocks_pt {r : Region} (hr : r ∈ hm.pt.block 8) : r ∈ hm.blocks x := by
  simp [MemHdrs.blocks, hr]

end

end

end ProverX64V3Clmul.Execute.WalkMem
