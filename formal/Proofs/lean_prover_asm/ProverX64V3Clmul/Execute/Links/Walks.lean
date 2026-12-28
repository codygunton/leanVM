module

public import ProverX64V3Clmul.Execute.Links.Checks
import ProverAsm.Heavy

/-!
# `Segment::link` and `Mem::link` (x86-64): the four copies' walks

Each copy's walks have the leaves `Links.Checks` expects, decided in the kernel by running them.
-/

namespace ProverX64V3Clmul.Execute.Links

open NativeRustcX64 NativeRustcX64.Sym

public section

set_option Elab.async false

local macro "copy_walks" : tactic => `(tactic| (
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel))

theorem segA_walks : Walks SegmentLink.code (jumpTable SegmentLink.code) segCuts segA := by
  copy_walks

theorem segB_walks : Walks SegmentLink.code (jumpTable SegmentLink.code) segCuts segB := by
  copy_walks

theorem memA_walks : Walks MemLink.code (jumpTable MemLink.code) memCuts memA := by
  copy_walks

theorem memB_walks : Walks MemLink.code (jumpTable MemLink.code) memCuts memB := by
  copy_walks

#guard_axioms segA_walks

end

end ProverX64V3Clmul.Execute.Links
