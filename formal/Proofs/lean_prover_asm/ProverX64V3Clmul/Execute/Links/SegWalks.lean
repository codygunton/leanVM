module

public import ProverX64V3Clmul.Execute.Links.SegStates
import ProverAsm.Heavy

/-!
# `Segment::link` (x86-64): the walks around the pushes

The entry's, the second half's `used`, the exit's and each half's walks have the leaves
`Links.SegStates` expects, decided in the kernel by running them.
-/

namespace ProverX64V3Clmul.Execute.Links

open NativeRustcX64 NativeRustcX64.Sym

public section

set_option Elab.async false

theorem halfA_walks : HalfWalks SegmentLink.code (jumpTable SegmentLink.code) halfA := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem halfB_walks : HalfWalks SegmentLink.code (jumpTable SegmentLink.code) halfB := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem ent_walk : chk (run SegmentLink.code (jumpTable SegmentLink.code) segCuts2 0 (entS 272))
    entE = true := by decide +kernel

theorem used_walk : chk (run SegmentLink.code (jumpTable SegmentLink.code) segCuts2 132
    (bodyS 272 [] [])) usedE = true := by decide +kernel

theorem fail_walk : chk (run SegmentLink.code (jumpTable SegmentLink.code) segCuts2 276
    (bodyS 272 [] [])) failE = true := by decide +kernel

theorem exit_walk : chk (run SegmentLink.code (jumpTable SegmentLink.code) segCuts2 252
    (exitS 272)) exitE = true := by decide +kernel

#guard_axioms halfA_walks

end

end ProverX64V3Clmul.Execute.Links
