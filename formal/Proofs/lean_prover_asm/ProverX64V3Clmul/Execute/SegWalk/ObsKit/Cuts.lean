module

public import Elf.X64.Sym.Cfg.Got

/-!
# A bit or limb hint's path to its loop (x86-64): the entry's words

The words every handler's entry cut states (`ObsKit.EntryShape`): the regions (`rsH`: the frame,
the segment, the hint), the loop's locals (`frameWords`), the segment's words the observe reads
(`segWords`), the hint's fields (`hintWords`: the `i`-th field ghost `60 + i`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.ObsKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The frame (ghost 17), the segment (ghost 20) and the hint's `n` bytes (ghost 50). -/
def rsH (n : Nat) : List (Nat × Nat) := [(17, 2808), (20, 272), (50, n)]

/-- The loop's locals: the segment (`0(%rsp)`), the hint (`32`), `fp` (`64`), the program (`128`,
`88`) and the pc (`136`, `12`). -/
def frameWords : List Write :=
  [⟨0, 8, 8, .ptr 1 0⟩, ⟨0, 40, 8, .var 50⟩, ⟨0, 72, 8, .var 55⟩, ⟨0, 136, 8, .var 56⟩,
    ⟨0, 144, 4, .var 57⟩, ⟨0, 96, 8, .var 56⟩, ⟨0, 20, 4, .var 57⟩]

/-- The segment's words the observe reads: the own ranges, the page table, the next segment's
first frame. -/
def segWords : List Write :=
  [⟨1, 224, 4, .var 40⟩, ⟨1, 228, 4, .var 41⟩, ⟨1, 232, 4, .var 42⟩, ⟨1, 236, 4, .var 43⟩,
    ⟨1, 72, 8, .var 45⟩, ⟨1, 80, 8, .var 46⟩, ⟨1, 240, 4, .var 58⟩, ⟨1, 244, 4, .var 59⟩]

/-- The hint's fields `fs` (`(offset, bytes, value)`), the `i`-th ghost `60 + i`. -/
def hintWords (fs : List (Nat × Nat × Nat)) : List Write :=
  (List.range fs.length).map fun i ↦ ⟨2, (fs.getD i (0, 0, 0)).1, (fs.getD i (0, 0, 0)).2.1, .var (60 + i)⟩

end

end ProverX64V3Clmul.Execute.SegWalk.ObsKit
