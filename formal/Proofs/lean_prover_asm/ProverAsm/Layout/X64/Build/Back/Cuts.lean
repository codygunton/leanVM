module

public import ProverAsm.Layout.X64.Build.S3.PadCuts
public import ProverAsm.Layout.X64.Build.Disp.Later

/-!
# The build's back part, 2126 to 2656 (x86-64): its cuts

`c2126`: after the tables' fills (`.LBB325_342`). The memory's columns (D4, small or by blocks), the bytecode
counters'
(D5), the frees and the moves of the result (S6).
-/

namespace ProverAsm.Layout.X64.Build.Back

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.D2 ProverAsm.Layout.X64.Build.S3
    ProverAsm.Layout.X64.Build.Disp

@[expose] public section

/-- The frame slots that the back part reads: the output words' `Vec`s, the windows, `IN_TASK`, `log_inv_rate`, the
execution, the program, `q`, the memory's
length, the trace, the caller's word, the `Layout` (26 words), the input words' `Vec`s, `q`'s length, the allocation's
bound, `g_powers`' `Vec`, the
`Blocks`' length, the program's log, the result, the rows' log, the memory's log, `cycles`. -/
def liveB : List Nat :=
  [80, 88, 136, 144, 200, 232, 456, 464, 472, 480, 904, 912, 928, 1272, 1280, 1288, 1344, 1704, 1824, 2144, 2152, 2160]
      ++
    (List.range 26).map fun i ↦ 488 + 8 * i

/-- The frame's words of the back part. -/
def wBack : List Write := c1856.words.filter fun w ↦ w.r == 0 && liveB.contains w.off

/-- A cut of the back part: S3's regions, its words of the read-only regions, the frame's words `wBack`, `IN_TASK`,
more
words. -/
def cutK (i : Nat) (regs : List (Reg64 × Sym)) (inTask : Nat) (more : List Write := []) (ret : Nat := 0) : Cut2 :=
  let C := laterC c1856 i ((.rsp, .ptr 0 8) :: regs) ret
  { C with words := C.words ++ (wBack ++ (⟨4, 0, 1, .lit inTask⟩ :: more)) }

/-- **After the tables' fills** (2126). -/
def c2126 : Cut2 := cutK 2126 [(.r12, .ptr rD 0)] 0

end

end ProverAsm.Layout.X64.Build.Back
