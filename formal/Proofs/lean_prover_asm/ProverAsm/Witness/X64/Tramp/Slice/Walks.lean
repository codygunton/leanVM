module

public import ProverAsm.Witness.X64.Transpose.SrcTable
public meta import ProverAsm.Witness.X64.Transpose.SrcTable
public import ProverAsm.Witness.X64.Tramp.Interfaces
public meta import ProverAsm.Witness.X64.Tramp.Interfaces
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# The walks of the slice's transpose

`block`'s first loop in `run`'s trampoline (`SliceSpec`) gathers the 64 rows of a lane and word
into the frame's bytes `[256, 768)` and transposes them there, `transpose64` inlined. Its setting
(`runT`): the trampoline's code, its frame of 1312 bytes, its constants `runTables`.

The executor's runs of the transpose between its cuts, each from the stage template `stageS runT`,
checked by the kernel (`sym_walk`):

- `s0` (`161 → 257`): `transpose4` from the rows at `256` into the 16 spilled registers at `768`,
  and the swap loop for `j = 8`, unrolled;
- `s1`, `s2`, `s3` (`257 → 287 → 318 → 346`): the swap loops for `j = 4, 2, 1`;
- `s4` (`346 → 484`): the `vpshufb` fix and `transpose4`, the transposed rows back at `256`.

The checks of the leaves are here, where the leaves are defined, by the kernel: each is the next
stage's start (`s0_next`, ...), keeps the loops' registers (`s0_keeps`, ...), each bit of its frame
words has one source bit (the source tables `s0Src`, ..., `src_table`), and the composed sources are the transpose
(`transpose_ok`).
-/

namespace ProverAsm.Witness.X64.Tramp.Slice

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Witness.X64.Transpose

@[expose] public section

/-- **The slice's transpose's setting.** -/
def runT : Setting where
  code := runCode
  frameSize := frameBytes
  tables := runTables

end

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

public section

sym_walk s0 := run runT.code (jumpTable runT.code) [257] 161 (stageS runT)

sym_walk s1 := run runT.code (jumpTable runT.code) [287] 257 (stageS runT)

sym_walk s2 := run runT.code (jumpTable runT.code) [318] 287 (stageS runT)

sym_walk s3 := run runT.code (jumpTable runT.code) [346] 318 (stageS runT)

sym_walk s4 := run runT.code (jumpTable runT.code) [484] 346 (stageS runT)

src_table s0Src := s0.S0, 768, 0, 256, 8

src_table s1Src := s1.S0, 768, 0, 768, 8

src_table s2Src := s2.S0, 768, 0, 768, 8

src_table s3Src := s3.S0, 768, 0, 768, 8

src_table s4Src := s4.S0, 256, 0, 768, 8

end

@[expose] public section

/-- The registers the trampoline's loops keep across the transpose. -/
def keptRegs : List Reg64 := [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r13, .r14]

/-- **The composed source** of bit `c` of word `z` at `256` at the end: a word at `256` and a bit
at the start. -/
def chainSrc (z c : Nat) : Nat × Nat :=
  let p := tabW s4Src z c
  let p := tabW s3Src p.1 p.2
  let p := tabW s2Src p.1 p.2
  let p := tabW s1Src p.1 p.2
  tabW s0Src p.1 p.2

/-- The composed sources are the transpose. -/
def TransposeOk : Bool :=
  (List.range 64).all fun z ↦ (List.range 64).all fun c ↦ chainSrc z c == (c, z)

end

public theorem s0_next : NextOk runT s0.S0 [] [] 768 1280 = true := by decide +kernel
public theorem s1_next : NextOk runT s1.S0 [] [] 768 1280 = true := by decide +kernel
public theorem s2_next : NextOk runT s2.S0 [] [] 768 1280 = true := by decide +kernel
public theorem s3_next : NextOk runT s3.S0 [] [] 768 1280 = true := by decide +kernel
public theorem s4_next : NextOk runT s4.S0 [] [] 160 1280 = true := by decide +kernel

public theorem s0_keeps : Keeps s0.S0 keptRegs = true ∧
    s0.S0.reg .r9 = some (.bin .add .W64 (.reg .r9) (.lit 1)) := by decide +kernel
public theorem s1_keeps : Keeps s1.S0 (.r9 :: keptRegs) = true := by decide +kernel
public theorem s2_keeps : Keeps s2.S0 (.r9 :: keptRegs) = true := by decide +kernel
public theorem s3_keeps : Keeps s3.S0 (.r9 :: keptRegs) = true := by decide +kernel
public theorem s4_keeps : Keeps s4.S0 (.r9 :: keptRegs) = true := by decide +kernel

public theorem transpose_ok : TransposeOk = true := by decide +kernel

end ProverAsm.Witness.X64.Tramp.Slice
