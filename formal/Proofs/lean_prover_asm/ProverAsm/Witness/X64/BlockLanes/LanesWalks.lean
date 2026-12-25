module

public import ProverAsm.Witness.X64.Transpose.Stage
public meta import ProverAsm.Witness.X64.Transpose.Stage
public import ProverAsm.Witness.X64.Lanes.LoopWalks
public meta import ProverAsm.Witness.X64.Lanes.LoopWalks
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.Closure0Closure1
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.Closure0Closure1
public import ProverAsm.Witness.X64.BlockLanes.LanesWalksDefs
public meta import ProverAsm.Witness.X64.BlockLanes.LanesWalksDefs
public import ProverAsm.Witness.X64.BlockLanes.LanesWalksTabs
public import ProverAsm.Witness.X64.Transpose.Table

/-!
# The walks of `block_lanes_into`'s `lanes` closure

`block`'s closure `lanes` (`witness.rs:241`) with `block_lanes_into`'s `commit` inlined (ingested as
`ProverX64V3Clmul.KeccakGkr.Closure0Closure1`): RDI the lanes' buffer, RSI its length in words, RDX
the segment `mm`, RCX the state. For each lane `l < 25` and word `w < 8` it gathers the 64 rows
`state[64·l + z][w]` into its 672-byte frame (spilled at `128` to `640`), transposes them
(`witness::avx2::transpose64`: the swap loops for `j = 8, 4, 2, 1`, the `vpshufb` fix and
`transpose4`) and stores the 64 transposed words at `lanes[(25·mm + l)·512 + 64·w ..]`, after the
slice's bounds check. The frame pointers R10, R11, RBX and R14 (`ptrRegs`) are set once; R15 is the
next lane, R13 the lane's rows' offset `4096·l`, R12 `(25·mm + l)·512`, RAX the word, R9 the next
word.

The walks, cut at the lane loop's head (`laneAt`), the word loop's head (`wordAt`), the heads of the
swap loops (`s8At`, `s4At`, `s2At`, `s1At`) and the word loop's latch (`latchAt`):
- `wP`, from the entry (template `pT`): the pushes, the frame, `25·mm` at frame offset `24`, the
  frame pointers, to the lane loop's head;
- `wLH`, the lane loop's head to the word loop's head;
- `wG`, the gather, from the word loop's head (`gS`, the rows region at the address the code forms)
  to the swap loop for `j = 8`;
- `w8`, `w4`, `w2`, `w1`: the swap loops, unrolled, as stages of `ProverAsm.Witness.X64.Transpose`;
- `wFix`: the bounds check, the fix, `transpose4` and the stores into the destination run (region
  `dstRegion`, writable), to the latch; its other leaves are the failed checks' calls;
- `wB`, from the latch: the next word, the next lane, or the epilogue and the return.
-/

namespace ProverAsm.Witness.X64.BlockLanes

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.Closure0Closure1
open ProverAsm.Witness.X64.Lanes (Tpl Table qwordBytes M32 mask8 mask8Lanes)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

public section

sym_walk wP := run code (jumpTable code) [laneAt] 0 pT.S

sym_walk wLH := run code (jumpTable code) [wordAt] laneAt lT.S

sym_walk wG := run code (jumpTable code) [s8At] wordAt gS

sym_walk w8 := run code (jumpTable code) [s4At] s8At (sS 384 vregs8)

sym_walk w4 := run code (jumpTable code) [s2At] s4At (sS 256)

sym_walk w2 := run code (jumpTable code) [s1At] s2At (sS 192)

sym_walk w1 := run code (jumpTable code) [fixAt] s1At (sS 160)

sym_walk wFix := run code (jumpTable code) [latchAt, fail1At, fail2At] fixAt fS

sym_walk wB := run code (jumpTable code) [wordAt, laneAt] latchAt bT.S

end

/-! ## The transpose's sources -/

@[expose] public section

/-- **The composed source** of bit `c` of the destination run's word `z`, as a word from `128` at
the swaps' start and a bit. -/
def chainSrc (z c : Nat) : Nat × Nat :=
  let p := dstSrcW wFix.S2 z c
  let p := srcW w1.S0 p.1 p.2
  let p := srcW w2.S0 p.1 p.2
  let p := srcW w4.S0 p.1 p.2
  srcW w8.S0 p.1 p.2

/-- The composed sources of the gather, the stages and the fix are the transpose, and every source
is a word and a bit. -/
def TransposeOk : Bool :=
  (List.range 64).all fun z ↦ (List.range 64).all fun c ↦
    decide ((chainSrc z c).1 < 64) && decide ((chainSrc z c).2 < 64) &&
      gatherSrc wG.S0 (chainSrc z c).1 (chainSrc z c).2 == (c, z)

end

open Transpose (ChunkOk srcOk look)

@[expose] public section

/-- `chainSrc`, each stage read from its table. -/
noncomputable def chainSrcT (z c : Nat) : Nat × Nat :=
  let p := look wFixTab (dstSrcW wFix.S2) (z, c)
  let p := look w1Tab (srcW w1.S0) p
  let p := look w2Tab (srcW w2.S0) p
  let p := look w4Tab (srcW w4.S0) p
  look w8Tab (srcW w8.S0) p

/-- `TransposeOk` on the tables (`transposeOk_eq`). -/
noncomputable def TransposeOkT : Bool :=
  (List.range 64).all fun z ↦ (List.range 64).all fun c ↦
    decide ((chainSrcT z c).1 < 64) && decide ((chainSrcT z c).2 < 64) &&
      look wGTab (gatherSrc wG.S0) (chainSrcT z c) == (c, z)

end

public theorem wG_next : Transpose.NextOk blT wG.S0 (stageRegs 384) vregs8 32 640 = true := by
  decide +kernel
public theorem w8_next : Transpose.NextOk blT w8.S0 (stageRegs 256) [] 128 640 = true := by decide +kernel
public theorem w4_next : Transpose.NextOk blT w4.S0 (stageRegs 192) [] 128 640 = true := by decide +kernel
public theorem w2_next : Transpose.NextOk blT w2.S0 (stageRegs 160) [] 128 640 = true := by decide +kernel
public theorem w1_end : Transpose.EndOk blT w1.S0 128 640 = true := by decide +kernel

src_chunks wG_chunks := ChunkOk (gOk wG.S0) (gatherSrc wG.S0) wGTab
src_chunks w8_chunks := ChunkOk (srcOk w8.S0 128 128) (srcW w8.S0) w8Tab
src_chunks w4_chunks := ChunkOk (srcOk w4.S0 128 128) (srcW w4.S0) w4Tab
src_chunks w2_chunks := ChunkOk (srcOk w2.S0 128 128) (srcW w2.S0) w2Tab
src_chunks w1_chunks := ChunkOk (srcOk w1.S0 128 128) (srcW w1.S0) w1Tab
src_chunks wFix_chunks := ChunkOk (dstOk wFix.S2) (dstSrcW wFix.S2) wFixTab

public theorem wG_src : GSrcAll wG.S0 = true :=
  List.all_eq_true.mpr fun _ hz ↦ List.all_eq_true.mpr fun _ hc ↦
    (Transpose.chunks_ok wG_chunks (List.mem_range.mp hz) (List.mem_range.mp hc)).1
public theorem w8_src : Transpose.SrcAll w8.S0 128 128 = true := Transpose.srcAll_of_chunks w8_chunks
public theorem w4_src : Transpose.SrcAll w4.S0 128 128 = true := Transpose.srcAll_of_chunks w4_chunks
public theorem w2_src : Transpose.SrcAll w2.S0 128 128 = true := Transpose.srcAll_of_chunks w2_chunks
public theorem w1_src : Transpose.SrcAll w1.S0 128 128 = true := Transpose.srcAll_of_chunks w1_chunks
public theorem wFix_src : DstSrcAll wFix.S2 = true :=
  List.all_eq_true.mpr fun _ hz ↦ List.all_eq_true.mpr fun _ hc ↦
    (Transpose.chunks_ok wFix_chunks (List.mem_range.mp hz) (List.mem_range.mp hc)).1

public theorem chainSrcT_eq (z c : Nat) : chainSrcT z c = chainSrc z c := by
  simp only [chainSrcT, Transpose.look_of_chunks w8_chunks, Transpose.look_of_chunks w4_chunks,
    Transpose.look_of_chunks w2_chunks, Transpose.look_of_chunks w1_chunks,
    Transpose.look_of_chunks wFix_chunks]
  rfl

public theorem transposeOk_eq : TransposeOk = TransposeOkT := by
  simp only [TransposeOkT, chainSrcT_eq, Transpose.look_of_chunks wG_chunks]
  rfl

public theorem transposeT_ok : TransposeOkT = true := by decide +kernel

public theorem transpose_ok : TransposeOk = true := by
  rw [transposeOk_eq]
  exact transposeT_ok

/-! ## The leaves' registers and writes -/

@[expose] public section

/-- The registers the swap loops keep. -/
def stageKeep : List Reg64 := [.rax, .rcx, .rsi, .rdi, .rbp, .r9, .r12, .r13, .r15]

/-- The destination's offset in words: `R12 + 64·RAX`. -/
def xS : Sym := .bin .add .W64 (.var 20) (.bin .shl .W64 (.var 18) (.lit 6))

/-- The words of the slice past the destination: `RSI - xS`. -/
def restS : Sym := .bin .sub .W64 (.var 22) xS

end

/-- The prologue's leaf, at the lane loop's head for lane `0`: RSP the frame, the frame pointers,
the arguments, R15 `0`, RBP the pushed RBP's address, the writes in the pushes and frame word `24`. -/
public theorem wP_leaf : wP.S0.reg .rsp = some subS ∧ wP.S0.reg .rbp = some (.ptr 1 40) ∧
    wP.S0.reg .r10 = some (.bin .add .W64 subS (.lit 384)) ∧
    wP.S0.reg .r11 = some (.bin .add .W64 subS (.lit 256)) ∧
    wP.S0.reg .rbx = some (.bin .add .W64 subS (.lit 192)) ∧
    wP.S0.reg .r14 = some (.bin .add .W64 subS (.lit 160)) ∧
    wP.S0.reg .r15 = some (.lit 0) ∧ wP.S0.reg .rdi = some (.var 80) ∧
    wP.S0.reg .rsi = some (.var 81) ∧ wP.S0.reg .rcx = some (.var 83) ∧
    writesWithin wP.S0 [(0, 24, 32), (1, 0, 48)] = true := by decide +kernel

/-- The prologue's pushes and `25·mm` at frame offset `24`. -/
public theorem wP_writes : (∀ i < 8, findWrite 1 (0 + i) wP.S0.mem = some (.reg .rbx, i)) ∧
    (∀ i < 8, findWrite 1 (8 + i) wP.S0.mem = some (.reg .r12, i)) ∧
    (∀ i < 8, findWrite 1 (16 + i) wP.S0.mem = some (.reg .r13, i)) ∧
    (∀ i < 8, findWrite 1 (24 + i) wP.S0.mem = some (.reg .r14, i)) ∧
    (∀ i < 8, findWrite 1 (32 + i) wP.S0.mem = some (.reg .r15, i)) ∧
    (∀ i < 8, findWrite 1 (40 + i) wP.S0.mem = some (.reg .rbp, i)) ∧
    (∀ i < 8, findWrite 0 (24 + i) wP.S0.mem = some (Lanes.mm25S, i)) := by decide +kernel

/-- The lane loop's head: RAX `0`, R12 the destination's offset, R13 the rows' offset, R15 the next
lane, no writes, the rest kept. -/
public theorem wLH_leaf : wLH.S0.reg .rax = some (.lit 0) ∧ wLH.S0.reg .rsp = some (.ptr 0 0) ∧
    wLH.S0.reg .r12 = some (.bin .shl .W64 (.bin .add .W64 (.load 0 24 8) (.var 84)) (.lit 9)) ∧
    wLH.S0.reg .r13 = some (.bin .shl .W64 (.bin .shl .W64 (.var 84) (.lit 6)) (.lit 6)) ∧
    wLH.S0.reg .r15 = some (.bin .add .W64 (.var 84) (.lit 1)) ∧ wLH.S0.mem = [] ∧
    Transpose.Keeps wLH.S0 [.rbx, .rcx, .rsi, .rdi, .rbp, .r10, .r11, .r14] = true := by
  decide +kernel

/-- The gather's leaf: RAX, R13 and RCX the ghosts, R9 the next word, the rest kept. -/
public theorem wG_regs : wG.S0.reg .rax = some (.var 18) ∧ wG.S0.reg .r13 = some (.var 19) ∧
    wG.S0.reg .rcx = some (.var 27) ∧ wG.S0.reg .r9 = some (.bin .add .W64 (.var 18) (.lit 1)) ∧
    Transpose.Keeps wG.S0 [.rsi, .rdi, .rbp, .r12, .r15] = true := by decide +kernel

public theorem w8_keeps : Transpose.Keeps w8.S0 stageKeep = true := by decide +kernel
public theorem w4_keeps : Transpose.Keeps w4.S0 stageKeep = true := by decide +kernel
public theorem w2_keeps : Transpose.Keeps w2.S0 stageKeep = true := by decide +kernel
public theorem w1_keeps : Transpose.Keeps w1.S0 stageKeep = true ∧
    ∀ p ∈ ptrRegs, w1.S0.reg p.1 = some p.2 := by decide +kernel

/-- The fix's leaf at the latch: RSP the frame, the registers kept, the writes in the frame's bytes
`[32, 128)` and the destination run. -/
public theorem wFix_leaf : wFix.S2.reg .rsp = some (.ptr 0 0) ∧
    Transpose.Keeps wFix.S2 [.rcx, .rbp, .r9, .r13, .r15] = true ∧
    (∀ p ∈ ptrRegs, wFix.S2.reg p.1 = some p.2) ∧ wFix.S2.reg .rsi = some (.var 22) ∧
    wFix.S2.reg .rdi = some (.var 21) ∧ wFix.S2.reg .r12 = some (.var 20) ∧
    writesWithin wFix.S2 [(0, 32, 128), (dstRegion, 0, 512)] = true := by decide +kernel

/-- The latch's back edges: RAX the next word, no writes, the rest kept. -/
public theorem wB_word : wB.S0.reg .rax = some (.reg .r9) ∧ wB.S0.reg .rsp = some (.ptr 0 0) ∧
    wB.S0.reg .rbp = some (.ptr 1 40) ∧ wB.S0.mem = [] ∧
    Transpose.Keeps wB.S0 [.rbx, .rcx, .rsi, .rdi, .r9, .r10, .r11, .r12, .r13, .r14, .r15] = true := by
  decide +kernel

public theorem wB_lane : wB.S1.reg .rsp = some (.ptr 0 0) ∧ wB.S1.reg .rbp = some (.ptr 1 40) ∧ wB.S1.mem = [] ∧
    Transpose.Keeps wB.S1 [.rbx, .rcx, .rsi, .rdi, .r10, .r11, .r14, .r15] = true := by
  decide +kernel

/-- The return's leaf: the pushed registers popped, RSP past the return address, no writes. -/
public theorem wB_ret : wB.S2.reg .rsp = some (.ptr 1 56) ∧ wB.S2.reg .rbx = some (.load 1 0 8) ∧
    wB.S2.reg .r12 = some (.load 1 8 8) ∧ wB.S2.reg .r13 = some (.load 1 16 8) ∧
    wB.S2.reg .r14 = some (.load 1 24 8) ∧ wB.S2.reg .r15 = some (.load 1 32 8) ∧
    wB.S2.reg .rbp = some (.load 1 40 8) ∧ wB.S2.mem = [] := by decide +kernel

end ProverAsm.Witness.X64.BlockLanes
