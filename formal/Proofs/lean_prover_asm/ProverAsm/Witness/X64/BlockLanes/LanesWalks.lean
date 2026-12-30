module

public import ProverAsm.Witness.X64.BlockLanes.LanesWalkG
public import ProverAsm.Witness.X64.BlockLanes.LanesWalk8
public import ProverAsm.Witness.X64.BlockLanes.LanesWalk4
public import ProverAsm.Witness.X64.BlockLanes.LanesWalk2
public import ProverAsm.Witness.X64.BlockLanes.LanesWalk1
public import ProverAsm.Witness.X64.BlockLanes.LanesWalkF
public meta import ProverAsm.Witness.X64.BlockLanes.LanesStage
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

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

The transpose's walks are each in a module of its own (`LanesWalkG`, `LanesWalk8` to `LanesWalk1`,
`LanesWalkF`), to bound the memory of its kernel checks; here are the other three, and the
composition of the transpose's sources (`transpose_ok`).
-/

namespace ProverAsm.Witness.X64.BlockLanes

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.Closure0Closure1
open ProverAsm.Witness.X64.Lanes (Tpl M32)

@[expose] public section

/-- RSP after `andq $-32`: the pushes' base masked. -/
def andS : Sym := .bin .and .W64 (.ptr 1 0) (.lit M32)

/-- RSP after `subq $672`. -/
def subS : Sym := .bin .sub .W64 andS (.lit 672)

/-- The prologue's template: region 0 the frame from the aligned RSP, region 1 the pushes and the
return address; the arguments ghosts `80` to `83`. -/
def pT : Tpl where
  sizes := [672, 56]
  regs := [(.rsp, .ptr 1 48), (.rdi, .var 80), (.rsi, .var 81), (.rdx, .var 82), (.rcx, .var 83)]
  bounds := [alignFact 0 16, alignFact 0 32]
  aliases := [(andS, 0, 672), (subS, 0, 0)]

/-- The lane loop's head: region 0 the frame; R15 the lane, ghost `84`. -/
def lT : Tpl where
  sizes := [672]
  regs := [(.rsp, .ptr 0 0), (.r15, .var 84)]

/-- The latch: region 0 the frame, region 1 the pushes and the return address, RBP the pushed
RBP's address. -/
def bT : Tpl where
  sizes := [672, 56]
  ro := [1]
  regs := [(.rsp, .ptr 0 0), (.rbp, .ptr 1 40)]

end

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

public section

sym_walk wP := run code (jumpTable code) [laneAt] 0 pT.S

sym_walk wLH := run code (jumpTable code) [wordAt] laneAt lT.S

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

open Transpose (permW map_ok map_at permW_lt)

/-- `chainSrc` on the leaves' maps. -/
def chainMap (z c : Nat) : Nat × Nat :=
  let p := permW mapFix z c
  let p := permW map1 p.1 p.2
  let p := permW map2 p.1 p.2
  let p := permW map4 p.1 p.2
  permW map8 p.1 p.2

theorem chainMap_lt (z c : Nat) : (chainMap z c).1 < 64 ∧ (chainMap z c).2 < 64 := permW_lt _ _ _

theorem chainSrc_map {z c : Nat} (hz : z < 64) (hc : c < 64) : chainSrc z c = chainMap z c := by
  simp only [chainSrc, chainMap]
  rw [(map_ok wFix_map hz hc).2, map_at w1_map (permW_lt _ _ _), map_at w2_map (permW_lt _ _ _),
    map_at w4_map (permW_lt _ _ _), map_at w8_map (permW_lt _ _ _)]

/-- The maps of the gather and the stages compose to the transpose. -/
def TransposeMap : Bool :=
  (List.range 64).all fun z ↦ (List.range 64).all fun c ↦
    permW mapG (chainMap z c).1 (chainMap z c).2 == (c, z)

theorem transposeMap_ok : TransposeMap = true := by heavy_decide

public theorem transpose_ok : TransposeOk = true :=
  List.all_eq_true.mpr fun z hz ↦ List.all_eq_true.mpr fun c hc ↦ by
    have h : (permW mapG (chainMap z c).1 (chainMap z c).2 == (c, z)) = true :=
      List.all_eq_true.mp (List.all_eq_true.mp transposeMap_ok z hz) c hc
    have hb := chainMap_lt z c
    show (decide ((chainSrc z c).1 < 64) && decide ((chainSrc z c).2 < 64) &&
      gatherSrc wG.S0 (chainSrc z c).1 (chainSrc z c).2 == (c, z)) = true
    rw [chainSrc_map (List.mem_range.mp hz) (List.mem_range.mp hc), map_at wG_map hb, h,
      decide_eq_true hb.1, decide_eq_true hb.2]
    rfl

/-! ## The leaves' registers and writes -/

@[expose] public section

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
    writesWithin wP.S0 [(0, 24, 32), (1, 0, 48)] = true := by heavy_decide

/-- The prologue's pushes and `25·mm` at frame offset `24`. -/
public theorem wP_writes : (∀ i < 8, findWrite 1 (0 + i) wP.S0.mem = some (.reg .rbx, i)) ∧
    (∀ i < 8, findWrite 1 (8 + i) wP.S0.mem = some (.reg .r12, i)) ∧
    (∀ i < 8, findWrite 1 (16 + i) wP.S0.mem = some (.reg .r13, i)) ∧
    (∀ i < 8, findWrite 1 (24 + i) wP.S0.mem = some (.reg .r14, i)) ∧
    (∀ i < 8, findWrite 1 (32 + i) wP.S0.mem = some (.reg .r15, i)) ∧
    (∀ i < 8, findWrite 1 (40 + i) wP.S0.mem = some (.reg .rbp, i)) ∧
    (∀ i < 8, findWrite 0 (24 + i) wP.S0.mem = some (Lanes.mm25S, i)) := by heavy_decide

/-- The lane loop's head: RAX `0`, R12 the destination's offset, R13 the rows' offset, R15 the next
lane, no writes, the rest kept. -/
public theorem wLH_leaf : wLH.S0.reg .rax = some (.lit 0) ∧ wLH.S0.reg .rsp = some (.ptr 0 0) ∧
    wLH.S0.reg .r12 = some (.bin .shl .W64 (.bin .add .W64 (.load 0 24 8) (.var 84)) (.lit 9)) ∧
    wLH.S0.reg .r13 = some (.bin .shl .W64 (.bin .shl .W64 (.var 84) (.lit 6)) (.lit 6)) ∧
    wLH.S0.reg .r15 = some (.bin .add .W64 (.var 84) (.lit 1)) ∧ wLH.S0.mem = [] ∧
    Transpose.Keeps wLH.S0 [.rbx, .rcx, .rsi, .rdi, .rbp, .r10, .r11, .r14] = true := by heavy_decide

/-- The latch's back edges: RAX the next word, no writes, the rest kept. -/
public theorem wB_word : wB.S0.reg .rax = some (.reg .r9) ∧ wB.S0.reg .rsp = some (.ptr 0 0) ∧
    wB.S0.reg .rbp = some (.ptr 1 40) ∧ wB.S0.mem = [] ∧
    Transpose.Keeps wB.S0 [.rbx, .rcx, .rsi, .rdi, .r9, .r10, .r11, .r12, .r13, .r14, .r15] = true := by heavy_decide

public theorem wB_lane : wB.S1.reg .rsp = some (.ptr 0 0) ∧ wB.S1.reg .rbp = some (.ptr 1 40) ∧ wB.S1.mem = [] ∧
    Transpose.Keeps wB.S1 [.rbx, .rcx, .rsi, .rdi, .r10, .r11, .r14, .r15] = true := by heavy_decide

/-- The return's leaf: the pushed registers popped, RSP past the return address, no writes. -/
public theorem wB_ret : wB.S2.reg .rsp = some (.ptr 1 56) ∧ wB.S2.reg .rbx = some (.load 1 0 8) ∧
    wB.S2.reg .r12 = some (.load 1 8 8) ∧ wB.S2.reg .r13 = some (.load 1 16 8) ∧
    wB.S2.reg .r14 = some (.load 1 24 8) ∧ wB.S2.reg .r15 = some (.load 1 32 8) ∧
    wB.S2.reg .rbp = some (.load 1 40 8) ∧ wB.S2.mem = [] := by heavy_decide

end ProverAsm.Witness.X64.BlockLanes
