module

public import ProverAsm.Witness.X64.Transpose.Stage
public meta import ProverAsm.Witness.X64.Transpose.Stage
public import ProverAsm.Witness.X64.Lanes.LoopWalks
public meta import ProverAsm.Witness.X64.Lanes.LoopWalks
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.Closure0Closure1
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.Closure0Closure1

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

@[expose] public section

/-- The lane loop's head, `.LBB209_1`. -/
def laneAt : Nat := 19

/-- The word loop's head, `.LBB209_2`. -/
def wordAt : Nat := 29

/-- The heads of the swap loops for `j = 8, 4, 2, 1` (`.LBB209_4`, `_11`, `_19`, `_26`). -/
def s8At : Nat := 206
def s4At : Nat := 235
def s2At : Nat := 277
def s1At : Nat := 308

/-- The bounds check, the fix and the stores, `.LBB209_29`. -/
def fixAt : Nat := 317

/-- The word loop's latch: the stores done, `movq %r9, %rax`. -/
def latchAt : Nat := 462

/-- The failed bounds checks' blocks, `.LBB209_34` and `.LBB209_35`. -/
def fail1At : Nat := 476
def fail2At : Nat := 482

/-- The frame's size from the aligned RSP. -/
def frameSize : Nat := 672

/-- The closure's constants: the `vpshufb` mask of the fix, the swap masks for `j = 4, 2, 1` and
the 16-bit mask for `j = 8`. -/
def blTables : List Table :=
  [(".LCPI209_4", [0, 1, 8, 9, 0, 1, 8, 9, 2, 3, 10, 11, 2, 3, 10, 11, 20, 21, 28, 29, 20, 21, 28,
      29, 22, 23, 30, 31, 22, 23, 30, 31], 32),
    (".LCPI209_1", qwordBytes 1085102592571150095, 1),
    (".LCPI209_2", qwordBytes 3689348814741910323, 1),
    (".LCPI209_3", qwordBytes 6148914691236517205, 1),
    (".LCPI209_5", [255, 0], 1)]

/-- **The closure's transpose's setting.** -/
def blT : Transpose.Setting where
  code := code
  frameSize := frameSize
  tables := blTables

/-- The four frame pointers the prologue sets. -/
def ptrRegs : List (Reg64 × Sym) :=
  [(.r10, .ptr 0 384), (.r11, .ptr 0 256), (.rbx, .ptr 0 192), (.r14, .ptr 0 160)]

/-- A swap loop's registers at its head: the frame pointers, RDX the loop's pointer at frame offset
`rd`, R8 `0`. -/
def stageRegs (rd : Int) : List (Reg64 × Sym) := ptrRegs ++ [(.rdx, .ptr 0 rd), (.r8, .lit 0)]

/-- YMM4 at the head of the swap loop for `j = 8`: the 16-bit mask. -/
def vregs8 : List (RegMm × List Sym) := [(.mm4, mask8Lanes)]

/-- The rows' size: 64 rows of a word, `64` bytes apart. -/
def rowsSize : Nat := 4040

/-- The rows' region: after the frame and the constants. -/
def rowsRegion : Nat := 6

/-- The rows' address, as the code forms it: R13 plus the state's address plus `8·RAX`. -/
def rowsAddr : Sym :=
  .bin .add .W64 (.var 19) (.bin .add .W64 (.var 27) (.bin .mul .W64 (.var 18) (.lit 8)))

/-- **The gather's template**: the frame and the constants, the frame pointers, RAX the word (ghost
`18`), R13 the lane's rows' offset (ghost `19`), RCX the state (ghost `27`), and the rows, read
only, at the address the code forms. -/
def gS : SState :=
  (blT.tpl (ptrRegs ++ [(.rax, .var 18), (.r13, .var 19), (.rcx, .var 27)]) [] [rowsSize]
    [(rowsAddr, rowsRegion, 0)]).S

/-- A swap loop's template. -/
def sS (rd : Int) (vregs : List (RegMm × List Sym) := []) : SState :=
  Transpose.stageS blT (stageRegs rd) vregs

/-- The destination run's region: after the frame and the constants. -/
def dstRegion : Nat := 6

/-- The destination run's address, as the code forms it: RDI plus `8·(R12 + 64·RAX)`. -/
def dstAddr : Sym :=
  .bin .add .W64 (.var 21) (.bin .mul .W64 (.bin .add .W64 (.var 20)
    (.bin .shl .W64 (.var 18) (.lit 6))) (.lit 8))

/-- **The fix's template**: the frame and the constants, the frame pointers, RAX the word (ghost
`18`), R12 `(25·mm + l)·512` (ghost `20`), RDI the lanes' buffer (ghost `21`), RSI its length
(ghost `22`), and the destination run, 512 bytes, writable, at the address the code forms. -/
def fT : Tpl :=
  { blT.tpl (ptrRegs ++ [(.rax, .var 18), (.r12, .var 20), (.rdi, .var 21), (.rsi, .var 22)])
      [] [512] [(dstAddr, dstRegion, 0)] with ro := List.range' 1 blTables.length }

/-- The fix's start state. -/
def fS : SState := fT.S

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

/-- `GSrcAll`'s test of bit `c` of frame word `z` from `128`: its source a bit of a row. -/
def gOk (S : SState) (z c : Nat) : Bool :=
  match Transpose.srcOf S (128 + 8 * z) c with
  | some (r, o', c') => r == rowsRegion && o' % 64 == 0 && decide (o' < 4096) && decide (c' < 64)
  | none => false

/-- Every bit of the 64 frame words from `128` in the gather's leaf `S` has a source, a row. -/
def GSrcAll (S : SState) : Bool :=
  (List.range 64).all fun z ↦ (List.range 64).all fun c ↦
    match Transpose.srcOf S (128 + 8 * z) c with
    | some (r, o', c') => r == rowsRegion && o' % 64 == 0 && decide (o' < 4096) && decide (c' < 64)
    | none => false

/-- The gather's source of bit `c` of frame word `z` from `128`: a row and a bit. -/
def gatherSrc (S : SState) (z c : Nat) : Nat × Nat :=
  match Transpose.srcOf S (128 + 8 * z) c with
  | some (_, o', c') => (o' / 64, c')
  | none => (0, 0)

/-- The source of bit `c` of the destination run's word at `o` in the leaf `S`: bit `c'` of the
word at `o'` of region `r` at the start, when the leaf's form is that one bit. -/
def dstSrcOf (S : SState) (o c : Nat) : Option (Nat × Nat × Nat) :=
  match (bitsOf (loadSym S.mem dstRegion o 8)).at c with
  | [(.load r o' n, c')] => if n = 8 then some (r, o', c') else none
  | _ => none

/-- `DstSrcAll`'s test of bit `c` of the destination run's word `z`. -/
def dstOk (S : SState) (z c : Nat) : Bool :=
  match dstSrcOf S (8 * z) c with
  | some (r, o', c') => r == 0 && decide (128 ≤ o') && decide (o' < 640) &&
      (o' - 128) % 8 == 0 && decide (c' < 64)
  | none => false

/-- Every bit of the destination run's 64 words in the fix's leaf `S` has a source, a bit of one of
the 64 frame words from `128` at the start. -/
def DstSrcAll (S : SState) : Bool :=
  (List.range 64).all fun z ↦ (List.range 64).all fun c ↦
    match dstSrcOf S (8 * z) c with
    | some (r, o', c') => r == 0 && decide (128 ≤ o') && decide (o' < 640) &&
        (o' - 128) % 8 == 0 && decide (c' < 64)
    | none => false

/-- The fix's source of bit `c` of the destination run's word `z`, as a word from `128` and a
bit. -/
def dstSrcW (S : SState) (z c : Nat) : Nat × Nat :=
  match dstSrcOf S (8 * z) c with
  | some (_, o', c') => ((o' - 128) / 8, c')
  | none => (0, 0)

/-- A swap loop's source, as a word index from `128` and a bit. -/
def srcW (S : SState) (z c : Nat) : Nat × Nat := Transpose.srcW S 128 128 z c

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

open Transpose (MapOk permW map_ok map_at permW_lt srcOk)

public theorem wG_next : Transpose.NextOk blT wG.S0 (stageRegs 384) vregs8 32 640 = true := by heavy_decide
public theorem w8_next : Transpose.NextOk blT w8.S0 (stageRegs 256) [] 128 640 = true := by heavy_decide
public theorem w4_next : Transpose.NextOk blT w4.S0 (stageRegs 192) [] 128 640 = true := by heavy_decide
public theorem w2_next : Transpose.NextOk blT w2.S0 (stageRegs 160) [] 128 640 = true := by heavy_decide
public theorem w1_end : Transpose.EndOk blT w1.S0 128 640 = true := by heavy_decide

/-! The leaves' maps: where each bit of the index `64 * z + c` comes from. -/

def mapG : List Nat := [1, 2, 4, 8, 16, 32, 1024, 2048, 64, 128, 256, 512]
def map8 : List Nat := [1, 2, 4, 2048, 16, 32, 64, 128, 256, 512, 1024, 8]
def map4 : List Nat := [1, 2, 1024, 8, 16, 32, 64, 128, 256, 512, 4, 2048]
def map2 : List Nat := [1, 512, 4, 8, 16, 32, 64, 128, 256, 2, 1024, 2048]
def map1 : List Nat := [256, 2, 4, 8, 16, 32, 64, 128, 1, 512, 1024, 2048]
def mapFix : List Nat := [1, 2, 4, 8, 64, 128, 256, 512, 1024, 2048, 16, 32]

theorem wG_map : MapOk (gOk wG.S0) (gatherSrc wG.S0) mapG = true := by heavy_decide
theorem w8_map : MapOk (srcOk w8.S0 128 128) (srcW w8.S0) map8 = true := by heavy_decide
theorem w4_map : MapOk (srcOk w4.S0 128 128) (srcW w4.S0) map4 = true := by heavy_decide
theorem w2_map : MapOk (srcOk w2.S0 128 128) (srcW w2.S0) map2 = true := by heavy_decide
theorem w1_map : MapOk (srcOk w1.S0 128 128) (srcW w1.S0) map1 = true := by heavy_decide
theorem wFix_map : MapOk (dstOk wFix.S2) (dstSrcW wFix.S2) mapFix = true := by heavy_decide

public theorem wG_src : GSrcAll wG.S0 = true :=
  List.all_eq_true.mpr fun _ hz ↦ List.all_eq_true.mpr fun _ hc ↦
    (map_ok wG_map (List.mem_range.mp hz) (List.mem_range.mp hc)).1
public theorem w8_src : Transpose.SrcAll w8.S0 128 128 = true := Transpose.srcAll_of_map w8_map
public theorem w4_src : Transpose.SrcAll w4.S0 128 128 = true := Transpose.srcAll_of_map w4_map
public theorem w2_src : Transpose.SrcAll w2.S0 128 128 = true := Transpose.srcAll_of_map w2_map
public theorem w1_src : Transpose.SrcAll w1.S0 128 128 = true := Transpose.srcAll_of_map w1_map
public theorem wFix_src : DstSrcAll wFix.S2 = true :=
  List.all_eq_true.mpr fun _ hz ↦ List.all_eq_true.mpr fun _ hc ↦
    (map_ok wFix_map (List.mem_range.mp hz) (List.mem_range.mp hc)).1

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

/-- The gather's leaf: RAX, R13 and RCX the ghosts, R9 the next word, the rest kept. -/
public theorem wG_regs : wG.S0.reg .rax = some (.var 18) ∧ wG.S0.reg .r13 = some (.var 19) ∧
    wG.S0.reg .rcx = some (.var 27) ∧ wG.S0.reg .r9 = some (.bin .add .W64 (.var 18) (.lit 1)) ∧
    Transpose.Keeps wG.S0 [.rsi, .rdi, .rbp, .r12, .r15] = true := by heavy_decide

public theorem w8_keeps : Transpose.Keeps w8.S0 stageKeep = true := by heavy_decide
public theorem w4_keeps : Transpose.Keeps w4.S0 stageKeep = true := by heavy_decide
public theorem w2_keeps : Transpose.Keeps w2.S0 stageKeep = true := by heavy_decide
public theorem w1_keeps : Transpose.Keeps w1.S0 stageKeep = true ∧
    ∀ p ∈ ptrRegs, w1.S0.reg p.1 = some p.2 := by heavy_decide

/-- The fix's leaf at the latch: RSP the frame, the registers kept, the writes in the frame's bytes
`[32, 128)` and the destination run. -/
public theorem wFix_leaf : wFix.S2.reg .rsp = some (.ptr 0 0) ∧
    Transpose.Keeps wFix.S2 [.rcx, .rbp, .r9, .r13, .r15] = true ∧
    (∀ p ∈ ptrRegs, wFix.S2.reg p.1 = some p.2) ∧ wFix.S2.reg .rsi = some (.var 22) ∧
    wFix.S2.reg .rdi = some (.var 21) ∧ wFix.S2.reg .r12 = some (.var 20) ∧
    writesWithin wFix.S2 [(0, 32, 128), (dstRegion, 0, 512)] = true := by heavy_decide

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
