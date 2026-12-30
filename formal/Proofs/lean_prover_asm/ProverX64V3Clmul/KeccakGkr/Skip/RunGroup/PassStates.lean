module

public import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.SegKit
public import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.Templates
public meta import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.SegKit
public meta import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.Templates

/-!
# The states between `run_group`'s segments (x86-64)

Group `h`. The block's words are the variables; what a pass writes is the model's row on them.

- the prologue: `S90 h`, `S90m h`, `S91 h`; after the cofactor loop `S92 h`, then the frame's sums of packs (`staged`);
- the first pass: `P1 h m` before vector `m < 9`: the rows and the factors of the outputs of the vectors before `m` are `row1` and `fac1`. `J1 h m`: at the target of the jump
  for vector `m`;
- the second pass, over new variables for the block: `P2 h n` before vector `n % 9` of word `n / 9`, `n < 36`: `row2` where it is done. `S124 h`: at its end.

An output `i < 65` is of vector `ord i`, and its row of the sums is `slot h i`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1
open ProverAsm.Model.KeccakGkr.Clmul

@[expose] public section

/-- A 64-bit literal, two's complement: `64 h - 16 + n`. -/
def lit16 (h n : Nat) : Sym := .lit ((2 ^ 64 - 16 + 64 * h + n) % 2 ^ 64)

/-- The registers that hold a region's base or the first table. -/
def baseRegs : List (Reg64 × Sym) := [(.rsp, .ptr 0 0), (.r15, .ptr 1 0)]

/-! ## The prologue -/

/-- The state at the prologue. -/
def S90 (h : Nat) : St := ⟨(T90 h).regs, [], fun i ↦ some (if i = 1 then lit16 h 0 else .var i)⟩

/-- The state at the cofactor loop: `T91 h`'s. -/
def S91 (h : Nat) : St := ⟨(T91 h).regs, (T91 h).vregs, fun i ↦ some (if i < 788 then frame91 h i else .var i)⟩

/-- The frame's words that hold a pack once the prologue has read them all. -/
def mid90 : List (Nat × Nat) := [(4, 24), (32, 24), (76, 88), (176, 4), (192, 80), (300, 40)]

/-- **In the prologue, past the packs' loads**: slots 19 and 20 of the frame hold packs that the copies after it replace. -/
def S90m (h : Nat) : St :=
  ⟨(T90 h).regs.filter (·.1 != .rax) ++ [(.rax, .lit (512 * h)), (.rcx, .ptr 1 16640)],
    [(.mm0, 143), (.mm11, 2), (.mm4, 3), (.mm14, 7), (.mm12, 34), (.mm7, 35), (.mm15, 39), (.mm13, 66), (.mm9, 67), (.mm6, 128), (.mm3, 129), (.mm1, 130), (.mm10, 133),
      (.mm5, 134), (.mm2, 135), (.mm8, 139)].map fun (p : RegMm × Nat) ↦ (p.1, (List.range 4).map (packSym h p.2)),
    fun i ↦ some (if i / 4 = 19 then packSym h 109 (i % 4) else if i / 4 = 20 then packSym h 108 (i % 4) else if i = 3 ∨ inRs mid90 i = true then frame91 h i
      else if i = 1 then lit16 h 0 else .var i)⟩

/-- What the prologue's first part reads. -/
def need90 (h : Nat) : List (Nat × Nat) := (3, 1) :: (List.range 5).map fun x ↦ (2868 + 128 * x + 64 * h, 64)

/-- What its second part writes. -/
def wr90m : List (Nat × Nat) := [(76, 8), (164, 12), (180, 12), (272, 28), (468, 320)]

/-! ## The outputs -/

/-- The vector of output `i`. -/
def ord (i : Nat) : Nat := if i < 20 then 4 + i / 4 else if i < 56 then (i - 20) / 4 else i - 56

/-- Vector `m`'s outputs. -/
def outs (m : Nat) : List Nat := (if 4 ≤ m then (List.range 4).map (4 * (m - 4) + ·) else []) ++ (List.range 4).map (20 + 4 * m + ·) ++ [56 + m]

/-- Row `p` of the sums is group `h`'s. -/
def isSlot (h p : Nat) : Bool := (decide (p < 128) && p / 64 == h) || p == 128 + h

/-- The output whose row is `p`. -/
def outOf (h p : Nat) : Nat := if p < 128 then p - 64 * h else 64

/-- Extension `i` of the packs of position `[0, 1, 2, 4][f]`. -/
def ext1 (h f i : Nat) : SY := extendAt SY.xor (eSY h ([0, 1, 2, 4].getD f 0)) i

/-- The products of the first two positions' extensions, a word for each slice. -/
def prod1 (h i : Nat) : SY := SY.unpacklo (SY.clmul 0x00 (ext1 h 0 i) (ext1 h 1 i)) (SY.clmul 0x11 (ext1 h 0 i) (ext1 h 1 i))

/-- **Word `k < 3` of row `p` after the first pass.** -/
def row1 (h p k : Nat) : SY :=
  SY.xor (SY.xor (sbV.acc p k) (SY.clmul 0x00 (prod1 h (outOf h p)) (wSY 4 k))) (SY.clmul 0x11 (prod1 h (outOf h p)) (wSY 4 k))

/-- **The factors of output `i`**: the first (`t = 0`) or the second. -/
def fac1 (h i t : Nat) : SY := if t = 0 then ext1 h 2 i else ext1 h 3 i

/-- Extension `i` of word `w` of cofactor `c`. -/
def ext2 (c w i : Nat) : SY := extendAt SY.xor (sbV.cofactors c w) i

/-- **Word `w` of row `p` after the second pass**, over the variables at its start. -/
def row2 (h p w : Nat) : SY :=
  let i := outOf h p
  SY.xor (SY.xor (sbV.acc p w) (SY.xor (SY.clmul 0x00 (sbV.factors i).1 (ext2 0 w i)) (SY.clmul 0x11 (sbV.factors i).1 (ext2 0 w i))))
    (SY.xor (SY.clmul 0x00 (sbV.factors i).2 (ext2 1 w i)) (SY.clmul 0x11 (sbV.factors i).2 (ext2 1 w i)))

/-- The slice of a word. -/
def laneI (b : Nat) : Fin 4 := ⟨b % 4, Nat.mod_lt _ (by decide)⟩

/-! ## The first pass -/

/-- The packs whose sums `b92` leaves in the frame's 32-byte slots from slot 19 on (`[]`: the slot is as at the cofactor loop). -/
def staged : List (List Nat) :=
  [[130, 138], [138, 142], [74, 78], [73, 77], [34, 38], [33, 37], [41, 45], [32, 36], [2, 6], [1, 5], [0, 4], [129, 137], [137, 141], [128, 132], [128, 136],
    [136, 140], [67, 71], [75, 79], [66, 70], [65, 69], [64, 68], [64, 72], [72, 76], [35, 39], [43, 47], [42, 46], [40, 44], [3, 7], [11, 15], [10, 14], [9, 13],
    [8, 12], [135, 143], [134, 142], [133, 141], [132, 140], [71, 79], [70, 78], [69, 77], [68, 76], [39, 47], [38, 46], [37, 45], [36, 44], [7, 15], [6, 14],
    [5, 13], [4, 12], [], [0, 4, 8, 12], [131, 135], [131, 139], [139, 143], [130, 134], [129, 133], [67, 75], [66, 74], [65, 73], [35, 43], [34, 42], [33, 41],
    [32, 40], [3, 11], [2, 10], [1, 9], [0, 8], [], [], [], [], [], [131, 135, 139, 143], [130, 134, 138, 142], [129, 133, 137, 141], [128, 132, 136, 140],
    [67, 71, 75, 79], [66, 70, 74, 78], [65, 69, 73, 77], [64, 68, 72, 76], [35, 39, 43, 47], [34, 38, 42, 46], [33, 37, 41, 45], [32, 36, 40, 44], [3, 7, 11, 15],
    [2, 6, 10, 14], [1, 5, 9, 13]]

/-- The frame's word `i` in the first pass. Words 4 to 27 and 32 to 55 are scratch. -/
def frame1 (h i : Nat) : Option Sym :=
  if (4 ≤ i ∧ i < 28) ∨ (32 ≤ i ∧ i < 56) then none
  else if i = 268 then some (lit16 h 0)
  else match (if 76 ≤ i then staged.getD (i / 4 - 19) [] else []) with
    | [] => some (frame91 h i)
    | p :: ps => some (ps.foldl (fun v q ↦ .bin .xor .W64 v (packSym h q (i % 4))) (packSym h p (i % 4)))

/-- Word `b` of the block before vector `m` of the first pass. -/
def block1 (h m b : Nat) : Sym :=
  if b < 2080 then
    if isSlot h (b / 16) && decide (b / 4 % 4 < 3) && decide (ord (outOf h (b / 16)) < m) then row1 h (b / 16) (b / 4 % 4) (laneI b) else .var (788 + b)
  else if b < 2720 then .var (788 + b)
  else if b < 3232 then cofSY h ((b - 2720) / 256) ((b - 2720) / 64 % 4) ((b - 2720) / 4 % 16) (laneI b)
  else if ord ((b - 3232) / 8) < m then fac1 h ((b - 3232) / 8) ((b - 3232) / 4 % 2) (laneI b) else .var (788 + b)

/-- What is known of the words before vector `m`. -/
def f1 (h m i : Nat) : Option Sym := if i < 788 then frame1 h i else some (block1 h m (i - 788))

/-- The registers before vector `m`. -/
def regs1 (h m : Nat) : List (Reg64 × Sym) :=
  baseRegs ++ [(.r14, .label jt0), (.rcx, .lit m), (.rsi, .lit (64 * m)), (.rdx, lit16 h (4 * m)), (.r8, .ptr 1 (3008 + 8192 * (h : Int))), (.rbx, .lit (56 + 64 * h)),
    (.r9, .lit (128 + h)), (.r10, .lit (8192 * h)), (.r11, .lit (64 * h))]

/-- **Before vector `m` of the first pass.** -/
def P1 (h m : Nat) : St := ⟨regs1 h m, [], f1 h m⟩

/-- After the cofactor loop. -/
def S92 (h : Nat) : St :=
  ⟨baseRegs ++ [(.r14, .label jt0), (.r10, .lit h)], [], fun i ↦ if i < 788 then some (frame91 h i) else some (block1 h 0 (i - 788))⟩

def need92 : List (Nat × Nat) := [(1, 1), (4, 24), (32, 24), (76, 224)]
def wr92 : List (Nat × Nat) := [(4, 24), (32, 24), (76, 193), (272, 68), (360, 60)]

/-- The rows and factors that vector `m` writes. -/
def rows1 (h m : Nat) : List (Nat × Nat) := (outs m).map fun i ↦ (788 + 16 * slot h i, 12)

/-- What vector `m` writes. -/
def wr1 (h m : Nat) : List (Nat × Nat) := (4, 24) :: (32, 24) :: (rows1 h m ++ (outs m).map fun i ↦ (4020 + 8 * i, 8))

/-- The frame's words that vector `m` reads. -/
def frameNeed (m : Nat) : List (Nat × Nat) :=
  if m < 4 then [(468 + 16 * m, 16), (532 + 16 * m, 16), (596 + 16 * m, 16), (724 + 16 * m, 16)]
  else if m = 4 then [(92, 8), (104, 16), (128, 4), (140, 4), (148, 12), (168, 4), (184, 4), (276, 4), (288, 8)]
  else if m = 5 then [(80, 12), (100, 4), (124, 4), (136, 4), (144, 4), (164, 4), (172, 12), (188, 16), (284, 4)]
  else if m = 6 then [(76, 4), (120, 4), (132, 4), (160, 4), (280, 4), (296, 44)]
  else if m = 7 then [(12, 12)]
  else [(1, 1), (268, 1), (272, 4), (360, 60)]

def need1 (h m : Nat) : List (Nat × Nat) := frameNeed m ++ (340, 12) :: rows1 h m

/-- The sums that each jump loads: the frame's 32-byte slot for each register. -/
def jumpV : List (RegMm × Nat) :=
  [(.mm3, 55), (.mm1, 56), (.mm6, 57), (.mm8, 58), (.mm11, 60), (.mm7, 62), (.mm9, 64), (.mm5, 65), (.mm14, 66), (.mm4, 54), (.mm0, 53), (.mm12, 52), (.mm2, 51)]

/-- **At the target of vector `m`'s jump**: vector 7's sums are in registers and scratch, the others load theirs. -/
def J1 (h m : Nat) : St :=
  ⟨regs1 h m, if m = 7 then jumpV.map fun p ↦ (p.1, (List.range 4).map fun j ↦ (frame1 h (4 * p.2 + j)).getD (.lit 0)) else [],
    fun i ↦ if m = 7 ∧ 12 ≤ i ∧ i < 24 then frame1 h (if i < 16 then 252 + (i - 12) else if i < 20 then 244 + (i - 16) else 236 + (i - 20)) else f1 h m i⟩

/-! ## The second pass -/

/-- The frame's word `i` in the second pass, at word `w` of the cofactors. -/
def frame2 (h w i : Nat) : Option Sym :=
  if i = 4 then (if w < 4 then some (.lit (w + 1)) else none)
  else if i = 1 ∨ i = 268 then some (lit16 h 0)
  else if i = 3 then some Stage.flagWord
  else if inRs [(0, 3), (28, 4), (56, 20), (340, 20), (420, 48)] i then some (.var i) else none

/-- Word `b` of the block before vector `n % 9` of word `n / 9`. -/
def block2 (h n b : Nat) : Sym :=
  if b < 2080 && isSlot h (b / 16) && decide (9 * (b / 4 % 4) + ord (outOf h (b / 16)) < n) then row2 h (b / 16) (b / 4 % 4) (laneI b) else .var (788 + b)

def f2 (h n i : Nat) : Option Sym := if i < 788 then frame2 h (n / 9) i else some (block2 h n (i - 788))

/-- The registers at the second pass's head. -/
def regs2 (h n : Nat) : List (Reg64 × Sym) :=
  baseRegs ++ [(.r10, .ptr 1 (2944 + 32 * ((n / 9 : Nat) : Int) + 8192 * (h : Int))), (.r14, .lit (64 * (n % 9))), (.rcx, .ptr 1 (23904 + 512 * ((n / 9 : Nat) : Int))),
    (.r11, .lit (56 + 64 * h)), (.r9, .lit (128 + h)), (.rbx, .ptr 1 (21760 + 512 * ((n / 9 : Nat) : Int))), (.r8, .ptr 1 (23808 + 512 * ((n / 9 : Nat) : Int))),
    (.rsi, .ptr 1 (32 * ((n / 9 : Nat) : Int))), (.r13, lit16 h (4 * (n % 9))), (.r12, .lit (n % 9))]

/-- **Before vector `n % 9` of word `n / 9` in the second pass.** -/
def P2 (h n : Nat) : St := ⟨regs2 h n, [], f2 h n⟩

/-- **At the end of the first pass**, at the second one's head. -/
def Q1 (h : Nat) : St := ⟨regs2 h 0, [], fun i ↦ if i = 4 then some (.lit 1) else f1 h 9 i⟩

/-- **At `b124`.** -/
def S124 (h : Nat) : St := ⟨baseRegs, [], f2 h 36⟩

/-- The rows' words that step `n` writes. -/
def rows2 (h n : Nat) : List (Nat × Nat) := (outs (n % 9)).map fun i ↦ (788 + 16 * slot h i + 4 * (n / 9), 4)

def wr2 (h n : Nat) : List (Nat × Nat) := (4, 1) :: rows2 h n

/-- What step `n` reads. -/
def need2 (h n : Nat) : List (Nat × Nat) :=
  (1, 1) :: (4, 1) :: (268, 1) :: (rows2 h n ++ (outs (n % 9)).map fun i ↦ (4020 + 8 * i, 8)) ++
    if n % 9 < 4 then [(3508 + 64 * (n / 9) + 16 * (n % 9), 16), (3764 + 64 * (n / 9) + 16 * (n % 9), 16)] else [(3508 + 64 * (n / 9), 64), (3764 + 64 * (n / 9), 64)]

/-! ## The segments' checks -/

/-- The directives of the targets of the jumps for vectors 4 to 7, in each pass. -/
def tgt : Nat → Nat → Nat
  | 0, j => [1392, 1413, 1434, 1476].getD j 0
  | _, j => [1779, 1830, 1793, 1812].getD j 0

/-- Their labels: `blk`'s, written out, because the kernel does not evaluate a number's text. -/
def tgtLabel : Nat → Nat → Label
  | 0, j => [".LSkipClmulSkipBlockClosure1_122", ".LSkipClmulSkipBlockClosure1_121", ".LSkipClmulSkipBlockClosure1_120", ".LSkipClmulSkipBlockClosure1_124"].getD j ""
  | _, j => [".LSkipClmulSkipBlockClosure1_142", ".LSkipClmulSkipBlockClosure1_141", ".LSkipClmulSkipBlockClosure1_139", ".LSkipClmulSkipBlockClosure1_138"].getD j ""

/-- The jump of table `t` through entry `j`. -/
def jumpTo (t j : Nat) : Step := .jmp (jtSym t j) (tgtLabel t j) (tgt t j)

/-- **Step `m` of the first pass.** -/
def step1Ok (h m : Nat) : Bool :=
  let e := if m = 8 then Q1 h else P1 h (m + 1)
  let j := if m = 8 then 1758 else 1336
  if 4 ≤ m ∧ m < 8 then segOk (P1 h m) 1336 [(204, 64)] [(12, 12)] (J1 h m) (tgt 0 (m - 4)) (jumpTo 0 (m - 4)) && segOk (J1 h m) (tgt 0 (m - 4)) (need1 h m) (wr1 h m) e j
  else segOk (P1 h m) 1336 (need1 h m) (wr1 h m) e j

/-- **Step `n` of the second pass.** -/
def step2Ok (h n : Nat) : Bool :=
  let e := if n = 35 then S124 h else P2 h (n + 1)
  let j := if n = 35 then 2012 else 1758
  if 4 ≤ n % 9 ∧ n % 9 < 8 then segOk (P2 h n) 1758 [] [] (P2 h n) (tgt 1 (n % 9 - 4)) (jumpTo 1 (n % 9 - 4)) && segOk (P2 h n) (tgt 1 (n % 9 - 4)) (need2 h n) (wr2 h n) e j
  else segOk (P2 h n) 1758 (need2 h n) (wr2 h n) e j

/-- The prologue's two parts. -/
def step90Ok (h : Nat) : Bool := segOk (S90 h) 701 (need90 h) ((3, 1) :: mid90) (S90m h) 851
def step90mOk (h : Nat) : Bool := segOk (S90m h) 851 ((352, 8) :: mid90) wr90m (S91 h) 1015

/-- The sums of packs. -/
def step92Ok (h : Nat) : Bool := segOk (S92 h) 1091 need92 wr92 (P1 h 0) 1336

end

end ProverX64V3Clmul.KeccakGkr.Skip
