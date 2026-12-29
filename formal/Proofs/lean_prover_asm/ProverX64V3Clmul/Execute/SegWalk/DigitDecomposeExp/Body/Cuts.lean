module

public import ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Put.Cuts
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Start
public import ProverX64V3Clmul.Field.Inv.Ops
public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Cuts

/-!
# `walk::<Segment>`'s `DigitDecomposeExp` handler (x86-64), the loop's iteration: the cuts

One iteration of the digit loop is a `put` piece (`PutKit`) from the loop's head
(`.LBB520_753`, directive 4016, `hd`, a `PutKit.StartShape` cut): EBP `j`, the loop's words in the
frame (`Put.frameWords`, ghosts 51 to 59). The hint re-opened (`hH`, 4018, RAX the hint, its first
24 bytes region 2, ghost 57); `from = st + digit_bits · j` and `n >>> from` masked; past `127` or
the digit `0`, R13 `1` to `.LBB520_760` (4079, `pwE`, R13 the digit's word, ghost 30); else
`g_pow`'s loop (`.LBB520_757`, 4062, `pwH`, `GPowLoop.pow_run` over the cut `pw`: the frame and
the lookup `.LCPI520_0`), then `pwE`. From `pwE` `ensure(bb + j)` and the word at `192(%rsp)`
(`Put.ens`, 4091), the copy of `put` (`Put.put_run`) to `.LBB520_752` (`Put.exit`, 4012), `j + 1`:
the head again, or after the last digit `.LBB520_777` (the bits' base's `u32` at `808(%rsp)`) and
the hint loop's next hint (`fin`, 250).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Put (rs frameWords mkCut dirtyRs)

@[expose] public section

/-- The head's frame words: an offset from `R`, a ghost (`PutKit.StartShape`'s `fws`). -/
def fws : List (Nat × Nat) :=
  [(504, 51), (48, 52), (160, 53), (24, 54), (144, 55), (784, 56), (32, 57), (96, 58), (104, 59)]

/-- The words of the loop's cuts before the put: the loop's, the segment's (`PutKit.startSeg`). -/
def words : List Write := frameWords ++ PutKit.startSeg

/-- `.LBB520_753`, the loop's head: EBP `j` (ghost 50). -/
def hd : Cut2 := mkCut 4016 rs [(.rsp, .ptr 0 8), (.rbp, .var 50)] words

/-- Directive 4018, the hint (region 2, its first 24 bytes, ghost 57) read again: RAX its
address. -/
def hH : Cut2 :=
  mkCut 4018 (rs ++ [(57, 24)]) [(.rsp, .ptr 0 8), (.rbp, .var 50), (.rax, .var 57)] words
    [(.var 57, 2, 0)] (ro := [2])

/-- `.LBB520_757`, `g_pow`'s loop's bit test: EBP `j`, RDI the segment. -/
def pwH : Cut2 := mkCut 4062 rs [(.rsp, .ptr 0 8), (.rbp, .var 50), (.rdi, .ptr 1 0)] words

/-- `.LBB520_760`, the digit's word in R13 (ghost 30). -/
def pwE : Cut2 := { pwH with i := 4079, regs := pwH.regs ++ [(.r13, .var 30)] }

/-- The hint loop's next hint (250) after the last digit, the bits' base's `u32` at `808(%rsp)`
written. -/
def fin : Cut2 := mkCut 250 rs [(.rsp, .ptr 0 8)] frameWords (dirty := dirtyRs ++ [(0, 816, 820)])

/-- **`g_pow`'s loop's state** (`GPowLoop.PowWalks`'s `S0`): the frame (region 0) with the
constant `27` at `96(%rsp)`, the lookup (region 1, read-only, 16-aligned); RSP `R`, the other
registers free. -/
def pw : Cut2 where
  i := 4062
  rs := [(17, 2808), (23, 16)]
  regs := [(.rsp, .ptr 0 8)]
  words := [⟨0, 104, 8, .lit 27⟩, ⟨0, 112, 8, .lit 0⟩,
    ⟨1, 0, 8, .lit ProverX64V3Clmul.Field.Inv.spillLo⟩,
    ⟨1, 8, 8, .lit ProverX64V3Clmul.Field.Inv.spillHi⟩]
  aliases := []
  bounds := [alignFact 1 16]
  labels := [(FrameAddress.spillLabel, 1)]
  ro := [1]

/-- The jumps of the iteration's paths (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) :=
  [(4015, 4162), (4029, 4077), (4033, 4079), (4036, 4062), (4061, 4079), (4064, 4038),
    (4075, 4038), (4165, 250)] ++ Put.jt

end

end ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Body
