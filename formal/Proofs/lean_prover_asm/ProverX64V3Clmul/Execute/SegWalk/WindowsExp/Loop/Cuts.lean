module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import ProverX64V3Clmul.Execute.SegWalk.WindowsExp.Put.Cuts
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Setup
public import ProverX64V3Clmul.Execute.SegWalk.WindowsExp.Obs.Cuts

/-!
# `walk::<Segment>`'s `WindowsExp` handler (x86-64), the windows' loop: the cuts

`for i in 0..count { put(bb + pos + i, g^window(i)) }`, `g_pow` and `Machine::put` inlined, from
its head `.LBB520_467` (directive 2696) back to it through `.LBB520_466` (2690), or to the hint
loop's next hint (250) after the last window. One iteration is a `put` piece (`PutKit`), its cuts
`WindowsExp.Put`'s from `ensure`'s end, and these:

- `2696` (`head`): `i` at `24(%rsp)`, the hint at `32`, the word's lanes at `48`, `56` and in RBP,
  the bits' base at `144`, `count` at `160`; the hint and the product's lookup as regions 2, 3;
- `2708` (`bitsH`, `.LBB520_469`): the window's bits' loop, RDX `start + width · i`, ESI `j`, RAX
  the window's first `j` bits, ECX `width`; the bit `start + width · i + j` read from the word's
  copy at `192(%rsp)` (its lane below `3`; the bound's panic at 10600 is dead);
- `2758` (`powH`, `.LBB520_474`): `g_pow`'s loop, as `Log2Ceil.Pow.powH` (RAX, RCX the exponent,
  RDX the base, R14 the result);
- `2780` (`start`, `.LBB520_478`): the window's power in R14, `pos` in R12; the end of the window's
  part, a piece over the handler's context (its cuts from `head` to `start`, ghosts as at the
  handler's entry). `pstart`, the same directive, the entry of the put's piece over the context
  there, then `ensure(t)` to `Put.ens`;
- `2690` (`Put.exit`): `put` done; `i + 1` at `24(%rsp)`, to the head (`next`) or, past `count`,
  the bits' base at `812(%rsp)` and the next hint (`exitN`, 250); `i + 1` at `next` (ghost 63).

The loop's ghosts (`Put.Cuts`): `i` (50), the word's lanes (51, 52, 53), the bits' base (54),
`count` (55), the hint (56); the hint's `start` (57), `width` (58), `pos` (59); the lookup (69);
in the bits' loop
`start + width · i` (60), `j` (61), the window's first `j` bits (62); in `g_pow`'s loop the
exponent (24, 25), the base (26), the result (28).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.WindowsExp.Loop

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The frame (ghost 17), the segment (ghost 20). -/
abbrev rs : List (Nat × Nat) := Put.rs

/-- With the hint's 32 bytes (ghost 56) as region 2 and the product's lookup `.LCPI520_0` (ghost
69) as region 3. -/
def rsL : List (Nat × Nat) := Put.rs ++ [(56, 32), (69, 16)]

/-- The product's lookup's label. -/
def spillLabel : Label := ".LCPI520_0"

/-- The hint's `pos` (ghost 59), `start` (57), `width` (58); the lookup's lanes. -/
def roWords : List Write :=
  [⟨2, 8, 4, .var 59⟩, ⟨2, 12, 4, .var 57⟩, ⟨2, 16, 4, .var 58⟩,
    ⟨3, 0, 8, .lit ProverX64V3Clmul.Field.Inv.spillLo⟩,
    ⟨3, 8, 8, .lit ProverX64V3Clmul.Field.Inv.spillHi⟩]

/-- The put's words: `Put.frameWords`, the segment's `used`, own ranges and page table. -/
def words : List Write := Put.frameWords ++ ⟨1, 248, 8, .var 44⟩ :: Put.segWords

/-- A `u32` ghost, as the code reads it from the hint. -/
abbrev u32v (j : Nat) : Sym := .un (.bytes 0 4) .W64 (.var j)

/-- The bit's index, `start + width · i + j` (ghosts 60, 61). -/
def idxS : Sym := .un .trunc .W32 (.bin .add .W64 (.var 60) (.var 61))

/-- The bit's lane, `idx >> 6`. -/
def laneS : Sym := .bin .shr .W32 idxS (.lit 6)

/-- A cut of the window's part at `i` (a piece over the handler's context: its dirty ranges the
handler's), over the frame, the segment, the hint and the lookup. -/
def mkCutL (i : Nat) (regs : List (Reg64 × Sym)) (bounds : List (Sym × Nat) := []) : Cut2 where
  i := i
  rs := rsL
  regs := regs ++ [(.r15, .var 15)]
  words := Put.frameWords ++ roWords
  aliases := [(.var 56, 2, 0)]
  bounds := bounds ++ [alignFact 3 16]
  labels := [(spillLabel, 3)]
  dirty := Obs.dirtyRs
  ro := [2, 3]

/-- A cut of the loop at `i` over the frame and the segment. -/
def mkCut (i : Nat) (regs : List (Reg64 × Sym)) (ws : List Write)
    (dirty : List (Nat × Nat × Nat) := Put.dirtyRs) : Cut2 where
  i := i
  rs := rs
  regs := regs ++ [(.r15, .var 15)]
  words := ws
  dirty := dirty

/-- `.LBB520_467`, the loop's head: RBP the word's third lane. -/
def head : Cut2 := mkCutL 2696 [(.rsp, .ptr 0 8), (.rbp, .var 53)]

/-- `.LBB520_469`, the window's bits' loop: RDX `start + width · i` (ghost 60), ESI `j` (61), RAX
the window's first `j` bits (62), ECX `width`, R9 the segment. -/
def bitsH : Cut2 :=
  mkCutL 2708 [(.rsp, .ptr 0 8), (.rbp, .var 53), (.rdx, .var 60), (.rsi, .var 61),
      (.rax, .var 62), (.rcx, u32v 58), (.r9, .ptr 1 0)]
    (PutKit.aligned [56, 200] ++ [(laneS, 3)])

/-- `.LBB520_474`, `g_pow`'s loop: RAX, RCX the exponent (ghosts 24, 25), RDX the base (26), R14
the result (28), R12 `pos`, R9 the segment. -/
def powH : Cut2 :=
  mkCutL 2758 [(.rsp, .ptr 0 8), (.rbp, .var 53), (.rax, .var 24), (.rcx, .var 25),
    (.rdx, .var 26), (.r14, .var 28), (.r12, u32v 59), (.r9, .ptr 1 0)]

/-- `.LBB520_478` in the window's part: the window's power in R14 (ghost 28), `pos` in R12, the
segment in R9. -/
def start : Cut2 :=
  mkCut 2780 [(.rsp, .ptr 0 8), (.rbp, .var 53), (.r12, u32v 59), (.r14, .var 28),
    (.r9, .ptr 1 0)] Put.frameWords (dirty := Obs.dirtyRs)

/-- `.LBB520_478`, the put's entry (a piece over the context there): the value's first lane in R14
(ghost 30), `pos` in R12, the segment in R9. -/
def pstart : Cut2 :=
  mkCut 2780 [(.rsp, .ptr 0 8), (.rbp, .var 53), (.r12, u32v 59), (.r14, .var 30),
    (.r9, .ptr 1 0)] words

/-- Where an iteration writes past `put`: `i + 1` at `24(%rsp)`, the bits' base at `812`. -/
def dirtyN : List (Nat × Nat × Nat) := Put.dirtyRs ++ [(0, 32, 40), (0, 820, 824)]

/-- The head again: `i + 1` at `24(%rsp)` (ghost 63). -/
def next : Cut2 :=
  mkCut 2696 [(.rsp, .ptr 0 8), (.rbp, .var 53)] [⟨0, 32, 8, .var 63⟩] (dirty := dirtyN)

/-- The next hint (250). -/
def exitN : Cut2 := mkCut 250 [(.rsp, .ptr 0 8)] [] (dirty := dirtyN)

/-- The jumps of the loop (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) :=
  [(2695, 2870), (2700, 2773), (2716, 10600), (2724, 2708), (2728, 2778), (2732, 2758),
    (2757, 2780), (2760, 2734), (2771, 2734), (2777, 2780), (2873, 250)]

end

end ProverX64V3Clmul.Execute.SegWalk.WindowsExp.Loop
