module

public import ProverX64V3Clmul.Whir.ChunkWalk.Bounds
public import Bridge.ProverX64V3Clmul.Code.Whir.Closure1Closure0Closure02
public import Elf.X64.Sym.WalkCmd

/-!
# `induce_basis`' outputs: the trampoline's cuts

For each chunk `t` of the claim (`cH`) the code counts the chunks (`cD`, `cQ`), finds the chunk's bounds (`cC`), and divides the length of `low` by the padded
number of queries (`cE64`, `cE32`, `cR`). Then each output `d` (`cO`) is the dot of the chunk's row of `packed` with row `d` of `low`: one step of the loop
`cI` adds the eight products of a group to three accumulators of `256` bits, which are reduced after the last group. `cX` is the epilogue.

The frame (region `0`) has `72` bytes below the return address: `24` of locals, the first `stop`, and six pushes.

Ghosts: `18` the product's table; `20` to `22` the environment, its `e` and the view; `23` to `25` the buffer, the width, the length; `26`, `27` the closure
and its captures; `28` to `31` the vector `low`, the padded number of queries, the vector `packed`, the number of groups; `32`, `33` `low`'s buffer and length;
`34` the padded number; `35`, `36` `packed`'s buffer and length; `37` the number of groups. Then `50` the chunk, `51` its first output, `52` the outputs left
by the bounds, `53` the row of `low` (`32` bytes in), `54` the output, `55` the row of `packed` (`160` bytes in), `56`, `57` the group's entries of `low` and
its pack, `58` the output's place, `59` the chunk's offset in `packed`, `62`, `63` the numbers of groups and of outputs, `64` the groups left, `65`, `66` the
places of the pack and of the entries, and from `70` on the accumulators' lanes.
-/

namespace ProverX64V3Clmul.Whir.InduceBasis

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.ChunkWalk
open ProverAsm.Field.Lanes (tab0 tab1 tabV)

@[expose] public section

/-- **What every cut has.** -/
def L : Lay where
  F := 72
  ro := [(20, 8), (21, 16), (22, 24), (26, 8), (27, 32), (28, 24), (29, 8), (30, 24), (31, 8), (18, 16)]
  labs := [(".LCPI687_0", 10)]
  words := [⟨1, 0, 8, .ptr 2 0⟩, ⟨2, 0, 8, .ptr 4 0⟩, ⟨2, 8, 8, .ptr 3 0⟩, ⟨3, 0, 8, .var 23⟩, ⟨3, 8, 8, .var 24⟩, ⟨3, 16, 8, .var 25⟩,
    ⟨4, 0, 8, .ptr 5 0⟩, ⟨5, 0, 8, .ptr 6 0⟩, ⟨5, 8, 8, .ptr 7 0⟩, ⟨5, 16, 8, .ptr 8 0⟩, ⟨5, 24, 8, .ptr 9 0⟩,
    ⟨6, 8, 8, .var 32⟩, ⟨6, 16, 8, .var 33⟩, ⟨7, 0, 8, .var 34⟩, ⟨8, 8, 8, .var 35⟩, ⟨8, 16, 8, .var 36⟩, ⟨9, 0, 8, .var 37⟩,
    ⟨10, 0, 8, .lit tab0⟩, ⟨10, 8, 8, .lit tab1⟩]
  N := 40

/-- The caller's registers and the return address, in the frame. -/
def pushW : List Write :=
  [⟨0, 72, 8, .var 16⟩, ⟨0, 64, 8, .var 7⟩, ⟨0, 56, 8, .var 15⟩, ⟨0, 48, 8, .var 14⟩, ⟨0, 40, 8, .var 13⟩, ⟨0, 32, 8, .var 12⟩, ⟨0, 24, 8, .var 1⟩]

def cE : Cut2 := L.entry [(.var 5, 1, 0)] [alignFact 10 16]

/-- The words of the loop over the chunks: `stop`. -/
def loopW : List Write := pushW ++ [⟨0, 0, 8, .var 3⟩]

def tabR : List (RegMm × List Sym) := [(.mm1, tabV)]

/-- The registers of the loop over the chunks. -/
def loopR : List (Reg64 × Sym) := [(.rsp, .ptr 0 0), (.rsi, .var 50), (.r10, .ptr 2 0), (.r11, .var 59)]

/-- **A chunk's start.** -/
def cH : Cut2 := L.cut 24 [] none loopR tabR loopW

/-- The registers of the chunk's bounds. -/
def divR : List (Reg64 × Sym) := loopR ++ [(.rdi, .ptr 4 0), (.r8, .ptr 3 0), (.r9, .var 25), (.rbx, .var 24)]

/-- **Before a division** of the length by the width, of 64 or 32 bits. -/
def cD64 : Cut2 := L.cut 37 [] none (divR ++ [(.rax, .var 25), (.rdx, .lit 0)]) tabR loopW
def cD32 : Cut2 := L.cut 56 [] none (divR ++ [(.rax, .un .trunc .W32 (.var 25)), (.rdx, .lit 0)]) tabR loopW

/-- **After a division.** -/
def cQ (i : Nat) : Cut2 := L.cut i [] none (divR ++ [(.rax, .var 60), (.rdx, .var 61)]) tabR loopW

/-- **The chunk's bounds.** -/
def cC : Cut2 := L.cut 42 [] none divR tabR loopW

/-- The registers around the division of `low`'s length. -/
def rowR : List (Reg64 × Sym) := loopR ++ [(.rdi, .ptr 5 0), (.rbx, .var 51), (.r9, .var 52), (.r14, .var 34), (.r15, .var 32)]

/-- **Before the division** of `low`'s length by the padded number, of 64 or 32 bits. -/
def cE64 : Cut2 := L.cut 78 [] none (rowR ++ [(.rax, .var 33), (.rdx, .lit 0)]) tabR loopW
def cE32 : Cut2 := L.cut 87 [] none (rowR ++ [(.rax, .un .trunc .W32 (.var 33)), (.rdx, .lit 0)]) tabR loopW

/-- **After it.** -/
def cR (i : Nat) : Cut2 := L.cut i [] none (rowR ++ [(.rax, .var 60), (.rdx, .var 61)]) tabR loopW

/-- The registers of the loop over a chunk's outputs. -/
def outR : List (Reg64 × Sym) :=
  loopR ++ [(.rbx, .var 51), (.r9, .var 63), (.r14, .bin .shl .W64 (.var 34) (.lit 3)), (.r15, .var 53), (.rax, .var 55), (.r12, .var 62)]

/-- **An output's start.** -/
def cO : Cut2 := L.cut 121 [] none (outR ++ [(.rdx, .var 54)]) tabR loopW

/-- Lane `j` of accumulator `l`. -/
def aS (l j : Nat) : Sym := .var (70 + 4 * l + j)

/-- The three accumulators. -/
def accV (f : Nat → Nat → Sym) : List (RegMm × List Sym) :=
  [(.mm4, (List.range 4).map (f 0)), (.mm3, (List.range 4).map (f 1)), (.mm2, (List.range 4).map (f 2))]

/-- The output's place. -/
def outS (d : Sym) : Sym := .bin .add .W64 (.var 51) (.bin .mul .W64 (.bin .add .W64 d (.bin .mul .W64 d (.lit 2))) (.lit 8))

/-- **A group's start**: region `11` the pack, region `12` its entries of `low`, region `13` the output. -/
def cI : Cut2 :=
  L.cut 129 [(65, 192), (66, 64)] (some (58, 24)) (outR ++ [(.rdx, .var 54), (.rdi, .var 57), (.r8, .var 56), (.r13, .var 64)]) (tabR ++ accV aS) loopW
    [(.var 57, 11, 160), (.var 56, 12, 32), (outS (.var 54), 13, 0)]

/-- **The epilogue.** -/
def cX : Cut2 := L.cut 252 [] none [(.rsp, .ptr 0 0)] [] pushW

/-- The cuts' directives. -/
def cuts : List Nat := [24, 37, 38, 42, 56, 57, 61, 78, 79, 87, 88, 121, 129, 203, 252, 262, 269, 275, 280, 289]

end

end ProverX64V3Clmul.Whir.InduceBasis
