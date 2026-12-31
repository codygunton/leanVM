module

public import ProverAsm.Keccak.X64.HashMany.PartStep
public import ProverAsm.Keccak.X64.HashMany.PartWordDefs
public meta import ProverAsm.Keccak.X64.HashMany.PartWordDefs

/-!
# The padding: its walks and closed checks

From the padding's head (`padW w`, `.LBB203_65`, R13 the literal `32 w`) the code XORs the padding
lane into lane `w` (YMM0) and stores it, XORs the end bit into lane 16, loads the lanes into the
loop's places (`inLoc`) and their column parities into `parReg`, sets up the next group's
registers and reaches the last block's loop (`tlC`, `.LBB203_66`). The cut there has the group's
128 bytes of `out` as a new region 11 (ghost 33), which the frame's word at `424` points to: the
loop's output (`startA`'s region 6).

- `pad_ok`: each word's one-leaf walk, its edge, its lanes (`expT`) and parities.
-/

namespace ProverAsm.Keccak.X64.HashMany

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Statement ProverAsm.Statement.Keccak
open ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- The regions at the last block's loop: the partial word's, then the group's 128 bytes of `out`. -/
def tlRs : List (Nat × Nat) := pwRs ++ [(33, 128)]

/-- The registers at the last block's loop: the round constants' table and counter, the next
group's `out` (RAX), index (RDI) and bytes left (R14). -/
def tlRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 9 0), (.rbp, .ptr 0 40), (.rax, .bin .add .W64 (.lit 128) (.var 33)),
    (.rbx, .bin .mul .W64 (.var 3) (.lit 4)), (.rcx, .lit 8), (.rdx, .label rcLabel), (.rsi, .var 4),
    (.rdi, .bin .add .W64 (.var 30) (.lit 1)), (.r8, .var 3), (.r11, .var 31),
    (.r14, .bin .add .W64 (.lit 18446744073709551488) (.var 32))]

/-- The frame's words at the last block's loop, the word at `424` the group's `out`. -/
def tlWords : List Write :=
  (frameC.words ++ slotWords ++ splatWords ++ groupWords).map fun w =>
    if w.r == 9 && w.off == 424 then ⟨9, 424, 8, .ptr 11 0⟩ else w

/-- **The last block's loop** (`.LBB203_66`). -/
def tlC : Cut2 where
  i := 1072
  rs := tlRs
  regs := tlRegs
  words := tlWords
  bounds := frameC.bounds
  aliases := [(.ptr 9 (-8), 10, 0)]
  dirty := [(0, 0, 48), (9, 0, 3136), (10, 0, 8)]
  labels := frameC.labels
  ro := frameC.ro
  born := [10]

/-- Lane `i` of state `j` at the loop, word `w` the partial word's: the lanes `90 + j` with the
padding lane at `w`, the end bit at `16`, the tail's lanes elsewhere. -/
def expT (w i j : Nat) : Sym :=
  let b := if i = w then .bin .xor .W64 (.var (90 + j)) padS else .var (200 + 4 * i + j)
  if i = 16 then .bin .xor .W64 (.lit 9223372036854775808) b else b

/-- The padding's walk, word `w`: one leaf, at the loop. -/
def padWalk (w : Nat) : Option (List Leaf) := run code (jumpTable code) [1072] 994 (padW w).S

/-- The padding's walk `l`, word `w`: its leaf at the loop, the edge, the lanes and parities. -/
def padOk (w : Nat) (l : List Leaf) : Bool :=
  l.all (fun lf => lf.stop == .at 1072 && lf.S == leafSt l (.at 1072)) &&
    edgeOkF 18 [] (padW w) tlC 11 (leafSt l (.at 1072)) pwLim &&
    lanesChk (leafSt l (.at 1072)) (expT w) inLoc && parChk (leafSt l (.at 1072)) (expT w) parReg

/-- `startA`'s regions in `tlC`'s: the frame, the round constants, the two masks, the last two
round constants, the group's `out`. -/
def πT : List Nat := [9, 2, 3, 4, 6, 7, 11]

end

end ProverAsm.Keccak.X64.HashMany
