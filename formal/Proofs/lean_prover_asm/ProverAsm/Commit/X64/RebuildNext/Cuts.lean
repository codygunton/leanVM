module

public import Elf.X64.Sym.Cfg.Got
public meta import Elf.X64.Sym.Cfg.Got

/-!
# `Rebuild::new`'s iterator: `next`'s cuts

The regions of every cut (`rs0`): `0` the frame (ghost `17`, 88 bytes: the callee's return slot, 24 bytes of locals from
offset 8, the six pushes from 32, the return address at 80); `1` the item (`5`, RDI); `2` the iterator (`4`, RSI);
`3` `malloc`'s GOT slot (`18`); `4` the counter (`20`); `5`, `6`, `7` the words `g`, `g` again and `rows` (`23`, `24`,
`25`). `5` to `7` and the slot are read-only. The words that point to `4` to `7` are known words of the iterator, so the
code's loads give pointers.

The other ghosts: `21` the slice's address, `22` its length, `26` the counter's value, `27` `g`, `28` `rows`; `29` the
first element, `30` `g mod 64`, `31` the element before, `32` the run's length; `34` the block; `35`, `36`, `38` the
words written to the iterator and to the counter; `37` the mask; `39` the elements done, `42` the loop's end.

The cuts: `c0` the entry, `c12` the slice is not empty, `c32` the run's loop, `c42` the run is known, `c60` after
`malloc`, `c80`, `c102` and `c118` the loops of sixteen elements, of four and of one. In a loop region `8` is the
elements read (read-only), region `9` those written.
-/

namespace ProverAsm.Commit.X64.RebuildNext

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

set_option Elab.async false

@[expose] public section

/-- The regions every cut has. -/
def rs0 : List (Nat × Nat) :=
  [(17, 88), (5, 48), (4, 48), (18, 8), (20, 8), (23, 8), (24, 8), (25, 8)]

/-- The label regions. -/
def labsAt : List (Label × Nat) := [(gotLabel "malloc", 3)]

/-- The words no step writes: the return address, the GOT slot, the iterator's pointers, `g` and `rows`. -/
def keepW : List Write :=
  [⟨0, 80, 8, .var 16⟩, ⟨3, 0, 8, .label "malloc"⟩, ⟨2, 16, 8, .ptr 5 0⟩, ⟨2, 24, 8, .ptr 4 0⟩, ⟨2, 32, 8, .ptr 6 0⟩,
    ⟨2, 40, 8, .ptr 7 0⟩, ⟨5, 0, 8, .var 27⟩, ⟨6, 0, 8, .var 27⟩, ⟨7, 0, 8, .var 28⟩]

/-- The words the first store changes: the slice and the counter. -/
def initW : List Write := [⟨2, 0, 8, .var 21⟩, ⟨2, 8, 8, .var 22⟩, ⟨4, 0, 8, .var 26⟩]

/-- The pushed registers. -/
def pushW : List Write :=
  [⟨0, 72, 8, .var 7⟩, ⟨0, 64, 8, .var 15⟩, ⟨0, 56, 8, .var 14⟩, ⟨0, 48, 8, .var 13⟩, ⟨0, 40, 8, .var 12⟩,
    ⟨0, 32, 8, .var 1⟩]

/-- The words after the stores: the slice, the counter, and the locals `g`, the range's end and its start. -/
def doneW : List Write :=
  [⟨2, 0, 8, .var 35⟩, ⟨2, 8, 8, .var 36⟩, ⟨4, 0, 8, .var 38⟩, ⟨0, 8, 8, .var 27⟩, ⟨0, 16, 8, .var 38⟩,
    ⟨0, 24, 8, .var 26⟩]

/-- `x + 8 i`, as the code's indexed operands give it. -/
def elt (x i : Nat) : Sym := .bin .add .W64 (.var x) (.bin .mul .W64 (.var i) (.lit 8))

/-- The entry. -/
def c0 : Cut2 where
  i := 0
  rs := rs0
  regs := [(.rsp, .ptr 0 80), (.rdi, .ptr 1 0), (.rsi, .ptr 2 0), (.rbx, .var 1), (.rbp, .var 7), (.r12, .var 12),
    (.r13, .var 13), (.r14, .var 14), (.r15, .var 15)]
  words := keepW ++ initW
  labels := labsAt
  ro := [3, 5, 6, 7]

def dirtyA : List (Nat × Nat × Nat) := [(0, 0, 80)]

/-- The slice is not empty: region `8` is its first element. -/
def c12 : Cut2 where
  i := 12
  rs := rs0 ++ [(21, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.rsi, .ptr 2 0), (.rax, .var 22)]
  words := keepW ++ initW ++ pushW
  aliases := [(.var 21, 8, 0)]
  dirty := dirtyA
  labels := labsAt
  ro := [3, 5, 6, 7, 8]
  ret := 114

/-- The run's loop: region `8` is the first element, region `9` element `i` (ghost `32`). -/
def c32 : Cut2 where
  i := 32
  rs := rs0 ++ [(21, 8), (33, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.rsi, .ptr 2 0), (.rax, .var 22), (.r12, .var 21), (.rbp, .var 29),
    (.rcx, .var 30), (.rdx, .var 31), (.r15, .var 32)]
  words := keepW ++ initW ++ pushW
  aliases := [(.var 21, 8, 0), (elt 21 32, 9, 0)]
  dirty := dirtyA
  labels := labsAt
  ro := [3, 5, 6, 7, 8, 9]
  ret := 114

/-- The run is known: its length is ghost `32`. -/
def c42 : Cut2 where
  i := 42
  rs := rs0
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.rsi, .ptr 2 0), (.rax, .var 22), (.r12, .var 21), (.rbp, .var 29),
    (.r15, .var 32)]
  words := keepW ++ initW ++ pushW
  dirty := dirtyA
  labels := labsAt
  ro := [3, 5, 6, 7]
  ret := 60

def dirtyB : List (Nat × Nat × Nat) := [(0, 0, 80), (2, 0, 16), (4, 0, 8)]

/-- The registers from `malloc` on. -/
def regB : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.rax, .var 34), (.r12, .var 21), (.rbp, .var 29), (.r15, .var 32)]

/-- After `malloc`. -/
def c60 : Cut2 where
  i := 60
  rs := rs0
  regs := regB ++ [(.r13, .ptr 7 0)]
  words := keepW ++ pushW ++ doneW
  dirty := dirtyB
  labels := labsAt
  ro := [3, 5, 6, 7]
  ret := 118

/-- A copy loop's cut: `n` bytes of elements read (region `8`) and written (region `9`). -/
def cL (i n : Nat) (rs : List (Reg64 × Sym)) (vs : List (RegMm × List Sym)) : Cut2 where
  i := i
  rs := rs0 ++ [(40, n), (41, n)]
  regs := regB ++ rs
  vregs := vs
  words := keepW ++ pushW ++ doneW
  aliases := [(elt 21 39, 8, 0), (elt 34 39, 9, 0)]
  dirty := dirtyB ++ [(9, 0, n)]
  born := [9]
  labels := labsAt
  ro := [3, 5, 6, 7, 8]

/-- The loop of sixteen elements. -/
def c80 : Cut2 := cL 80 128 [(.rcx, .var 37), (.rdx, .var 42), (.rsi, .var 39)]
  [(.mm0, [.var 37]), (.mm1, [.var 37, .var 37, .var 37, .var 37])]

/-- The loop of four elements. -/
def c102 : Cut2 := cL 102 32 [(.rcx, .var 37), (.rdx, .var 42), (.rsi, .var 39)]
  [(.mm0, [.var 37, .var 37, .var 37, .var 37])]

/-- The loop of one element. -/
def c118 : Cut2 := cL 118 8 [(.rcx, .var 37), (.rdx, .var 39)] []

/-- The cuts the walks stop at. -/
def cuts : List Nat := [12, 32, 42, 80, 102, 118]

end

end ProverAsm.Commit.X64.RebuildNext
