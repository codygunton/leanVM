module

public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.Call2
public import Bridge.ProverX64V3Clmul.Code.Ntt.OpeningsRebuildNext

/-!
# `Rebuild::new`'s coset iterator (`next`), x86v3clmul: the cuts

The function (`ProverAsm.Ntt.X64.RebuildNext`), by its cuts (`Elf.X64.Sym.Cfg.Cut2`). Its frame is
the 88 bytes from 80 below the entry's RSP (region 0): the call of `malloc`'s return slot at `0`,
the three locals at `8`, `16`, `24` (`g`, `next + L`, `next`), the six pushed registers from `32`,
the return address at `80`. The result at RDI (region 1), the iterator at RSI (region 2),
`malloc`'s GOT slot (region 3).

- `entry`: an empty slice returns `None`; else `scan`'s first state;
- `scan0` (directive 14, `L = 1` so far): one element left, the run is it; else `scan`;
- `scan` (`.LBB702_4`): the run's `i` first elements share the first's key (ghost 26 `i`, 25 the
  last, region 9 element `i`, by the alias `ptr + 8 i`); the next one does not, or the slice ends:
  the iterator advanced, `next` increased, the call of `malloc(8 L)`;
- `alloc` (after `malloc`): the block (ghost 30) and `L` (32), the copy by 16, 4 or 1 words;
- `copy16`, `copy4`, `copy1` (`.LBB702_16`, `_20`, `_12`): the words `idx` on (ghost 37) of the run
  (region 6 on, alias `ptr + 8 idx`) masked into the block (region 7, alias `blk + 8 idx`, born);
  the last writes the result and returns.

The slice, `g`, `rows` and the GOT slot are read-only regions (`Cut2.ro`): the closures' two `&g`
may be one address.
-/

namespace ProverAsm.Ntt.X64.RebuildNext

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The frame's size below the entry's RSP: the call's return slot, three locals, six pushes. -/
abbrev frameSize : Nat := 80

/-- The frame's words: the return address, the six pushed registers. -/
def frameWords : List Write :=
  [⟨0, 80, 8, .var 16⟩, ⟨0, 72, 8, .var Reg64.rbp.idx⟩, ⟨0, 64, 8, .var Reg64.r15.idx⟩,
    ⟨0, 56, 8, .var Reg64.r14.idx⟩, ⟨0, 48, 8, .var Reg64.r13.idx⟩, ⟨0, 40, 8, .var Reg64.r12.idx⟩,
    ⟨0, 32, 8, .var Reg64.rbx.idx⟩]

/-- `malloc`'s GOT slot (region 3) holds its label. -/
def gotWord : Write := ⟨3, 0, 8, .label "malloc"⟩

/-- The entry: the frame, the result at RDI, the iterator at RSI, `malloc`'s GOT slot. -/
def entry : Cut2 := Cut2.entryGot frameSize [(Reg64.rdi.idx, 48), (Reg64.rsi.idx, 48)] ["malloc"]

/-- The regions every cut has: the frame, the result, the iterator, the GOT slot. -/
def baseRs : List (Nat × Nat) := [(17, 88), (5, 48), (4, 48), (18, 8)]

/-- The iterator's targets: the slice's first word (ghost 19), `&g` (20), `&g` (21), `&mut next`
(22), `&rows` (23). -/
def itRs : List (Nat × Nat) := [(19, 8), (20, 8), (21, 8), (22, 8), (23, 8)]

/-- The iterator's words, as the regions' bases. -/
def itAliases : List (Sym × Nat × Int) :=
  [(.var 19, 4, 0), (.load 2 16 8, 5, 0), (.load 2 32 8, 6, 0), (.load 2 24 8, 7, 0),
    (.load 2 40 8, 8, 0)]

/-- The callee-saved registers the scan has not touched. -/
def keepScan : List (Reg64 × Sym) := [(.r13, .var Reg64.r13.idx), (.r14, .var Reg64.r14.idx)]

/-- Directive 14: one element in the run; RAX the slice's length (ghost 24), R12 its address. -/
def scan0 : Cut2 where
  i := 14
  rs := baseRs ++ itRs
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.rsi, .ptr 2 0), (.rax, .var 24), (.r12, .var 19),
    (.r15, .lit 1), (.rbp, .var Reg64.rbp.idx)] ++ keepScan
  words := frameWords ++ [gotWord]
  aliases := itAliases
  dirty := [(0, 32, 80)]
  labels := [(gotLabel "malloc", 3)]
  ro := [3, 4, 5, 6, 8]
  ret := 60

/-- The address of the slice's word `i` (ghost 26). -/
def addrI : Sym := mkAdd64 (.var 19) (mkBin .mul .W64 (.var 26) (.lit 8))

/-- `.LBB702_4`: the run's first `i` (ghost 26) elements share a key; RDX element `i - 1` (25), RCX
`g & 63` (27), RBP element `0` (28); region 9 element `i` (base ghost 29). -/
def scan : Cut2 := { scan0 with
  i := 32
  rs := baseRs ++ itRs ++ [(29, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.rsi, .ptr 2 0), (.rax, .var 24), (.r12, .var 19),
    (.r15, .var 26), (.rdx, .var 25), (.rcx, .var 27), (.rbp, .var 28)] ++ keepScan
  aliases := itAliases ++ [(addrI, 9, 0)]
  ro := [3, 4, 5, 6, 8, 9] }

/-- The regions after the call: the base ones, `&mut next` (region 4), `&rows` (5). -/
def allocRs : List (Nat × Nat) := baseRs ++ [(22, 8), (23, 8)]

/-- The frame's locals: `g` (ghost 33), `next + L` (34), `next` (35). -/
def localWords : List Write := [⟨0, 8, 8, .var 33⟩, ⟨0, 16, 8, .var 34⟩, ⟨0, 24, 8, .var 35⟩]

/-- The iterator's slice and `next` as the scan leaves them: the address `ptr + 8 L` (ghost 42), the
length `len - L` (43), `next + L` (34). -/
def itWords : List Write := [⟨2, 0, 8, .var 42⟩, ⟨2, 8, 8, .var 43⟩, ⟨4, 0, 8, .var 34⟩]

/-- What the cuts from the call on have written: the frame, the iterator's slice, `next`. -/
def allocDirty : List (Nat × Nat × Nat) := [(0, 0, 80), (2, 0, 16), (4, 0, 8)]

/-- After `malloc`: RAX the block (ghost 30), R14 `8 L` (31), R15 `L` (32), RBP element `0` (28),
R13 `&rows` (41). -/
def alloc : Cut2 where
  i := 60
  rs := allocRs
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.rax, .var 30), (.r12, .var 19), (.r13, .var 41),
    (.r14, .var 31), (.r15, .var 32), (.rbp, .var 28)]
  words := frameWords ++ [gotWord] ++ localWords ++ itWords
  aliases := [(.var 41, 5, 0)]
  dirty := allocDirty
  labels := [(gotLabel "malloc", 3)]
  ro := [3, 5]
  ret := 118

/-- The address of word `idx` (ghost 37) from base ghost `b`. -/
def idx8 (b : Nat) : Sym := mkAdd64 (.var b) (mkBin .mul .W64 (.var 37) (.lit 8))

/-- The copy loops' registers: index register `ir` (ghost 37). -/
def copyRegs (ir : Reg64) : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.rax, .var 30), (.r12, .var 19), (.r15, .var 32),
    (.rbp, .var 28), (ir, .var 37)]

/-- The mask `2^g - 1` (ghost 36) in four lanes. -/
def mask4 : List Sym := [.var 36, .var 36, .var 36, .var 36]

/-- A copy loop's head over chunks of `w` bytes: the run's chunk (region 6, base ghost 38) and the
block's (region 7, born, base ghost 39). -/
def copyCut (i w : Nat) (ir : Reg64) (vregs : List (RegMm × List Sym)) : Cut2 where
  i := i
  rs := allocRs ++ [(38, w), (39, w)]
  regs := copyRegs ir
  vregs := vregs
  words := frameWords ++ [gotWord] ++ localWords ++ itWords
  aliases := [(idx8 19, 6, 0), (idx8 30, 7, 0)]
  dirty := allocDirty
  labels := [(gotLabel "malloc", 3)]
  ro := [3, 5, 6]
  born := [7]

/-- `.LBB702_16`: 16 words a pass, RDX the limit `L & -16` (ghost 40), RCX the mask. -/
def copy16 : Cut2 :=
  let c := copyCut 80 128 .rsi [(.mm1, mask4), (.mm0, [.var 36])]
  { c with regs := (.rdx, .var 40) :: (.rcx, .var 36) :: c.regs }

/-- `.LBB702_20`: 4 words a pass, RDX the limit `L & -4` (ghost 40), RCX the mask. -/
def copy4 : Cut2 :=
  let c := copyCut 102 32 .rsi [(.mm0, mask4)]
  { c with regs := (.rdx, .var 40) :: (.rcx, .var 36) :: c.regs }

/-- `.LBB702_12`: a word a pass, RCX the mask. -/
def copy1 : Cut2 :=
  let c := copyCut 118 8 .rdx []
  { c with regs := (.rcx, .var 36) :: c.regs }

/-- The cuts of the walks. Directive 109 starts the call of `panic_fmt`, which the scan's conditions
exclude: a cut there ends the scan's walks before a call whose return address is not the cut's. -/
def cuts : List Nat := [14, 32, 60, 80, 102, 109, 118]

/-! ## The edges' ghosts -/

/-- `entry` to `scan0`: the iterator's words. -/
def σEntry : List (Nat × Sym) :=
  [(19, .load 2 0 8), (20, .load 2 16 8), (21, .load 2 32 8), (22, .load 2 24 8),
    (23, .load 2 40 8), (24, .load 2 8 8)]

/-- `scan0` to `scan`: element `1` next, element `0` the last. -/
def σScan0 : List (Nat × Sym) :=
  [(25, .load 4 0 8), (26, .lit 1), (27, .bin .and .W32 (.load 5 0 8) (.lit 63)),
    (28, .load 4 0 8), (29, mkAdd64 (.var 19) (.lit 8))]

/-- `scan` to itself: element `i + 1` next. -/
def σScan : List (Nat × Sym) :=
  let i1 : Sym := .bin .add .W64 (.var 26) (.lit 1)
  [(25, .load 9 0 8), (26, i1), (29, mkAdd64 (.var 19) (mkBin .mul .W64 i1 (.lit 8)))]

/-- A call of `malloc` to `alloc`, from a leaf with element `0` in `e0`, `L` in R15 (`len`), `8 L` in
R14 (`len8`): the locals, the iterator's new words, `&rows`. -/
def σCall (e0 len len8 : Sym) : List (Nat × Sym) :=
  [(28, e0), (31, len8), (32, len), (33, .load 6 0 8),
    (34, mkBin .add .W64 len (.load 7 0 8)), (35, .load 7 0 8), (41, .load 2 40 8),
    (42, mkAdd64 (.var 19) len8), (43, mkBin .sub .W64 (.var 24) len)]

/-- The chunks at index `i`: the run's and the block's. -/
def σChunks (i : Sym) : List (Nat × Sym) :=
  [(37, i), (38, mkAdd64 (.var 19) (mkBin .mul .W64 i (.lit 8))),
    (39, mkAdd64 (.var 30) (mkBin .mul .W64 i (.lit 8)))]

/-- The mask, from `&rows`. -/
def maskSym : Sym := .bin .sub .W64 (.load 5 0 8) (.lit 1)

end

end ProverAsm.Ntt.X64.RebuildNext
