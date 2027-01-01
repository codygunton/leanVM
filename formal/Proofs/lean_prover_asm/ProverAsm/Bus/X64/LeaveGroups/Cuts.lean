module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Bus.QuaternaryLayerStateLeaveGroups
public import Bridge.ProverAsm.Statement.Bus.Layout

/-!
# `QuaternaryLayerState::leave_groups`' cuts

`leave_groups(&mut self)` of the pinned `x86v3clmul` tier, as the ingested code
`ProverX64V3Clmul.Bus.QuaternaryLayerStateLeaveGroups.code` (293 directives). With `n` groups (the word `40` of the
state) it returns at once when `n = 0`; else it allocates the rows (`malloc(1536 n)`, `64 n` scalars), zeroes them
(`memset` and the last 24 bytes), and for each group `g` either writes its 64 rows as the identity (the runs
`ones` cover its sixteen rows: a binary search for the last run starting at or before `16 g`, `.LBB397_5`) or
copies its eight `F192x8`s' lanes to rows `64 g + j + 8 p` (`.LBB397_9`); then it frees the old rows, the groups and
the spare buffer and stores the new rows and two empty `Vec`s (dangling `64`).

The frame (region 0): six pushes, 200 bytes of locals and the callees' return slot, 256 bytes below the return
address, RSP 8 above its base. The local area's words (offsets of RSP): 8 the state, 16 the group `g`, 24 the groups' buffer, 32 the rows' block plus
`1360 + 1536 g`, 40 `64 g`, 48 the block plus `1536 g`, 56 the groups' end, 64 and 72 the `ones`' length and
buffer; 80 to 192 a group's spilled words.

Regions every cut has: 0 the frame, 1 the state (104 bytes, at RDI), 2 to 4 the GOT slots of `malloc`, `free`
and `memset`, 5 `F192::ONE` (24 bytes, read-only, at its label); a cut's own from 6.

The cuts, with their directives:

- `entry` (0); `pm` (22) after `malloc`, `hErr` (280) its failure (`handle_error`, a refused allocation); `ms` (31) after
  `memset`, the block's last 24 bytes region 6;
- `h` (55): group `g`'s head;
- `bs` (73), `b6` (82), `b8` (88): the binary search's loads, each run region 6 at the address the code forms;
- `cp` (95): copy `j` of group `g`, the rows it writes region 6 (1368 bytes from row `64 g + j`), the `F192x8` it
  reads region 7;
- `on` (213): four identity rows, region 6;
- `fr` (228), `f1` (234), `f2` (236), `f2r` (243), `f3` (244), `f3r` (252): the frees and the stores;
- `pan` (266, 272, 274): the bound checks' panics, which no run reaches.

Ghosts: 22 `n`, 23 the groups' buffer, 24 the `ones`' buffer, 25 their length, 26 the block, 28 its bytes `1536 n`,
29 its scalars `64 n`, 27 `g`, 31 group `g`'s address, 32 to 35 the words 32 to 56, 36 `16 g`; the search's 37
(the low end before the step), 38 (the size), 40 (the half), 41 (the low end), 42 (its offset), 43 (the run's
offset), 44 (`16 g + 16`), 39 the run's address; the copy's 50 (`184 + 192 j`), 51 (`64 g + j`), 52 the rows it writes, 53 the
`F192x8`; the identity's 54 (the offset in the group), 55 the rows.
-/

namespace ProverAsm.Bus.X64.LeaveGroups

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.QuaternaryLayerStateLeaveGroups

@[expose] public section

/-- The runtime's functions the code calls through their GOT slots. -/
def gots : List Label := ["malloc", "free", "memset"]

/-- The label regions: the GOT slots and `F192::ONE`. -/
def labRs : List (Label × Nat) := gotLabs gots ++ [(ProverAsm.Statement.Bus.oneLabel, 24)]

/-- `F192::ONE`'s words (region 5). -/
def oneW : List Write := [⟨5, 0, 8, .lit 1⟩, ⟨5, 8, 8, .lit 0⟩, ⟨5, 16, 8, .lit 0⟩]

/-- The GOT slots' words and `F192::ONE`'s. -/
def labW : List Write := gotWords 1 gots ++ oneW

/-- The entry: the frame, the state, the label regions; `malloc` returns to 22. -/
def entry : Cut2 := Cut2.entry 256 [(5, 104)] labRs labW 22 [2, 3, 4, 5]

/-- The pushed registers and the return address, in the frame. -/
def pushW : List Write :=
  [⟨0, 256, 8, .var 16⟩, ⟨0, 248, 8, .var 7⟩, ⟨0, 240, 8, .var 15⟩, ⟨0, 232, 8, .var 14⟩,
    ⟨0, 224, 8, .var 13⟩, ⟨0, 216, 8, .var 12⟩, ⟨0, 208, 8, .var 1⟩]

/-- The regions every cut has. -/
def baseRs : List (Nat × Nat) := [(17, 264), (5, 104), (18, 8), (19, 8), (20, 8), (21, 24)]

/-- The label regions' indices. -/
def labs : List (Label × Nat) :=
  [(gotLabel "malloc", 2), (gotLabel "free", 3), (gotLabel "memset", 4), (ProverAsm.Statement.Bus.oneLabel, 5)]

/-- The state and the `ones`, in the local area. -/
def stW : List Write := [⟨0, 16, 8, .ptr 1 0⟩, ⟨0, 72, 8, .var 25⟩, ⟨0, 80, 8, .var 24⟩]

/-- The group loop's words. -/
def grpW : List Write :=
  stW ++ [⟨0, 24, 8, .var 27⟩, ⟨0, 32, 8, .var 23⟩, ⟨0, 40, 8, .var 32⟩, ⟨0, 48, 8, .var 33⟩,
    ⟨0, 56, 8, .var 34⟩, ⟨0, 64, 8, .var 35⟩]

/-- A cut after the entry: RSP 8 above the frame's base (the callees' return slot); the regions `rs` from 6. -/
def cut (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (rs : List (Nat × Nat) := [])
    (al : List (Sym × Nat × Int) := []) (ro born : List Nat := []) (dirty : List (Nat × Nat × Nat) := [])
    (ret : Nat := 0) : Cut2 where
  i := i
  rs := baseRs ++ rs
  regs := (.rsp, .ptr 0 8) :: regs
  words := pushW ++ labW ++ words
  labels := labs
  aliases := al
  ro := [2, 3, 4, 5] ++ ro
  born := born
  dirty := (0, 0, 256) :: dirty
  ret := ret

/-- After `malloc`: RAX the block; `memset` returns to 31. -/
def pm : Cut2 :=
  cut 22 [(.rax, .var 26), (.rbx, .var 23), (.r13, .var 22), (.r14, .var 28)] stW (ret := 31)

/-- `malloc` failed: `handle_error` returns to 284. -/
def hErr : Cut2 := cut 280 [] [] (ret := 284)

/-- After `memset`: the block's last 24 bytes (region 6, born) at R12 + R14 - 24. -/
def ms : Cut2 :=
  cut 31 [(.rbx, .var 23), (.r12, .var 26), (.r13, .var 29), (.r14, .var 28)]
    (stW ++ [⟨0, 48, 8, .lit 0⟩]) [(30, 24)] [(.bin .add .W64 (.var 26) (.var 28), 6, 24)] (born := [6])
    (dirty := [(6, 0, 24)])

/-- Group `g`'s head: RDX its address, R12 the block, R13 `64 n`. -/
def h : Cut2 := cut 55 [(.rdx, .var 31), (.r12, .var 26), (.r13, .var 29)] grpW

/-- The search's step: the run at R10 + R9 (region 6, read-only). -/
def bs : Cut2 :=
  cut 73 [(.rdx, .var 31), (.r12, .var 26), (.r13, .var 29), (.rax, .var 36), (.rdi, .var 37),
      (.rsi, .var 38), (.r8, .var 40), (.rcx, .var 41), (.r9, .var 42), (.r10, .var 24)] grpW
    [(39, 16)] [(.bin .add .W64 (.var 24) (.var 42), 6, 0)] (ro := [6])

/-- The search's last test: the run at R10 + RDI (region 6, read-only), RSI zero. -/
def b6 : Cut2 :=
  cut 82 [(.rdx, .var 31), (.r12, .var 26), (.r13, .var 29), (.rax, .var 36), (.rcx, .var 41),
      (.rdi, .var 42), (.rsi, .lit 0), (.r10, .var 24)] grpW
    [(39, 16)] [(.bin .add .W64 (.var 24) (.var 42), 6, 0)] (ro := [6])

/-- The covering run's end: the run before R10 + RSI (region 6, read-only), RAX `16 g + 16`. -/
def b8 : Cut2 :=
  cut 88 [(.rdx, .var 31), (.r12, .var 26), (.r13, .var 29), (.rax, .var 44), (.rsi, .var 43),
      (.r10, .var 24)] grpW
    [(39, 16)] [(.bin .add .W64 (.var 24) (.var 43), 6, 16)] (ro := [6])

/-- Copy `j` of group `g`: R8 `184 + 192 j`, R9 `64 g + j`, R10 the rows it writes (region 6, born) plus 1360,
the `F192x8` at RDX + R8 - 184 (region 7, read-only). -/
def cp : Cut2 :=
  cut 95 [(.rdx, .var 31), (.r12, .var 26), (.r13, .var 29), (.r8, .var 50), (.r9, .var 51),
      (.r10, .ptr 6 1360)] grpW
    [(52, 1368), (53, 192)] [(.bin .add .W64 (.var 31) (.var 50), 7, 184)] (ro := [7]) (born := [6])
    (dirty := [(6, 0, 1368)])

/-- Four identity rows at the block plus `1536 g` plus RAX (region 6, born). -/
def on : Cut2 :=
  cut 213 [(.rdx, .var 31), (.r12, .var 26), (.r13, .var 29), (.rax, .var 54)] grpW
    [(55, 96)] [(.bin .add .W64 (.var 34) (.var 54), 6, 0)] (born := [6]) (dirty := [(6, 0, 96)])

/-- The frees: RDI the groups' buffer, R12 the block, R13 `64 n`; `free` returns to 234. -/
def fr : Cut2 := cut 228 [(.rdi, .var 23), (.r12, .var 26), (.r13, .var 29)] grpW (ret := 234)

/-- After the rows' `free`. -/
def f1 : Cut2 := cut 234 [(.r12, .var 26), (.r13, .var 29)] grpW

/-- The rows stored; `free` of the groups returns to 243. -/
def f2 : Cut2 :=
  cut 236 [(.rax, .ptr 1 0), (.rdi, .var 23), (.r12, .var 26), (.r13, .var 29)] grpW (ret := 243)

/-- After the groups' `free`: the rows stored. -/
def f2r : Cut2 := cut 243 [(.r12, .var 26), (.r13, .var 29)] grpW (dirty := [(1, 0, 24)])

/-- The groups emptied next; `free` of the spare buffer returns to 252. -/
def f3 : Cut2 :=
  cut 244 [(.rax, .ptr 1 0), (.r12, .var 26), (.r13, .var 29)] grpW (dirty := [(1, 0, 24)]) (ret := 252)

/-- After the spare buffer's `free`: the rows stored, the groups emptied. -/
def f3r : Cut2 := cut 252 [(.r12, .var 26), (.r13, .var 29)] grpW (dirty := [(1, 0, 48)])

/-- A bound check's panic, which no run reaches. -/
def pan (i : Nat) : Cut2 := cut i [] []

/-- The cuts' directives. -/
def cuts : List Nat := [22, 31, 55, 73, 82, 88, 95, 213, 228, 234, 236, 243, 244, 252, 266, 272, 274, 280]

end

end ProverAsm.Bus.X64.LeaveGroups
