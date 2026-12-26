module

public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Bump.Cuts

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the reads: the cuts

From `.LBB520_887` (4950), after the cells, the 17 reads `read(cells[i])` (`Machine::read` for
`Segment`, `segments.rs:643`, inlined), each `Segment::read` of the code's loop `.LBB520_888`
(4976): R12 `4 i`, RAX `272 - 16 i` (spilled to `48(%rsp)`), the cell `2240(%rsp, %r12)` in EBX and
R13D; `ensure`, the own test and the cell (`slot`), its two low limbs copied to `96(%rsp)` and its
top limb to RDI; then `bump(cell)` (the own test again, `over` a second time for a cell not its
own); the top limb not zero, `KeccakInput` (`.LBB520_903`, 9628); else the limbs to
`192(%rsp) + 16 i`, the count to `2112(%rsp) + 4 i`, and on (`.LBB520_909`, 4969).

The cuts are `RowKit`'s (`RowKit.mkCut`, the bump kit's constructors). One iteration's cuts are
the same for every `i`: R12 is ghost 55 and the counter ghost 56. Only the walks through the loop's
indexed accesses are per `i`: the entry's (`En`) and `.LBB520_909`'s (`Xi i`), each from R12 and
RAX as literals to the next iteration's `E` or to `.LBB520_910` (5683, `D`). The generic `X` is
`Xi i` with R12 and RAX as ghosts.

| cut | directive | what |
|---|---|---|
| `En` | 4950 (`.LBB520_887`) | the flags' spills; R12 `0`, RAX `272` |
| `E` | 4980 | the cell (ghost 30) in RBX and R13: `ensure`, the own test; `over` returns to 5014 |
| `P` | 5003 | own, its page in range: the page table's slot (region 3, read-only) |
| `Co` | 5007 | own: RAX the cell (region 3) |
| `O` | 5014 | after `over`: RAX the overlay cell (region 3) |
| `R0` | 5027 | the copy done: the own test again; `over` returns to 5072 |
| `R1` | 5068 | not own, the top limb spilled; `over` returns to 5072 |
| `S2` | 5048 (`.LBB520_902`) | own, its page in range: the slot (region 3, read-only) |
| `C2` | 5053 | own: RAX its page, RCX its offset; the cell (region 3) |
| `O2` | 5072 | the overlay cell (region 3): its count; `grow_one` returns to 5082 |
| `G` | 4957 (`.LBB520_908`) | the push's room: `nbump` at `24(%rsp)`, the length in RBP |
| `Gr` | 5082 | as `G`, back from `grow_one` |
| `H` | 4959 | the push's slot (region 3) |
| `X`, `Xi i` | 4969 (`.LBB520_909`) | the read done, its top limb zero |
| `W` | 9628 (`.LBB520_903`) | its top limb not zero: `KeccakInput`'s `ExecError::new` |
| `D` | 5683 (`.LBB520_910`) | after the last read |

Every bounds check fails to `.LBB520_898` (9665). Every cut keeps the limbs read so far as words
(`limbW`: limb `j`'s two words at `192 + 16 j`, ghosts `120 + 2 j`, `121 + 2 j`) and the counter at
`48(%rsp)` (ghost 56). The read's lanes are ghosts 25, 26 (at `96(%rsp)`) and 28 (RDI, spilled to
`32(%rsp)` before the second `over`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Reads

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegWalk.RowKit (mkCut entryOf pageOf cellOf overOf pendOf pendSOf
  tagOf ac1S)

@[expose] public section

/-- Where the reads write besides `RowKit.kitDirty`: `nbump`'s spill (`24(%rsp)`), the top limb's
(`32`), the low limbs' copy (`96` to `112`), the limbs (`192` to `464`), the flags' spills (`1076`,
`1312`), the counts (`2112` to `2180`). -/
def readDirty : List (Nat × Nat × Nat) :=
  [(0, 32, 48), (0, 104, 120), (0, 200, 472), (0, 1084, 1088), (0, 1320, 1328),
    (0, 2120, 2188)]

/-- The cell's `u32`. -/
def T : Sym := .un .trunc .W32 (.var 30)

/-- The cell's page, `cell / 2^16`. -/
def hiS : Sym := .bin .shr .W32 T (.lit 16)

/-- The cell's offset in its page, `32 (cell % 2^16)` (`movzwl %r13w`, `shll $5`). -/
def offS : Sym := .bin .shl .W32 (.un (.zext .W16) .W32 (.var 30)) (.lit 5)

/-- The own range's ends and `used`, as the code keeps them in EDX, ESI, RCX: ghosts 41, 42, 43. -/
def ownR : List (Reg64 × Sym) := [(.rdx, .var 41), (.rsi, .var 42), (.rcx, .var 43)]

/-- The ghost of limb `j`'s first word (its second is the next). -/
def limbG (j : Nat) : Nat := 120 + 2 * j

/-- **The limbs' words**: limb `j`'s two `u64`s at `192 + 16 j` (region 0's `200 + 16 j`). -/
def limbW : List Write :=
  (List.range 17).flatMap fun j ↦
    [⟨0, 200 + 16 * j, 8, .var (limbG j)⟩, ⟨0, 208 + 16 * j, 8, .var (limbG j + 1)⟩]

/-- The flags' spills: R13's word at `1312(%rsp)` (ghost 50), EBP's `u32` at `1076` (ghost 52). -/
def flagW : List Write := [⟨0, 1320, 8, .var 50⟩, ⟨0, 1084, 4, .var 52⟩]

/-- The ghost of cell `j`. -/
def cellG (j : Nat) : Nat := 100 + j

/-- **The cells' words**: cell `j`'s `u32` at `2240 + 4 j` (region 0's `2248 + 4 j`). -/
def cellW : List Write := (List.range 17).map fun j ↦ ⟨0, 2248 + 4 * j, 4, .var (cellG j)⟩

/-- **The words the later pieces read**, which the reads keep: `fp` at `64` (ghost 54), the flags'
shifts by `16` at `1080` (57) and by `24` at `1320` (58), `out` at `1800` (59). -/
def midW : List Write :=
  [⟨0, 72, 8, .var 54⟩, ⟨0, 1088, 4, .var 57⟩, ⟨0, 1328, 8, .var 58⟩, ⟨0, 1808, 8, .var 59⟩]

/-- The ghost of the row's count `j`. -/
def cntG (j : Nat) : Nat := 200 + j

/-- **The row's counts**: count `j`'s `u32` at `2112 + 4 j` (region 0's `2120 + 4 j`). -/
def cntW : List Write := (List.range 30).map fun j ↦ ⟨0, 2120 + 4 * j, 4, .var (cntG j)⟩

/-- The words every cut after the entry keeps: the row's counts, the limbs, the cells, the counter
at `48(%rsp)`, the flags' spills, `midW`. -/
def keepW : List Write := cntW ++ limbW ++ cellW ++ [⟨0, 56, 8, .var 56⟩] ++ flagW ++ midW

/-- R12 `4 i`, ghost 55. -/
def keepR : List (Reg64 × Sym) := [(.r12, .var 55)]

/-- The read's low limbs at `96(%rsp)`, `104`. -/
def laneW : List Write := [⟨0, 104, 8, .var 25⟩, ⟨0, 112, 8, .var 26⟩]

/-- The top limb spilled to `32(%rsp)`. -/
def spillW : List Write := [⟨0, 40, 8, .var 28⟩]

/-- `nbump`'s byte as the code moves it (`movzbl`, `movb`), ghost 37 `RowKit`'s. -/
def nbB : Sym := .un .trunc .W8 (.un (.zext .W8) .W32 (.var 37))

/-- `nbump` at `24(%rsp)`. -/
def nbW : List Write := [⟨0, 32, 1, nbB⟩]

/-- `.LBB520_887`, the reads' entry: R13 and RBP the flags' words (ghosts 50, 51). -/
def En : Cut2 := entryOf readDirty 4950 [(.r13, .var 50), (.rbp, .var 51)] (cntW ++ limbW ++ cellW ++ midW) 0

/-- The cell in RBX and R13 (after `.LBB520_888`'s loads); `over` returns to 5014. -/
def E : Cut2 := entryOf readDirty 4980 (keepR ++ [(.rbx, .var 30), (.r13, .var 30)]) keepW 5014

/-- Cell `j`'s `u32` as the loop loads it (`movl 2240(%rsp,%r12), %ebx`). -/
def cellS (j : Nat) : Sym := .un (.bytes 0 4) .W64 (.var (cellG j))

/-- Own, its page in range: RDI the page, RBP `cell + 1`; the slot (region 3). -/
def P : Cut2 :=
  pageOf readDirty 5003 (keepR ++ [(.r14, .ptr 1 0), (.rbx, .var 30), (.r13, .var 30),
    (.rbp, ac1S), (.rdi, hiS)] ++ ownR) keepW hiS

/-- Own: RAX its cell (region 3). -/
def Co : Cut2 :=
  cellOf readDirty 5007 (keepR ++ [(.r14, .ptr 1 0), (.rbx, .var 30), (.r13, .var 30),
    (.rbp, ac1S), (.rax, .ptr 3 0)] ++ ownR) keepW offS

/-- After `over(cell)`: RAX the overlay cell (region 3). -/
def O : Cut2 :=
  overOf readDirty 5014 (keepR ++ [(.r14, .ptr 1 0), (.rbx, .var 30), (.r13, .var 30),
    (.rbp, ac1S), (.rax, .ptr 3 0)]) keepW 0

/-- The copy done: the low limbs at `96(%rsp)`, RDI the top limb, EDX and ESI the own range's
ends; `over(cell)` returns to 5072. -/
def R0 : Cut2 :=
  entryOf readDirty 5027 (keepR ++ [(.r14, .ptr 1 0), (.rbx, .var 30), (.r13, .var 30),
    (.rdx, .var 41), (.rsi, .var 42), (.rdi, .var 28)]) (keepW ++ laneW) 5072

/-- Not own, after the top limb's spill to `32(%rsp)` (5068): `over(cell)` returns to 5072. -/
def R1 : Cut2 :=
  entryOf readDirty 5068 (keepR ++ [(.r14, .ptr 1 0), (.rbx, .var 30), (.r13, .var 30)])
    (keepW ++ laneW ++ spillW) 5072

/-- `.LBB520_902`, own, its page in range: RAX the page; the slot (region 3). -/
def S2 : Cut2 :=
  pageOf readDirty 5048 (keepR ++ [(.r14, .ptr 1 0), (.rbx, .var 30), (.r13, .var 30),
    (.rax, hiS), (.rdi, .var 28)]) (keepW ++ laneW) hiS

/-- Own: RAX its page (ghost 31), RCX its offset; the cell (region 3). -/
def C2 : Cut2 :=
  cellOf readDirty 5053 (keepR ++ [(.r14, .ptr 1 0), (.rbx, .var 30), (.rax, .var 31),
    (.rcx, offS), (.rdi, .var 28)]) (keepW ++ laneW) offS

/-- After the second `over(cell)`: RAX the overlay cell (region 3); `grow_one` returns to 5082. -/
def O2 : Cut2 :=
  overOf readDirty 5072 (keepR ++ [(.r14, .ptr 1 0), (.rbx, .var 30), (.rax, .ptr 3 0)])
    (keepW ++ laneW ++ spillW) 5082

/-- `.LBB520_908`, the push of `(nbump, cell)`: `nbump` at `24(%rsp)`, RBP the length. -/
def G : Cut2 :=
  pendOf readDirty 4957 (keepR ++ [(.r14, .ptr 1 0), (.rbx, .var 30), (.rbp, .var 36),
    (.r13, .var 90)])
    (keepW ++ laneW ++ spillW ++ nbW)

/-- Back from `grow_one` (5082, on to `.LBB520_908`): as `G`. -/
def Gr : Cut2 :=
  pendOf readDirty 5082 (keepR ++ [(.r14, .ptr 1 0), (.rbx, .var 30), (.rbp, .var 36),
    (.r13, .var 90)])
    (keepW ++ laneW ++ spillW ++ nbW)

/-- The push's slot (region 3), RAX the pending counts' pointer (ghost 39). -/
def H : Cut2 :=
  pendSOf readDirty 4959 (keepR ++ [(.r14, .ptr 1 0), (.rbx, .var 30), (.rbp, .var 36),
    (.rax, .var 39), (.r13, .var 90)]) (keepW ++ laneW ++ spillW ++ nbW)

/-- `.LBB520_909`, the read done: RAX the counter (ghost 56), R13 the cell's count before it
(ghost 90). -/
def X : Cut2 :=
  tagOf readDirty 4969 (keepR ++ [(.r14, .ptr 1 0), (.rbx, .var 30), (.rax, .var 56),
    (.r13, .var 90)]) (keepW ++ laneW)

/-- `X` at iteration `i`: R12 `4 i`, RAX `272 - 16 i`. -/
def Xi (i : Nat) : Cut2 :=
  tagOf readDirty 4969 ([(.r12, .lit (4 * i))] ++ [(.r14, .ptr 1 0), (.rbx, .var 30),
    (.rax, .lit (272 - 16 * i)), (.r13, .var 90)]) (keepW ++ laneW)

/-- `.LBB520_903`, the top limb not zero. -/
def W : Cut2 := tagOf readDirty 9628 (keepR ++ [(.r14, .ptr 1 0), (.rbx, .var 30)]) (keepW ++ laneW)

/-- `.LBB520_910`, after the last read: the limbs. -/
def D : Cut2 := tagOf readDirty 5683 [] keepW

/-- The directives the jumps of the piece's paths go to (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) :=
  [(4955, 4976), (4968, 9628), (4975, 5683), (4993, 4998), (4995, 5009), (4997, 5009),
    (5002, 9665), (5007, 5019), (5028, 5038), (5030, 5038), (5035, 5048), (5036, 9665),
    (5041, 5066), (5043, 5066), (5047, 9665), (5063, 4969), (5064, 9628), (5079, 4957),
    (5082, 4957)]

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Reads
