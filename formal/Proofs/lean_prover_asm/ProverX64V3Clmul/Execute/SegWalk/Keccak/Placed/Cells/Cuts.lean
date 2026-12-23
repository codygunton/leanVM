module

public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Cuts
public import ProverX64V3Clmul.Execute.WalkMem.Callee.ShuntNextSpec

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the placed write's cells: the cuts

`(0..n).map(|j| cell_at(base, j)).collect::<Result<Vec<u32>, ExecError>>()` (`n = (2c + 35) >> 4`,
two or three), then the prior words' `Vec`'s `malloc(16 n)`, directives 6768 to 7823, over
`RowKit`'s frame (region 0 the frame, 1 the segment, 2 `malloc`'s GOT slot):

| cut | directive | what |
|---|---|---|
| `entry` | 6768 (`.LBB520_1096`) | RCX the base; the placed byte `2c` at `1320`, the flags at `1080` |
| `n1` | 6788 | back from `next(1872(%rsp))`: EAX, EDX its result, the residual at `528` |
| `mret1` | 6793 | back from `malloc(16)`: RAX the block |
| `p1` | 6795 | the block (region 3, 16 bytes), `free`'s GOT slot (region 4) |
| `loopCut j` | 6813 | back from `next(1936(%rsp))`, `j` cells collected at the block's `4 i` |
| `c2 n` | 7535 (`.LBB520_1229`) | all `n` cells, the residual `Ok`: the prior words' size |
| `mret2 n` | 7550 | back from `malloc(16 n)`: RAX the block |
| `done n` | 7823 (`.LBB520_1308`) | the prior words' block (region 5, `16 n` bytes) |

Ghosts: `40` the base (RCX), `41` the word at `1320`, `42` the flags' `u32` at `1080`, `44`, `45`
`next`'s EAX, EDX, `46` the residual's first word, `47` the cells' block, `48` the iterator's
`start` and `end` (8 bytes at `16`), `50 + i` cell `i`, `54` the prior words' block.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegWalk.RowKit

@[expose] public section

/-- The frame ranges the cells write beside the kit's: `96` to `120` (the cells' pointer and
capacity), `144` (the prior words' block), `472` (`n`), the residual's first word (`528`), the base
and the cells' `Vec` (`1396` to `1424`), the two iterators (`1872`, `1936`). -/
def dK : List (Nat × Nat × Nat) :=
  [(0, 104, 128), (0, 152, 160), (0, 480, 488), (0, 536, 544), (0, 1404, 1432), (0, 1880, 1912),
    (0, 1944, 1976)]

/-- The iterator at `o(%rsp)`: the program's pointer `&128`, the base's `&1396`, `start`/`end`
(ghost 48), the residual's `&528`. -/
def itW (o : Nat) : List Write :=
  [⟨0, o + 8, 8, .ptr 0 136⟩, ⟨0, o + 16, 8, .ptr 0 1404⟩, ⟨0, o + 24, 8, .var 48⟩,
    ⟨0, o + 32, 8, .ptr 0 536⟩]

/-- The residual's first word (ghost 46). -/
def resW : Write := ⟨0, 536, 8, .var 46⟩

/-- `free`'s GOT slot, region 4. -/
def freeW : Write := ⟨4, 0, 8, .label "free"⟩

/-- A cut with the cells' block (region 3) and `free`'s GOT slot (region 4). -/
def mkCutB (i : Nat) (more : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (ws : List Write)
    (ret : Nat := 0) : Cut2 :=
  { mkCut dK i ([(47, 16), (28, 8)] ++ more) regs (freeW :: ws) (ret := ret) (ro := [4]) with
    labels := [(gotLabel "malloc", 2), (gotLabel "free", 4)] }

/-- 6768, the placed write's entry. -/
def entry : Cut2 :=
  mkCut dK 6768 [] [(.rcx, .var 40)] [⟨0, 1328, 8, .var 41⟩, ⟨0, 1088, 4, .var 42⟩] (ret := 6788)

/-- 6788, back from the first `next`. -/
def n1 : Cut2 :=
  mkCut dK 6788 [] [(.rax, .var 44), (.rdx, .var 45)] (resW :: itW 1872) (ret := 6793)

/-- 6793, back from `malloc(16)`. -/
def mret1 : Cut2 :=
  mkCut dK 6793 [] [(.rax, .var 47), (.rbp, .un .trunc .W32 (.var 45))] (resW :: itW 1872)

/-- 6795, the cells' block not null. -/
def p1 : Cut2 :=
  mkCutB 6795 [] [(.rax, .ptr 3 0), (.rbp, .un .trunc .W32 (.var 45))] (resW :: itW 1872)
    (ret := 6813)

/-- The cells collected, `i < j`, at the block's `4 i`. -/
def cellWs (j : Nat) : List Write :=
  (List.range j).map fun i ↦ ⟨3, 4 * i, 4, .var (50 + i)⟩

/-- 6813, back from `next(1936(%rsp))`, `j` cells collected. -/
def loopCut (j : Nat) : Cut2 :=
  mkCutB 6813 [] [(.rax, .var 44), (.rdx, .var 45), (.rbx, .ptr 3 0), (.rbp, .lit j)]
    (resW :: ⟨0, 1408, 8, .lit 4⟩ :: ⟨0, 1416, 8, .ptr 3 0⟩ :: ⟨0, 1424, 8, .lit j⟩ ::
      itW 1936 ++ cellWs j) (ret := 6813)

/-- 7535, all `n` cells, the residual `Ok`. -/
def c2 (n : Nat) : Cut2 :=
  mkCutB 7535 [] [(.rbp, .lit n)]
    (⟨0, 104, 8, .ptr 3 0⟩ :: ⟨0, 120, 8, .lit 4⟩ :: ⟨0, 1816, 8, .lit (2 ^ 60 - 1)⟩ :: cellWs n)
    (ret := 7550)

/-- 7550, back from `malloc(16 n)`. -/
def mret2 (n : Nat) : Cut2 :=
  mkCutB 7550 [] [(.rax, .var 54), (.rbp, .lit n), (.rbx, .ptr 1 0)]
    (⟨0, 104, 8, .ptr 3 0⟩ :: ⟨0, 120, 8, .lit 4⟩ :: cellWs n)

/-- 7823, the prior words' block (region 5, `16 n` bytes). -/
def done (n : Nat) : Cut2 :=
  mkCutB 7823 [(54, 16 * n)] [(.rbp, .lit n), (.rbx, .ptr 1 0)]
    (⟨0, 104, 8, .ptr 3 0⟩ :: ⟨0, 120, 8, .lit 4⟩ :: ⟨0, 152, 8, .ptr 5 0⟩ :: ⟨0, 480, 8, .lit n⟩ ::
      cellWs n)

/-- The jumps of the cells' paths (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) :=
  [(6773, 6826), (6789, 7518), (6794, 10701), (6803, 6809), (6814, 7527), (6817, 6805),
    (6825, 6805), (7521, 10534), (7526, 7535), (7534, 10546), (7545, 9713), (7547, 7819),
    (7553, 7823), (7554, 10709), (10545, 10562), (10558, 10562)]

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells
