module

public import ProverAsm.Bus.X64.Products.Build.Hold
public import Elf.X64.Got
public import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith
import ProverAsm.Heavy

/-!
# A tree's levels (310 to 1207): the templates

| template | directive | from there |
|---|---|---|
| `head t` | 310 | the fields of the tree's `Leaves` are read; the `Vec` of levels is asked for |
| `fill D` | 339 | the `D + 1` levels are empty `Vec`s |
| `place D` | 510 | the leaves are level 0; the fours are level 2, if there is one |
| `first` | 528 | a tree of two leaves has freed its fours |
| `place4 D` | 566 | the sixteens are level 4, if there is one |
| `small D` | 574 | a tree of no more than eight leaves has freed its sixteens |
| `climb` | 641 | the level two up: its block is asked for |
| `block` | 670 | its products are computed by one call, or dispatched |
| `called`, `cleared` | 737, 855 | the last row, if it is not full |
| `row n` | 861 | that row's `n` scalars are loaded |
| `store` | 992 | the level is stored, and the next one comes, or none |
| `root D` | 603 | the last level of an odd depth |
| `one`, `rooted D` | 616, 1183 | its one scalar is stored |
| `last` | 1196 | the runs of ones are freed |
| `next t` | 297 | the `Vec` of levels is in its place; the next tree comes |

The depth `D` is a literal where the code's path depends on it: it is at most 56.
-/

namespace ProverAsm.Bus.X64.Products.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Kit
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- `2 ^ 59` and the word below it that is a multiple of four, as the code keeps them. -/
abbrev c59 : Sym := .lit 576460752303423488
@[inherit_doc c59] abbrev m59 : Sym := .lit 576460752303423484

/-- RBP. -/
abbrev bpK : Reg64 × Sym := (.rbp, .reg .rbp)

/-- **The head of a tree.** Region 1 is the three `Leaves`, 2 the GOT slot. Ghosts: 20 the bytes of the `Vec` of levels, 21 to 32 the tree's twelve fields. -/
def head (t : Nat) : Cut2 where
  i := 310
  rs := [(17, frameSize), (18, 288), (19, 8)]
  regs := [(.rsp, .ptr 0 8), (.rax, .lit (96 * t)), (.r15, c59)]
  words := [fw 32 (.ptr 1 0), fw 608 (.var 20)] ++ ((List.range 12).map fun i ↦ ⟨1, 96 * t + 8 * i, 8, .var (21 + i)⟩) ++ [⟨2, 0, 8, .label "malloc"⟩]
  labels := [(gotLabel "malloc", 2)]
  ro := [1, 2]
  ret := 339

def wHead (t : Nat) : List Want :=
  [{ call := true, stop := some (.call "malloc" 339)
     regs := [(.rdi, .var 20), (.rbx, c59), (.r15, .var 23), (.r14, .var 26), (.r13, .var 27), bpK]
     wr := [(40, 64), (80, 88), (96, 104), (160, 168), (224, 232), (296, 304), (352, 360), (512, 520)]
     words := [(352, .lit (96 * (t + 1))), (224, .var 21), (96, .var 22), (160, .var 24), (40, .var 25), (48, .var 28), (56, .var 29), (512, .var 30), (80, .var 31)] }]

/-- **`malloc` has answered** (339). -/
def got : Cut2 where
  i := 339
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 20)]
  words := [fw 608 (.var 21)]
  ret := 8917

/-- **The `Vec` of `D + 1` levels** is region 1 (342); 2 to 5 are the constants. Ghost 23 is the number of the first tree's stored leaves. -/
def fill (D : Nat) : Cut2 where
  i := 342
  rs := [(17, frameSize), (18, 24 * (D + 1)), (19, 32), (20, 32), (21, 16), (22, 32)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw 464 (.ptr 1 0), fw 328 (.var 23), fw 120 (.lit D), fw 600 (.lit (D &&& 112)), fw 280 (.lit (D &&& 124)), fw 288 (.lit (2 ^ 64 - 4 * (D / 4))), fw 576 (.lit (3 * D)), fw 2208 (.lit (D + 1)),
    ⟨2, 0, 8, .lit 0⟩, ⟨2, 8, 8, .lit 0⟩, ⟨2, 16, 8, .lit 8⟩, ⟨2, 24, 8, .lit 0⟩, ⟨3, 0, 8, .lit 8⟩, ⟨3, 8, 8, .lit 0⟩, ⟨3, 16, 8, .lit 0⟩, ⟨3, 24, 8, .lit 8⟩, ⟨4, 0, 8, .lit 0⟩, ⟨4, 8, 8, .lit 8⟩,
    ⟨5, 0, 8, .lit 0⟩, ⟨5, 8, 8, .lit 8⟩, ⟨5, 16, 8, .lit 0⟩, ⟨5, 24, 8, .lit 0⟩]
  labels := [(".LCPI384_0", 2), (".LCPI384_1", 3), (".LCPI384_2", 4), (".LCPI384_3", 5)]
  bounds := [alignFact 2 32, alignFact 3 32, alignFact 4 16, alignFact 5 32]
  ro := [2, 3, 4, 5]

/-- **The levels are empty** (510), but the leaves' fields come into the first. Ghosts: 20 to 22 the leaves' `Vec`, 23 to 25 the fours', 26 to 28 the sixteens'. Region 2 is the GOT slot. -/
def place (D : Nat) : Cut2 where
  i := 510
  rs := [(17, frameSize), (18, 24 * (D + 1)), (19, 8)]
  regs := [(.rsp, .ptr 0 8), (.r13, .ptr 1 0), (.r15, .var 22), (.r14, .var 25), (.r12, .var 26), (.rbx, c59)]
  words := [fw 464 (.ptr 1 0), fw 224 (.var 20), fw 96 (.var 21), fw 160 (.var 23), fw 40 (.var 24), fw 120 (.lit D), ⟨2, 0, 8, .label "free"⟩] ++ if 2 ≤ D then [⟨1, 48, 8, .lit 0⟩] else []
  labels := [(gotLabel "free", 2)]
  ro := [2]
  ret := 528

/-- **A tree of two leaves has freed its fours** (528). -/
def first : Cut2 where
  i := 528
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.r12, .var 26)]
  words := [fw 120 (.lit 1)]

/-- **The sixteens are level 4**, if there is one (566). -/
def place4 (D : Nat) : Cut2 where
  i := 566
  rs := [(17, frameSize), (18, 24 * (D + 1)), (19, 8)]
  regs := [(.rsp, .ptr 0 8), (.rax, .lit D), (.r12, .var 26), (.r14, .lit (if D = 1 then 0 else 2))]
  words := [fw 464 (.ptr 1 0), fw 48 (.var 27), fw 56 (.var 28), fw 120 (.lit D), ⟨2, 0, 8, .label "free"⟩] ++ if 4 ≤ D then [⟨1, 96, 8, .lit 0⟩] else []
  labels := [(gotLabel "free", 2)]
  ro := [2]
  ret := 574

/-- **A tree of no more than eight leaves has freed its sixteens** (574). -/
def small (D : Nat) : Cut2 where
  i := 574
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.r14, .lit (if D = 1 then 0 else 2))]
  words := [fw 120 (.lit D)]

/-- **The next level is two up** (641). Region 1 is the level's `Vec`, 2 the GOT slot. Ghosts: 20 the level, 21 the depth, 22 the levels' `Vec`, 23 and 24 the address and the length of the level. -/
def climb : Cut2 where
  i := 641
  rs := [(17, frameSize), (18, 24), (19, 8)]
  regs := [(.rsp, .ptr 0 8), (.r14, .var 20), (.rax, .var 21), (.r15, c59)]
  words := [fw 464 (.var 22), ⟨1, 8, 8, .var 23⟩, ⟨1, 16, 8, .var 24⟩, ⟨2, 0, 8, .label "malloc"⟩]
  labels := [(gotLabel "malloc", 2)]
  aliases := [(.bin .add .W64 (.var 22) (.bin .mul .W64 (.bin .add .W64 (.var 20) (.bin .mul .W64 (.var 20) (.lit 2))) (.lit 8)), 1, 0)]
  ro := [1, 2]
  ret := 670

/-- **`malloc` has answered** (670). Ghosts: 20 its answer, 21 the level's length, 22 the full rows, 23 the capacity, 24 whether the last row is not full, 25 R14, 26 the level's address, 27 the scalars of that row, 28 the bytes asked for. Region 1 is `IN_TASK`. -/
def block : Cut2 where
  i := 670
  rs := [(17, frameSize), (18, 1)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 20), (.r12, .var 24), (.r13, .var 21), (.r14, .var 25), (.r15, .var 28)]
  words := [fw 48 (.var 22), fw 96 (.var 23), fw 40 (.var 26), fw 56 (.var 27), fw 72 (.ptr 1 0), ⟨1, 0, 1, .lit 0⟩]
  ro := [1]
  ret := 737

/-- **The block was refused** (8859). -/
def nil : Cut2 where
  i := 8859
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8)]
  words := []
  ret := 8863

/-- **The full rows' products are computed** by one call (737). -/
def called : Cut2 where
  i := 737
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 22), (.r15, .var 26), (.r12, .var 24), (.r13, .var 21), (.r14, .var 25)]
  words := [fw 56 (.var 27)]

/-- **They are computed by the pool**, and `IN_TASK` is clear (856). -/
def cleared : Cut2 where
  i := 856
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.r12, .var 24), (.r13, .var 21), (.r14, .var 25)]
  words := [fw 48 (.var 22), fw 40 (.var 26), fw 56 (.var 27)]

/-- **`IN_TASK` is to be set** (706): region 1 is that byte, 2 `TOPOLOGY`. -/
def enter : Cut2 where
  i := 706
  rs := [(17, frameSize), (18, 1), (19, 20)]
  regs := [(.rsp, .ptr 0 8), (.rax, .ptr 1 0)]
  words := [fw 48 (.var 22), ⟨2, 0, 8, .var 30⟩, ⟨2, 8, 8, .var 31⟩, ⟨2, 16, 4, .lit 0⟩]
  labels := [(ProverAsm.Runtime.topologyLabel, 2)]
  ro := [2]
  ret := 723

/-- **The claims ran** (723 by the one thread, 853 by the pool): region 1 is `IN_TASK`. -/
def ran (i : Nat) : Cut2 where
  i := i
  rs := [(17, frameSize), (18, 1)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw 72 (.ptr 1 0)]

/-- The address of the last row: the level's, and 24 for each scalar of the full rows. -/
def rowAl : Sym × Nat × Int := (.bin .add .W64 (.var 26) (.bin .mul .W64 (.bin .add .W64 (.bin .and .W64 (.var 21) m59) (.bin .mul .W64 (.bin .and .W64 (.var 21) m59) (.lit 2))) (.lit 8)), 1, 0)

/-- **The last row, of `n` scalars** (861), is region 1. -/
def row (n : Nat) : Cut2 where
  i := 861
  rs := [(17, frameSize), (18, 24 * n)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 22), (.r15, .var 26), (.r12, .var 24), (.r13, .var 21), (.r14, .var 25), (.r10, .lit n)]
  words := fw 1440 m59 :: (List.range (3 * n)).map fun i ↦ ⟨1, 8 * i, 8, .var (30 + i)⟩
  aliases := [rowAl]
  ro := [1]

/-- **The level's `Vec` gets its values** (992). Region 1 is that `Vec`, empty so far. Ghosts: 20 the level, 21 the depth, 22 the levels' `Vec`, 23 the capacity, 24 the address, 25 the length. -/
def store : Cut2 where
  i := 992
  rs := [(17, frameSize), (18, 24)]
  regs := [(.rsp, .ptr 0 8), (.r14, .var 22), (.r12, .var 25)]
  words := [fw 224 (.var 20), fw 96 (.var 23), fw 160 (.var 24), fw 120 (.var 21), ⟨1, 0, 8, .lit 0⟩]
  aliases := [(.bin .add .W64 (.var 22) (.bin .mul .W64 (.bin .add .W64 (.var 20) (.bin .mul .W64 (.var 20) (.lit 2))) (.lit 8)), 1, 0)]

/-- **No level is two up** (603): an even depth is done. -/
def even (D : Nat) : Cut2 where
  i := 603
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.r14, .lit D), (.rax, .lit D), (.r15, c59)]
  words := []

/-- **The root of an odd depth** (603), from the `n` scalars below it, which are region 2, after the levels' `Vec`. Region 3 is the GOT slot. Ghosts 20 to 25 are the scalars' limbs. -/
def root (D n : Nat) : Cut2 where
  i := 603
  rs := [(17, frameSize), (18, 24 * (D + 1)), (19, 24 * n), (20, 8)]
  regs := [(.rsp, .ptr 0 8), (.r14, .lit (D - 1)), (.rax, .lit D), (.r15, c59)]
  words := [fw 464 (.ptr 1 0), ⟨1, 24 * (D - 1) + 8, 8, .ptr 2 0⟩, ⟨1, 24 * (D - 1) + 16, 8, .lit n⟩, ⟨3, 0, 8, .label "malloc"⟩] ++ (List.range (3 * n)).map fun i ↦ ⟨2, 8 * i, 8, .var (21 + i)⟩
  labels := [(gotLabel "malloc", 3)]
  bounds := frameBounds [(160, 16), (224, 16)]
  ro := [1, 2, 3]
  ret := if n = 1 then 616 else 1130

/-- **`malloc` has answered** (616, 1130). -/
def asked (i : Nat) : Cut2 where
  i := i
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 20)]
  words := []
  ret := 8944

/-- **The block for the root is there** (618): it is region 2, and region 1 is the one scalar below. -/
def one : Cut2 where
  i := 618
  rs := [(17, frameSize), (18, 24), (19, 24)]
  regs := [(.rsp, .ptr 0 8), (.rax, .ptr 2 0), (.r14, .ptr 1 0)]
  words := (List.range 3).map fun i ↦ ⟨1, 8 * i, 8, .var (21 + i)⟩
  ro := [1]

/-- **The root is computed** (1183): its block is at ghost 20. Region 1 is the levels' `Vec`. -/
def rooted (D : Nat) : Cut2 where
  i := 1183
  rs := [(17, frameSize), (18, 24 * (D + 1))]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 20), (.r12, c59)]
  words := [fw 576 (.lit (3 * D)), fw 464 (.ptr 1 0), ⟨1, 24 * D, 8, .lit 0⟩]

/-- **The levels are built** (1196). Ghosts: 20 to 22 the `Vec` of levels, 23 and 24 the capacity and the address of the runs of ones. Region 1 is the GOT slot. -/
def last : Cut2 where
  i := 1196
  rs := [(17, frameSize), (18, 8)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw 1472 (.var 20), fw 1480 (.var 21), fw 1488 (.var 22), fw 512 (.var 23), fw 80 (.var 24), ⟨1, 0, 8, .label "free"⟩]
  labels := [(gotLabel "free", 1)]
  bounds := frameBounds [(1808, 16)]
  ro := [1]
  ret := 1206

/-- **The `Vec` of levels goes to its place** (297, or 1206 after the runs of ones are freed). -/
def next (i t : Nat) : Cut2 where
  i := i
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw 1808 (.var 20), fw 1816 (.var 21), fw 1824 (.var 22), fw 128 (.lit t), fw 352 (.lit (96 * (t + 1)))]
  bounds := frameBounds [(1808, 16)]

end

end ProverAsm.Bus.X64.Products.Build
