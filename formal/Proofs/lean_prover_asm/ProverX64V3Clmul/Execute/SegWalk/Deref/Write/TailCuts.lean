module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.PutCuts
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.RunW

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64), `Cell`'s puts: the cuts

`Cell`'s tails `put(a3, c2.word)` (from 7133) and `put(a2, c3.word)` (from 7153) are two copies of
`put` with one shape (`TailIx`) and a full word: its lanes in RBP, `96(%rsp)` and `64(%rsp)`
(ghosts 30 to 32, `PutKit.Lanes.full`), read from the word at `vo` (`528(%rsp)`, `192(%rsp)`). The
own path and the over path reach the state test at their own cuts (`cellP`, `cell`); the
written cell's compare (8265), the spread (9561) and the bumps' entry (8317) are shared. Each
copy is a `PutKit.CutsW` over its cell's 8 bytes (`a3` at `48(%rsp)`, ghost 56; `a2`'s at
`32(%rsp)`, ghost 63). Directives of `ProverX64V3Clmul.Execute.SegmentsSegment.code`:

| cut | `a3` | `a2` | what |
|---|---|---|---|
| `start` | 7133 | 7153 | the tail's entry |
| `ens` | 7144 | 7164 | `ensure(t)` done, the word's lanes loaded; the own test |
| `pgSlot` | 7188 | 7573 | the own cell's page slot |
| `cell` | 7579 | 8260 | `over` returns here |
| `cellP` | 7190 | 8261 | the own cell's state test |
| `stored` | 7590 | 8285 | the cell stored, its old state in R13 |
| `grow` | 7598 | 8293 | the events' `Vec` with room (`grow_one` returns here), its length in RBX |
| `evSlot` | 7603 | 8298 | the new event |
| `linked` | 7613 | 8308 | the old state's test; `spread` returns at 9565 |
| `exit` | 8317 | 8317 | `put` done: the bumps' entry |

Every cut keeps R12 (`a2`'s `u32`, `r12S`), which the bumps read; the flag is R14 until the
bumps' entry sets R14 `a2 + 1`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.Write

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegWalk.PutKit (CutsW valAt)

@[expose] public section

/-- A tail's directives, its cell's ghost `cg` and its word's frame offset `vo` (from `R - 8`). -/
structure TailIx where
  start : Nat
  ens : Nat
  pg : Nat
  cell : Nat
  cellP : Nat
  stored : Nat
  grow : Nat
  ev : Nat
  linked : Nat
  cg : Nat
  vo : Nat

/-- `put(a3, c2.word)`'s copy. -/
def a3Ix : TailIx := ⟨7133, 7144, 7188, 7579, 7190, 7590, 7598, 7603, 7613, 56, 528⟩

/-- `put(a2, c3.word)`'s copy. -/
def a2Ix : TailIx := ⟨7153, 7164, 7573, 8260, 8261, 8285, 8293, 8298, 8308, 63, 192⟩

/-- The frame's words every cut knows: `putWords`, the word's lanes 1 and 2 at `96(%rsp)` and
`64(%rsp)` from `ens` on. -/
def tailWords : List Write := putWords ++ [⟨0, 104, 8, .var 31⟩, ⟨0, 72, 8, .var 32⟩]

/-- The frame ranges the tails write (offset from `R`, length): the lanes' slots. -/
def frT : List (Nat × Nat) := [(64, 8), (96, 8)]

/-- Where a tail writes: a callee's return slot, the lanes' slots, the segment. -/
def tailDirty : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 72, 80), (0, 104, 112), (1, 0, 272)]

/-- A tail's cut at `i`. -/
def mkTail (i : Nat) (r : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (ws : List Write)
    (al : List (Sym × Nat × Int) := []) (born ro : List Nat := []) (ret : Nat := 0)
    (dirty : List (Nat × Nat × Nat) := tailDirty) : Cut2 :=
  mkPut i r regs ws al born ro ret dirty

/-- `a2`'s `u32` in R12. -/
def r12K : List (Reg64 × Sym) := [(.r12, r12S)]

/-- The tail's entry: RDI the segment, R12 `a2`'s `u32`, R9 `a3`'s (`regs`); the word at `vo`,
`used`, the segment's words `put` reads. -/
def tailStart (P : TailIx) (regs : List (Reg64 × Sym)) : Cut2 :=
  mkTail P.start PutKit.rs (r12K ++ (.rdi, .ptr 1 0) :: regs)
    (putWords ++ valAt P.vo ++ ⟨1, 248, 8, .var 44⟩ :: putSeg)

/-- The edge to `ens`: `ensure`'s `used` (ghost 47). -/
def σET (S : SState) : List (Nat × Sym) := [(47, (findWrite 1 248 S.mem).elim (.lit 0) (·.1))]

/-- The writes from the entry to `ens`: the lanes' slots, `used`. -/
def limET : List (Nat × Nat × Nat) := [(0, 72, 80), (0, 104, 112)] ++ [(1, 248, 256)]

/-- The own cell's state test's cut: RCX the segment (own path). -/
def tailCellP (P : TailIx) : Cut2 :=
  mkTail P.cellP (PutKit.rs ++ [(22, 32)])
    (r12K ++ [(.rbp, .var 30), (.r14, .var 34), (.rax, .ptr 2 0), (.rcx, .ptr 1 0)])
    (tailWords ++ valAt P.vo) (born := [2]) (dirty := tailDirty ++ [(2, 0, 32)])

/-- The copy's cuts. -/
def tailCuts (P : TailIx) (regs : List (Reg64 × Sym)) : CutsW where
  ens := mkTail P.ens PutKit.rs
    (r12K ++ (.rdi, .ptr 1 0) :: (.rsi, .var P.cg) :: (.rbp, .var 30) :: regs)
    (tailWords ++ valAt P.vo ++ ⟨1, 248, 8, .var 47⟩ :: putSeg) (ret := P.cell)
  pgSlot := mkTail P.pg (PutKit.rs ++ [(21, 8)])
    (r12K ++ [(.rbp, .var 30), (.r14, .var 34), (.rax, .var 36), (.rdx, .var 45),
      (.rcx, .var 37), (.rdi, .ptr 1 0)])
    (tailWords ++ valAt P.vo ++ ⟨1, 248, 8, .var 47⟩ :: putSeg)
    [(mkAdd64 (.var 45) (mkBin .mul .W64 (.var 37) (.lit 8)), 2, 0)] (ro := [2])
  cell := mkTail P.cell (PutKit.rs ++ [(22, 32)])
    (r12K ++ [(.rbp, .var 30), (.r14, .var 34), (.rax, .ptr 2 0)]) (tailWords ++ valAt P.vo)
    (born := [2]) (dirty := tailDirty ++ [(2, 0, 32)])
  stored := mkTail P.stored PutKit.rs
    (r12K ++ [(.rbp, .var 30), (.r14, .var 34), (.r13, .var 48), (.rcx, .ptr 1 0)])
    (tailWords ++ valAt P.vo) (ret := P.grow)
  ret := mkTail P.grow PutKit.rs
    (r12K ++ [(.rbp, .var 30), (.r13, .var 48), (.rbx, .var 38)]) (tailWords ++ valAt P.vo)
  grow := mkTail P.grow PutKit.rs
    (r12K ++ [(.rbp, .var 30), (.r13, .var 48), (.rbx, .var 38)]) (tailWords ++ valAt P.vo)
  evSlot := mkTail P.ev (PutKit.rs ++ [(23, 32)])
    (r12K ++ [(.rbp, .var 30), (.r13, .var 48), (.rbx, .var 38), (.rax, .var 39),
      (.rcx, .bin .shl .W64 (.var 38) (.lit 5)), (.rdx, .ptr 1 0)]) (tailWords ++ valAt P.vo)
    [(mkAdd64 (.var 39) (.bin .shl .W64 (.var 38) (.lit 5)), 2, 0)] (born := [2])
  linked := mkTail P.linked PutKit.rs (r12K ++ [(.r13, .var 48)]) (tailWords ++ valAt P.vo)
    (ret := 9565)
  afterSpread := mkTail 9565 PutKit.rs r12K putWords
  exit := mkTail 8317 PutKit.rs keptR putWords
  D := tailDirty
  vo := P.vo
  cells := [tailCellP P]

end

end ProverX64V3Clmul.Execute.SegWalk.Deref.Write
