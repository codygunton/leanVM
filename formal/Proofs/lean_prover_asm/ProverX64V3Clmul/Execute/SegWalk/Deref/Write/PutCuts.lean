module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Run

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64), the write: `Pc`'s and `Fp`'s put, the cuts

`Pc` and `Fp` put `g^k` into `a2` (`put(a2, ofK g^k)`) by two copies of `put` with one shape
(`PutIx`): from `put`'s entry (`.LBB520_1080`, 6662; `.LBB520_1085`, 6699) to the bumps' entry
`.LBB520_1395` (8317), as `PutKit` copies over `a2`'s 8 bytes at `32(%rsp)` (ghost 63, the cell
its low 32 bits, `PutKit.RunL`). Directives of `ProverX64V3Clmul.Execute.SegmentsSegment.code`:

| cut | `Pc` | `Fp` | what |
|---|---|---|---|
| `start` | 6662 | 6699 | `g^k` in R13 (ghost 30) |
| `ens` | 6674 | 6710 | `ensure(a2)` done, the word at `192(%rsp)`; R12 `a2`, R14 `a2 + 1` |
| `pgSlot` | 6734 | 6754 | the own cell's page slot |
| `cell` | 7028 | 7070 | the slot's cell (`over` returns here) |
| `stored` | 7036 | 7090 | the cell stored, its old state in RBX |
| `grow` | 7045 | 7099 | the events' `Vec` with room (`grow_one` returns here), its length in RBP |
| `evSlot` | 7050 | 7104 | the new event |
| `linked` | 7058 | 7112 | the old state's test; `spread` returns at `after` |
| `after` | 7066 | 7120 | after `spread` |
| `exit` | 8317 | 8317 | `put` done: the bumps' entry |

Region 0 is the frame below the loop's RSP `R` (ghost 17), region 1 the segment (ghost 20); the
kit's ghosts (`PutKit`), and the copy's own: `a3` (`56`, at `24(%rsp)` and `48(%rsp)`), `a2`'s 8
bytes (`63`). Every cut keeps R12 and R14 (`a2`, `a2 + 1`), which the bumps read.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.Write

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegWalk.PutKit (Cuts)

@[expose] public section

/-- A put copy's directives. -/
structure PutIx where
  start : Nat
  ens : Nat
  pg : Nat
  cell : Nat
  stored : Nat
  grow : Nat
  ev : Nat
  linked : Nat
  after : Nat

/-- `Pc`'s copy. -/
def pcIx : PutIx := ⟨6662, 6674, 6734, 7028, 7036, 7045, 7050, 7058, 7066⟩

/-- `Fp`'s copy. -/
def fpIx : PutIx := ⟨6699, 6710, 6754, 7070, 7090, 7099, 7104, 7112, 7120⟩

/-- The frame's words every cut knows: the segment (`0(%rsp)`), `a2`'s 8 bytes (`32`), `a3`
(`24`, `48`). -/
def putWords : List Write :=
  [⟨0, 8, 8, .ptr 1 0⟩, ⟨0, 40, 8, .var 63⟩, ⟨0, 32, 8, .var 56⟩, ⟨0, 56, 8, .var 56⟩]

/-- The segment's words `put` reads before its slot. -/
def putSeg : List Write :=
  [⟨1, 224, 4, .var 40⟩, ⟨1, 228, 4, .var 41⟩, ⟨1, 232, 4, .var 42⟩, ⟨1, 236, 4, .var 43⟩,
    ⟨1, 72, 8, .var 45⟩, ⟨1, 80, 8, .var 46⟩]

/-- The word `put` writes, at `192(%rsp)`: `g^k`, then two zero lanes. -/
def putVal : List Write := [⟨0, 200, 8, .var 30⟩, ⟨0, 208, 8, .var 31⟩, ⟨0, 216, 8, .var 32⟩]

/-- Where the put writes: a callee's return slot, the word at `192(%rsp)`, the segment. -/
def putDirty : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 200, 224), (1, 0, 272)]

/-- `a2`'s `u32` (R12) and `a2 + 1` (R14). -/
def r12S : Sym := .un .trunc .W32 (.var 63)
def r14S : Sym := .bin .add .W64 r12S (.lit 1)

/-- A cut of a put copy at `i`. -/
def mkPut (i : Nat) (r : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (ws : List Write)
    (al : List (Sym × Nat × Int) := []) (born ro : List Nat := []) (ret : Nat := 0)
    (dirty : List (Nat × Nat × Nat) := putDirty) : Cut2 where
  i := i
  rs := r
  regs := (.rsp, .ptr 0 8) :: regs ++ [(.r15, .var 15)]
  words := ws
  aliases := al
  bounds := []
  dirty := dirty
  born := born
  ro := ro
  ret := ret

/-- The registers every cut from `ens` on keeps: `a2`, `a2 + 1`. -/
def keptR : List (Reg64 × Sym) := [(.r12, r12S), (.r14, r14S)]

/-- `put`'s entry: R13 `g^k`'s lane, RDI the segment; `Fp`'s ESI `a2`'s 8 bytes (`regs`). -/
def putStart (P : PutIx) (regs : List (Reg64 × Sym)) : Cut2 :=
  mkPut P.start PutKit.rs ([(.r13, .var 30), (.rdi, .ptr 1 0)] ++ regs)
    (putWords ++ ⟨1, 248, 8, .var 44⟩ :: putSeg)

/-- The edge to `ens`: the word's zero lanes, `ensure`'s `used` (ghost 47). -/
def σEP (S : SState) : List (Nat × Sym) :=
  [(31, .lit 0), (32, .lit 0), (47, (findWrite 1 248 S.mem).elim (.lit 0) (·.1))]

/-- The copy's cuts. -/
def putCuts (P : PutIx) : Cuts where
  ens := mkPut P.ens PutKit.rs
    (keptR ++ [(.r13, .var 30), (.rdi, .ptr 1 0), (.rsi, .var 63)])
    (putWords ++ putVal ++ ⟨1, 248, 8, .var 47⟩ :: putSeg) (ret := P.cell)
  pgSlot := mkPut P.pg (PutKit.rs ++ [(21, 8)])
    (keptR ++ [(.r13, .var 30), (.rbp, .var 34), (.rax, .var 36), (.rdx, .var 45),
      (.rcx, .var 37)])
    (putWords ++ putVal ++ ⟨1, 248, 8, .var 47⟩ :: putSeg)
    [(mkAdd64 (.var 45) (mkBin .mul .W64 (.var 37) (.lit 8)), 2, 0)] (ro := [2])
  cell := mkPut P.cell (PutKit.rs ++ [(22, 32)])
    (keptR ++ [(.r13, .var 30), (.rbp, .var 34), (.rax, .ptr 2 0)]) (putWords ++ putVal)
    (born := [2]) (dirty := putDirty ++ [(2, 0, 32)])
  stored := mkPut P.stored PutKit.rs
    (keptR ++ [(.r13, .var 30), (.rbp, .var 34), (.rbx, .var 48)]) (putWords ++ putVal)
    (ret := P.grow)
  ret := mkPut P.grow PutKit.rs
    (keptR ++ [(.r13, .var 30), (.rbx, .var 48), (.rbp, .var 38)]) (putWords ++ putVal)
  grow := mkPut P.grow PutKit.rs
    (keptR ++ [(.r13, .var 30), (.rbx, .var 48), (.rbp, .var 38)]) (putWords ++ putVal)
  evSlot := mkPut P.ev (PutKit.rs ++ [(23, 32)])
    (keptR ++ [(.r13, .var 30), (.rbx, .var 48), (.rbp, .var 38), (.rax, .var 39),
      (.rcx, .bin .shl .W64 (.var 38) (.lit 5)), (.rdx, .ptr 1 0)]) (putWords ++ putVal)
    [(mkAdd64 (.var 39) (.bin .shl .W64 (.var 38) (.lit 5)), 2, 0)] (born := [2])
  linked := mkPut P.linked PutKit.rs (keptR ++ [(.rbx, .var 48)]) (putWords ++ putVal)
    (ret := P.after)
  afterSpread := mkPut P.after PutKit.rs keptR putWords
  exit := mkPut 8317 PutKit.rs keptR putWords
  D := putDirty
  vo := 192

end

end ProverX64V3Clmul.Execute.SegWalk.Deref.Write
