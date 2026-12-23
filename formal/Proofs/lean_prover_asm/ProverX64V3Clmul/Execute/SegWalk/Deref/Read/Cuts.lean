module

public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Bump.Cuts

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64), `read`: the cuts

After `a1 = fp + o1` (below `MAX_CELLS`, in R12; `Read.Entry`), `read(a1)` (`Machine::read` for
`Segment`, `segments.rs:643`, inlined) and `p.as_base()`. Directives of
`ProverX64V3Clmul.Execute.SegmentsSegment.code`, on `RowKit`'s frame. The read is `ensure`, the
own test, the cell copied, then `bump(a1)` (`ReadK.read_own`, `read_not_own`); the cuts that
`RowKit.Bump` proves are built by its constructors (`entryOf`, `pageOf`, `overOf`, `pendOf`,
`pendSOf`, `tagOf`), the cell `a1` in ghost 30:

| cut | directive | what |
|---|---|---|
| `E` | 4620 (`.LBB520_833`) | `ensure`, the own test; `over(a1)` returns to 5288 |
| `P` | 4644 | own, its page in range: the page table's slot (region 3, read-only) |
| `Co` | 5294 (`.LBB520_953`) | own: the slot and the cell (region 4); copied, its count raised |
| `O` | 5288 | after `over(a1)`: the overlay cell (region 3), copied |
| `Q` | 5428 (`.LBB520_978`) | `over(a1)` again, returning to 5432 |
| `O2` | 5432 | the overlay cell (region 3): its count; `grow_one` returns to 5444 |
| `G` | 5444 (`.LBB520_981`) | the push's room: `nbump` at `32(%rsp)`, the length in R14 |
| `H` | 5447 | the push's slot (region 3) |
| `X` | 5456 (`.LBB520_982`) | `p` in the base field: `a2`'s entry |
| `W` | 9938 (`.LBB520_960`) | `p` not: the `WildPointer`'s `ExecError::new` |

Every bounds check fails to `.LBB520_898` (9665). Every cut keeps R12 `a1` (ghost 30), R13
(`o2`'s word, the entry's), RBP (`pc + 2`, the entry's), `o3` at `48(%rsp)` (ghost 54) and the
reduction constant at `96(%rsp)`. `p`'s lanes are ghosts 25, 26, 28 (RBX, `112(%rsp)`,
`24(%rsp)`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.Read

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegWalk.RowKit (mkCut entryOf pageOf overOf pendOf pendSOf tagOf)

@[expose] public section

/-- Where `read` writes besides `RowKit.kitDirty`: `24(%rsp)` to `40` (`p`'s lane 2, `nbump`),
`112` (`p`'s lane 1), `160` (the old count). -/
def readDirty : List (Nat × Nat × Nat) := [(0, 32, 48), (0, 120, 128), (0, 168, 176)]

/-- `a1`'s `u32` (`movl %r12d, %r14d`). -/
def T : Sym := .un .trunc .W32 (.var 30)

/-- `a1 + 1` (`leaq 1(%r14), %rbx`). -/
def T1 : Sym := .bin .add .W64 T (.lit 1)

/-- `a1`'s page, `a1 / 2^16`. -/
def hiS : Sym := .bin .shr .W32 T (.lit 16)

/-- The cell's offset in its page, `32 (a1 % 2^16)` (`movzwl %r14w`). -/
def offS : Sym := .bin .shl .W32 (.un (.zext .W16) .W32 T) (.lit 5)

/-- The own range's ends and `used`, as the code keeps them in EDX, ESI, RCX. -/
def ownR : List (Reg64 × Sym) :=
  [(.rdx, .load 1 224 4), (.rsi, .load 1 228 4), (.rcx, .load 1 248 8)]

/-- The registers every cut keeps: `a1`, `o2`'s word, `pc + 2`. -/
def keepR : List (Reg64 × Sym) :=
  [(.r12, .var 30), (.r13, .var Reg64.r13.idx), (.rbp, .var Reg64.rbp.idx)]

/-- The words every cut keeps: `o3` at `48(%rsp)`, the reduction constant at `96`. -/
def keepW : List Write := [⟨0, 56, 8, .var 54⟩, ⟨0, 104, 8, .lit 27⟩]

/-- `p`'s lanes 1, 2 at `112(%rsp)`, `24(%rsp)`. -/
def laneW : List Write := [⟨0, 120, 8, .var 26⟩, ⟨0, 32, 8, .var 28⟩]

/-- `nbump` at `32(%rsp)` (ghost 37, `RowKit`'s). -/
def nbW : List Write := [⟨0, 40, 1, .var 37⟩]

/-- `.LBB520_833`, the read's entry: R10 the segment; `over(a1)` returns to 5288. -/
def E : Cut2 := entryOf readDirty 4620 (keepR ++ [(.r10, .ptr 1 0)]) keepW 5288

/-- `a1` own, its page in range: RDI the page, R14 `a1`, RBX `a1 + 1`; the slot (region 3). -/
def P : Cut2 :=
  pageOf readDirty 4644 (keepR ++ [(.r10, .ptr 1 0), (.r14, T), (.rdi, hiS), (.rbx, T1)] ++ ownR)
    keepW hiS

/-- The page table's slot of `a1`'s page, as the code forms its address. -/
def slotA : Sym := RowKit.slotOf hiS

/-- The cell (region 4) from the page's pointer in the slot (region 3). -/
def cellAl : List (Sym × Nat × Int) :=
  [(mkAdd64 (.load 3 0 8) offS, 4, 0), (mkAdd64 (.load 3 0 8) (mkBin .mul .W64 offS (.lit 1)), 4, 0)]

/-- `a1` own: the slot (region 3), RAX its cell (region 4). -/
def Co : Cut2 :=
  mkCut readDirty 5294 [(21, 8), (22, 32)]
    (keepR ++ [(.r10, .ptr 1 0), (.r14, T), (.rax, .ptr 4 0)] ++ ownR) keepW
    ((slotA, 3, 0) :: cellAl) (ro := [3])

/-- After `over(a1)`: RAX the overlay cell (region 3), R14 `a1`, RBX `a1 + 1`. -/
def O : Cut2 := overOf readDirty 5288 (keepR ++ [(.r14, T), (.rbx, T1), (.rax, .ptr 3 0)]) keepW 0

/-- `.LBB520_978`, `p` copied: `over(a1)` again, returning to 5432. -/
def Q : Cut2 :=
  mkCut readDirty 5428 [] (keepR ++ [(.rdi, .ptr 1 0), (.r14, T), (.rbx, .var 25)]) (keepW ++ laneW)
    (ret := 5432)

/-- After the second `over(a1)`: RAX the overlay cell (region 3); `grow_one` returns to 5444. -/
def O2 : Cut2 :=
  overOf readDirty 5432 (keepR ++ [(.r14, T), (.rax, .ptr 3 0), (.rbx, .var 25)]) (keepW ++ laneW)
    5444

/-- `.LBB520_981`, the push of `(nbump, a1)`: `nbump` at `32(%rsp)`, R14 the length. -/
def G : Cut2 := pendOf readDirty 5444 (keepR ++ [(.rbx, .var 25), (.r14, .var 36)])
  (keepW ++ laneW ++ nbW)

/-- The push's slot (region 3), RAX the pending counts' pointer (ghost 39). -/
def H : Cut2 :=
  pendSOf readDirty 5447 (keepR ++ [(.rdi, .ptr 1 0), (.rax, .var 39), (.rbx, .var 25),
    (.r14, .var 36)]) (keepW ++ laneW ++ nbW)

/-- `.LBB520_982`, `a2`'s entry: `p`'s lanes in RBX, `112(%rsp)`, `24(%rsp)`, RDI the segment. -/
def X : Cut2 := tagOf readDirty 5456 (keepR ++ [(.rdi, .ptr 1 0), (.rbx, .var 25)]) (keepW ++ laneW)

/-- `.LBB520_960`, the `WildPointer`'s path: as `X`. -/
def W : Cut2 := tagOf readDirty 9938 (keepR ++ [(.rdi, .ptr 1 0), (.rbx, .var 25)]) (keepW ++ laneW)

/-! ## The ghosts the edges give -/

/-- An own cell's address: the page's pointer plus `32 (a1 % 2^16)`. -/
def cellS : Sym := .bin .add .W64 (.load 3 0 8) offS

/-- The directives the jumps of the piece's paths go to (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) :=
  [(4634, 4639), (4636, 5283), (4638, 5283), (4643, 9665), (4648, 5294), (5305, 5314),
    (5307, 5314), (5312, 5324), (5313, 9665), (5317, 5428), (5319, 5428), (5323, 9665),
    (5340, 5456), (5341, 9938), (5441, 5444), (5455, 9938)]

end

end ProverX64V3Clmul.Execute.SegWalk.Deref.Read
