module

public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Bump.Cuts
public import ProverX64V3Clmul.Execute.SegWalk.ErrCall.Cuts

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64), `read`: the cuts

After `a1 = fp + o1` (below `MAX_CELLS`, in R12; `Read.Entry`), `read(a1)` (`Machine::read` for
`Segment`, `segments.rs:643`, inlined) and `p.as_base()`. Directives of
`ProverX64V3Clmul.Execute.SegmentsSegment.code`, on `RowKit`'s frame. The read is `ensure`, the own
test and the cell (`slot`), its copy to the frame, then `bump(a1)`: the code tests `own` again and
calls `over` a second time for a cell not its own. The copy's end `R0` is a second entry of the
bump kit (`RowKit.Bump`), its machine the copy's (`Read.Model.copyM`); the cuts the kit proves are
built by its constructors (`entryOf`, `pageOf`, `cellOf`, `overOf`, `pendOf`, `pendSOf`, `tagOf`),
the cell `a1` in ghost 30:

| cut | directive | what |
|---|---|---|
| `E` | 4620 (`.LBB520_833`) | `ensure`, the own test; `over(a1)` returns to 5288 |
| `P` | 4644 | own, its page in range: the page table's slot (region 3, read-only) |
| `Co` | 5294 (`.LBB520_953`) | own: RAX the cell (region 3), copied (`cellOf`) |
| `O` | 5288 | after `over(a1)`: RAX the overlay cell (region 3), copied |
| `R0` | 5304 | the copy done: the own test again; `over(a1)` returns to 5432 |
| `S2` | 5324 (`.LBB520_959`) | own, its page in range: the slot (region 3, read-only) |
| `C2` | 5329 | own: RAX its page, RCX its offset; the cell (region 3) |
| `O2` | 5432 | the overlay cell (region 3): its count; `grow_one` returns to 5444 |
| `G` | 5444 (`.LBB520_981`) | the push's room: `nbump` at `32(%rsp)`, the length in R14 |
| `H` | 5447 | the push's slot (region 3) |
| `X` | 5456 (`.LBB520_982`) | `p` in the base field: `a2`'s entry |
| `W` | 9938 (`.LBB520_960`) | `p` not: the `WildPointer`'s `ExecError::new` |

Every bounds check fails to `.LBB520_898` (9665). Every cut keeps R12 `a1` (ghost 30), R13
(`o2`'s word, the entry's), RBP (`pc + 2`, the entry's), `o3` at `48(%rsp)` (ghost 54) and the
reduction constant at `96(%rsp)`. `p`'s lanes are ghosts 25, 26, 28 (RBX, `112(%rsp)`,
`24(%rsp)`) from the copy on.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.Read

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegWalk.RowKit (mkCut entryOf pageOf cellOf overOf pendOf pendSOf
  tagOf)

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

/-- `used = max(used, a1 + 1)` after `over`, as `cmova` forms it from `a1 + 1` in RBX. -/
def usedT : Sym :=
  .ite (.and (.not (.cmp .ult .W64 T1 (.load 1 248 8))) (.not (.cmp .eq .W64 T1 (.load 1 248 8))))
    T1 (.load 1 248 8)

/-- The own range's ends and `used`, as the code keeps them in EDX, ESI, RCX: ghosts 41, 42, 43. -/
def ownR : List (Reg64 × Sym) := [(.rdx, .var 41), (.rsi, .var 42), (.rcx, .var 43)]

/-- The ghosts of `ownR` from the entry's leaf: the own range's ends, `used` raised. -/
def σown : List (Nat × Sym) := [(41, .load 1 224 4), (42, .load 1 228 4), (43, usedT)]

/-- The registers every cut keeps: `a1`, `o2`'s word, `pc + 2`. -/
def keepR : List (Reg64 × Sym) :=
  [(.r12, .var 30), (.r13, .var Reg64.r13.idx), (.rbp, .var Reg64.rbp.idx)]

/-- The words every cut keeps: `o3` at `48(%rsp)`, the reduction constant at `96`. -/
def keepW : List Write := [⟨0, 56, 8, .var 54⟩, ⟨0, 104, 8, .lit 27⟩]

/-- `p`'s lanes 1, 2 at `112(%rsp)`, `24(%rsp)`. -/
def laneW : List Write := [⟨0, 120, 8, .var 26⟩, ⟨0, 32, 8, .var 28⟩]

/-- `nbump`'s byte as the code moves it (`movzbl`, `movb`), ghost 37 `RowKit`'s. -/
def nbB : Sym := .un .trunc .W8 (.un (.zext .W8) .W32 (.var 37))

/-- `nbump` at `32(%rsp)`. -/
def nbW : List Write := [⟨0, 40, 1, nbB⟩]

/-- `.LBB520_833`, the read's entry: R10 the segment; `over(a1)` returns to 5288. -/
def E : Cut2 := entryOf readDirty 4620 (keepR ++ [(.r10, .ptr 1 0)]) keepW 5288

/-- `a1` own, its page in range: RDI the page, R14 `a1`, RBX `a1 + 1`; the slot (region 3). -/
def P : Cut2 :=
  pageOf readDirty 4644 (keepR ++ [(.r10, .ptr 1 0), (.r14, T), (.rdi, hiS), (.rbx, T1)] ++ ownR)
    keepW hiS

/-- `.LBB520_953`, `a1` own: RAX its cell (region 3). -/
def Co : Cut2 :=
  cellOf readDirty 5294 (keepR ++ [(.r10, .ptr 1 0), (.r14, T), (.rax, .ptr 3 0)] ++ ownR) keepW
    offS

/-- After `over(a1)`: RAX the overlay cell (region 3), R14 `a1`, RBX `a1 + 1`. -/
def O : Cut2 := overOf readDirty 5288 (keepR ++ [(.r14, T), (.rbx, T1), (.rax, .ptr 3 0)]) keepW 0

/-- The copy done (5304): RBX `p`'s lane 0, EDX and ESI the own range's ends; `over(a1)` returns
to 5432. -/
def R0 : Cut2 :=
  entryOf readDirty 5304 (keepR ++ [(.r10, .ptr 1 0), (.r14, T), (.rbx, .var 25), (.rdx, .var 41),
    (.rsi, .var 42)]) (keepW ++ laneW) 5432

/-- `.LBB520_959`, `a1` own, its page in range: RAX the page, RDI the segment; the slot
(region 3). -/
def S2 : Cut2 :=
  pageOf readDirty 5324 (keepR ++ [(.r14, T), (.rbx, .var 25), (.rax, hiS), (.rdi, .ptr 1 0)])
    (keepW ++ laneW) hiS

/-- `a1` own: RAX its page (ghost 31), RCX its offset; the cell (region 3). -/
def C2 : Cut2 :=
  cellOf readDirty 5329 (keepR ++ [(.rbx, .var 25), (.rax, .var 31), (.rcx, offS),
    (.rdi, .ptr 1 0)]) (keepW ++ laneW) offS

/-- After the second `over(a1)`: RAX the overlay cell (region 3); `grow_one` returns to 5444. -/
def O2 : Cut2 :=
  overOf readDirty 5432 (keepR ++ [(.r14, T), (.rax, .ptr 3 0), (.rbx, .var 25)]) (keepW ++ laneW)
    5444

/-- The read's count, spilled to `160(%rsp)` for the row (ghost 90). -/
def cntW : List Write := [⟨0, 168, 8, .var 90⟩]

/-- `.LBB520_981`, the push of `(nbump, a1)`: `nbump` at `32(%rsp)`, R14 the length. -/
def G : Cut2 := pendOf readDirty 5444 (keepR ++ [(.rbx, .var 25), (.r14, .var 36)])
  (keepW ++ laneW ++ nbW ++ cntW)

/-- The push's slot (region 3), RAX the pending counts' pointer (ghost 39). -/
def H : Cut2 :=
  pendSOf readDirty 5447 (keepR ++ [(.rdi, .ptr 1 0), (.rax, .var 39), (.rbx, .var 25),
    (.r14, .var 36)]) (keepW ++ laneW ++ nbW ++ cntW)

/-- `.LBB520_982`, `a2`'s entry: `p`'s lanes in RBX, `112(%rsp)`, `24(%rsp)`, RDI the segment. -/
def X : Cut2 :=
  tagOf readDirty 5456 (keepR ++ [(.rdi, .ptr 1 0), (.rbx, .var 25)]) (keepW ++ laneW ++ cntW)

/-- `.LBB520_960`, the `WildPointer`'s path: as `X`. -/
def W : Cut2 :=
  tagOf readDirty 9938 (keepR ++ [(.rdi, .ptr 1 0), (.rbx, .var 25)]) (keepW ++ laneW ++ cntW)

/-- The directives the jumps of the piece's paths go to (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) :=
  [(4634, 4639), (4636, 5283), (4638, 5283), (4643, 9665), (4648, 5294), (5305, 5314),
    (5307, 5314), (5312, 5324), (5313, 9665), (5317, 5428), (5319, 5428), (5323, 9665),
    (5340, 5456), (5341, 9938), (5441, 5444), (5455, 9938), (9951, 10190)]

end

end ProverX64V3Clmul.Execute.SegWalk.Deref.Read
