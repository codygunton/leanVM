module

public import ProverX64V3Clmul.Execute.SegWalk.RowKit.TblCuts
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Callees

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), `row(5)`: table `5`'s cuts

`Machine::row(5)` and the `Krow`'s push (directives 8143 to 8256, then 9532 to the back edge 9534)
as an instance of `RowKit`'s table (`keccakT`), the assembly's `.LBB520_*` in parentheses:

| field | directive |
|---|---|
| `tag` | 8143 (`_1370`), RBX the segment |
| `body` | 8165 (`_1372`), a fixup's store |
| `loop` | 8182 (`_1373`), the drain's head |
| `grown` | 8191, after `grow_one<Fixup>` |
| `drained` | 8192 (`_1375`) |
| `mret` | 8211, after `malloc(2883584)` (8210) |
| `pushed` | 8219 (`_1378`), after `Vec<Vec<Krow>>::push_mut` (8218) |
| `hdr` | 8226, after `_1378` forms the last chunk's header |
| `row` | 8231 (`_1380`) |
| `fin` | 9534 (`_1545`), after `_1544`'s `incl %ebp` |

The registers: the cursor R12, the fixups' length R13, its `12 len + 9` RBP, the count's place
EBX and cell R14D; the chunks' pointer R12, `3 n` R13, the last chunk's header RBX, its length
R14. A row is 176 bytes (`Krow`), table `5`'s at `1424(%rsp)`. The drain's `Drain` iterator is at
`536(%rsp)` (`dv`), and the drain's end clears `nbump` through RBX (`dReg`).

Unlike the other tables, a new chunk does not go through the kit's `pushed`/`hdrS` cuts: its
header is staged at `1536(%rsp)` and `push_mut` pushes it (8218), which returns to `_1378` (8219,
`pmCut`), the drain's end's other way to the last chunk's header. The drain's end also stages the
row's bytes at `528(%rsp)` (`limDrK`). A null chunk goes to `.LBB520_1708` (10706), then
`handle_error`, a stop entry.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Row

open ProverAsm.Runtime.X64.GrowOneCopies (krowGrowOneSym)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegWalk.RowKit

@[expose] public section

/-- The frame's bytes the row writes beside the kit's: the drain's iterator and the row's staged
bytes (`528` to `680`), table `5`'s 32 bytes (`1424`), the new chunk's staged header (`1536`). -/
def rowDirty : List (Nat × Nat × Nat) := [(0, 536, 688), (0, 1432, 1464), (0, 1544, 1568)]

/-- **The fields the row's push writes** (`krow`'s store, 8231 to 8256): the 152 staged bytes a word
at a time, the fill, the pc, `fp`, the bytecode count. -/
def krowFlds : List (Nat × Nat × Sym) :=
  (List.range 19).map (fun i ↦ (8 * i, 8, .load 0 (536 + 8 * i) 8)) ++
    [(152, 8, .load 0 1800 8), (160, 4, .un (.bytes 0 4) .W64 (.var 33)), (164, 4, .load 0 132 4),
      (168, 4, .un .trunc .W32 (.load 0 824 8))]

/-- **Table `5`'s instance.** -/
def keccakT : DT where
  t := 5
  rb := 176
  off := 1424
  tag := 8143
  loop := 8182
  body := 8165
  grown := 8191
  drained := 8192
  mret := 8211
  pushed := 8219
  hdrS := 8219
  hdr := 8226
  row := 8231
  fin := 9534
  tagRegs := [(.rbx, .ptr 1 0)]
  lenS := .load 1 64 8
  cur := .r12
  fl := .r13
  n12 := .rbp
  pl := .rbx
  ce := .r14
  blk := .rax
  n := .rbx
  outer := .r12
  n3 := .r13
  last := .rbx
  len := .r14
  rowOff x := mkBin .mul .W64 x (.lit 176)
  endRegs := [(.rbp, .bin .add .W32 (.un (.bytes 0 4) .W64 (.var 33)) (.lit 1))]
  chunksSym := drowChunksSym
  rowGrowSym := krowGrowOneSym
  dirty := rowDirty
  dv := 536
  dReg := .rbx
  flds := krowFlds
  stg := [(528, 2080, 152)]

/-- **The row is pushed** (8256): its words and the table's length are written, the pc is not yet advanced. -/
def rowIn : Cut2 := mkCut keccakT.dirty 8256 [] [] []

/-- The directives the jumps of the piece's paths go to. -/
def jt : List (Nat × Nat) :=
  [(8157, 8192), (8163, 8182), (8181, 8192), (8187, 8165), (8191, 8165), (8206, 8219),
    (8212, 10706), (8228, 8231), (8256, 9532)]

/-- After `push_mut` (8219): the base regions only. -/
def pmCut : Cut2 := mkCut keccakT.dirty 8219 [] [] []

/-- The drain's end's test, as `jne` takes it: the row's index not a multiple of `2^14`. -/
def chunkNC : SBool := chunkC.not

/-- The drain's end's writes: the row's index at `48(%rsp)`, `nbump`, the row's staged bytes. -/
def limDrK : List (Nat × Nat × Nat) := [(0, 56, 64), (1, 265, 266), (0, 536, 688)]

/-- `push_mut`'s leaf's writes: the return slot, the new chunk's staged header. -/
def limPm : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 1544, 1568)]

/-- What `push_mut` writes of the frame: the chunks' `Vec` (table `5`'s first 24 bytes). -/
def climPm : List (Nat × Nat × Nat) := [(0, 1432, 1456)]

/-- **The new chunk's checks**: the drain's end to the last chunk's header or to `malloc`;
after `malloc` to `push_mut` (RDI the chunks' `Vec`, RSI the staged header); `push_mut`'s return
to the last chunk's header. -/
def newKChecks (drained0 drained1 mret1 pm : SState) : List Bool := [
  edgeOk2 (σHdr keccakT) (drainedCut keccakT) (hdrCut keccakT) 3 drained1 limDrK &&
    (low ((drainedCut keccakT).dirty ++ limDrK)).all
      (covered (σHdr keccakT) [] (drainedCut keccakT) (hdrCut keccakT)) &&
    highBorn (drainedCut keccakT) ((drainedCut keccakT).dirty ++ limDrK),
  callOk2 [] [(.rax, 48)] [] (drainedCut keccakT) (mretCut keccakT) 3 drained0
      ((0, 0, 8) :: limDrK) [] [] &&
    writesWithin drained0 ((0, 0, 8) :: limDrK) &&
    (low ((drainedCut keccakT).dirty ++ (0, 0, 8) :: limDrK ++ [])).all
      (covered [] (exOf [(.rax, 48)] []) (drainedCut keccakT) (mretCut keccakT)) &&
    highBorn (drainedCut keccakT) ((drainedCut keccakT).dirty ++ (0, 0, 8) :: limDrK ++ []) &&
    drained0.reg .rdi == some (.lit (16384 * 176)) && drained0.reg .rsp == some (.ptr 0 0),
  callOk2 [] [] [] (mretCut keccakT) pmCut 3 mret1 limPm climPm [] &&
    writesWithin mret1 limPm &&
    (low ((mretCut keccakT).dirty ++ limPm ++ climPm)).all (covered [] [] (mretCut keccakT) pmCut) &&
    highBorn (mretCut keccakT) ((mretCut keccakT).dirty ++ limPm ++ climPm) &&
    mret1.reg .rdi == some (.ptr 0 1432) && mret1.reg .rsi == some (.ptr 0 1544) &&
    mret1.reg .rsp == some (.ptr 0 0),
  edgeOk2 (σHdr keccakT) pmCut (hdrCut keccakT) 3 pm [] &&
    (low (pmCut.dirty ++ [])).all (covered (σHdr keccakT) [] pmCut (hdrCut keccakT)) &&
    highBorn pmCut (pmCut.dirty ++ [])]

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Row
