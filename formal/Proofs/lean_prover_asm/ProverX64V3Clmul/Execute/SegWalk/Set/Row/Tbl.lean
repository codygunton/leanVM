module

public import ProverX64V3Clmul.Execute.SegWalk.Set.Row.Cuts
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.TblCuts

/-!
# `walk::<Segment>`'s `Set` handler (x86-64), `row`: table `2`'s drain and push

`RowKit.DT`'s instance for `Set`'s inlined `row(2)` and the row's push (`.LBB520_1005` to
`.LBB520_1545`): the directives, the registers the code keeps the drain's and the push's values in,
the pending counts' length in R14 (ghost 40, `bump`'s), the row's offset in its chunk `16 len`
(`shlq $4`, an `Srow`).

| cut | directive |
|---|---|
| `tag` | 5581, past `nbump`'s increment |
| `loop` | 5617 (`_1008`) |
| `grown` | 5626, after `grow_one<Fixup>` |
| `body` | 5601 (`_1007`) |
| `drained` | 5628 (`_1010`) |
| `mret` | 5640, after `malloc` |
| `pushed` | 5648 (`_1015`) |
| `hdrS` | 5651 |
| `hdr` | 5661 |
| `row` | 5666 (`_1018`) |
| `fin` | 9534 (`_1545`) |
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Set.Row

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegWalk.RowKit (DT)

@[expose] public section

/-- `RawVec<Srow>::grow_one`, a full chunk's (never called: the last chunk has room). -/
def srowGrowOneSym : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecNtNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5trace4SrowE8grow_oneBS_"

/-- `RawVec<Vec<Drow>>::grow_one`, the chunks' (shared with the other tables' by the compiler). -/
def chunksSym : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecINtNtB7_3vec3VecNtNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5trace4DrowEE8grow_oneB18_"

/-- The row's offset in its chunk, `16 len`, as `shlq $4` forms it. -/
def rowOffS (x : Sym) : Sym := mkBin .mul .W64 (.bin .shl .W64 x (.lit 4)) (.lit 1)

/-- **`Set`'s table `2`.** -/
def setT : DT where
  t := 2
  rb := 16
  off := 1216
  tag := tagCut.i
  loop := 5617
  body := 5601
  grown := 5626
  drained := 5628
  mret := 5640
  pushed := 5648
  hdrS := 5651
  hdr := 5661
  row := 5666
  fin := 9534
  tagRegs := [(.rdx, .ptr 1 0), (.r14, .var 40)]
  lenS := .var 40
  cur := .r12
  fl := .rbp
  n12 := .r14
  pl := .rbx
  ce := .r13
  blk := .rbx
  n := .r12
  outer := .r14
  n3 := .r13
  last := .r12
  len := .rbx
  rowOff := rowOffS
  endRegs := [(.rbp, .bin .add .W32 (.un (.bytes 0 4) .W64 (.var 33)) (.lit 1))]
  chunksSym := chunksSym
  rowGrowSym := srowGrowOneSym
  dirty := setDirty

/-- `bump`'s last cut is the kit's drain's start. -/
theorem tagCut_eq : tagCut = RowKit.tagCut setT := rfl

/-- The back edge is the kit's row's end. -/
theorem endCut_eq : endCut = RowKit.endCut setT := rfl

end

end ProverX64V3Clmul.Execute.SegWalk.Set.Row
