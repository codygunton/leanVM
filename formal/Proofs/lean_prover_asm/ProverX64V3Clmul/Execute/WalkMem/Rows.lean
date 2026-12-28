module

public import Bridge.ProverAsm.Statement.TranscriptTier.Layout
public import Bridge.ProverAsm.Statement.Runtime.Basic
public import ProverAsm.Model.Trace.Counts

/-!
# `walk`'s rows in memory (x86-64)

The `RowSet` (`trace.rs:201`) a walk pushes its rows on: six `Rows<_>` (`xor`, `mul`, `set`,
`deref`, `jump`, `keccak`, in memory at `0`, `32`, … in the order `rowBytes` gives their sizes),
each its chunks' `Vec<Vec<_>>` (chunks of `CHUNK = 16384` rows) and its row count. `RowSetAt` is
the shape (the headers, which an error's frees walk); the rows' bytes are the kit's (`Held`).

`RowsPushed` is a step's push (`Rows::push`, inlined in each op's handler): its row's bytes at the
end of its table's last chunk, a new chunk first when the last is full. The row's access counts
are its reads' from the cells' counts before the step (`rowCounts`, as `Trace.Rec.step` reads
them), its bytecode count its pc's before the step; walk::<Mem>'s loop holds these counts as the
times the steps handed so far read each cell (`esCnt`) and ran at each pc (`esBc`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

@[expose] public section

/-- The row sizes of the `RowSet`'s six `Rows<_>`, in memory order (each a `Rows` of 32 bytes:
its chunks' `Vec<Vec<_>>`, then its row count): 24, 24, `Srow`'s 16, 24, 24, `Krow`'s 176. -/
def rowBytes : List Nat := [24, 24, 16, 24, 24, 176]

/-- A `Rows<_>`'s chunks: the outer `Vec`'s header and each chunk's (`Vec<_>`, 24 bytes). -/
structure RowsHdr where
  outer : VecHdr
  chunks : List VecHdr

/-- The blocks a `Rows<_>` of rows of `size` bytes owns. -/
def RowsHdr.blocks (h : RowsHdr) (size : Nat) : List Region :=
  h.outer.block 24 ++ h.chunks.flatMap (·.block size)

/-- The blocks a `RowSet` owns. -/
def rowSetBlocks (rh : List RowsHdr) : List Region :=
  (rh.zip rowBytes).flatMap fun p ↦ p.1.blocks p.2

/-- A chunk's rows: `CHUNK = 1 << 14`. -/
abbrev chunkRows : Nat := 16384

/-- **A `Rows<_>` at `a` has the shape `h` and `n` rows** (32 bytes): its chunks' `Vec` (`h.outer`,
of `h.chunks.length` chunks) at `0`, `n` at `24`; one chunk per started `CHUNK` rows, each a `Vec`
header of capacity `CHUNK` (`Vec::with_capacity(CHUNK)`) holding its share of the `n` rows. -/
def RowsAt (d : DataMem) (a : BitVec 64) (h : RowsHdr) (n : Nat) : Prop :=
  VecHdrAt d a h.outer h.chunks.length ∧ WordAt d (a + 24#64) 8 n ∧
    h.chunks.length = (n + chunkRows - 1) / chunkRows ∧
    ∀ i (hi : i < h.chunks.length), h.chunks[i].cap.toNat = chunkRows ∧
      VecHdrAt d (h.outer.ptr + BitVec.ofNat 64 (24 * i)) h.chunks[i] (min chunkRows (n - chunkRows * i))

/-- **The chunks of a `Rows<_>` lie as the build reads them**: the `Vec` of the chunks and each chunk at an
address that is not `0` and 8-byte aligned (`Vec::new`'s dangling `8`, or the allocator's). -/
def RowsHdr.Form (h : RowsHdr) : Prop :=
  (h.outer.ptr ≠ 0 ∧ h.outer.ptr.toNat % 8 = 0) ∧ ∀ c ∈ h.chunks, c.ptr ≠ 0 ∧ c.ptr.toNat % 8 = 0

/-- **The six tables' chunks lie as the build reads them** (`RowsHdr.Form`). -/
def RowSetForm (rh : List RowsHdr) : Prop := ∀ h ∈ rh, h.Form

/-- **The `RowSet` at `a` has the shape `rh`** (192 bytes): six `Rows<_>`, the `j`th at `32 j`
(`RowsAt`). The rows themselves are `MemWalkKit.Held`'s. -/
def RowSetAt (d : DataMem) (a : BitVec 64) (rh : List RowsHdr) : Prop :=
  rh.length = 6 ∧ ∀ j (hj : j < rh.length), ∃ n, RowsAt d (a + BitVec.ofNat 64 (32 * j)) rh[j] n

/-! ## A step's row -/

open ProverAsm.Model.Trace (Emit)
open ProverAsm.Model.Trace (esCnt esBc cntBump readCountsN rowCounts countsOf rowCounts_one
  rowCounts_three esCnt_append esBc_append)
open LeanVM.Semantics (LeanIsaInstruction)

/-- The table a step's instruction pushes its row on, in the `RowSet`'s order. -/
def tableOf : LeanIsaInstruction → Nat
  | .xor .. => 0
  | .mulNative .. => 1
  | .setConstant .. => 2
  | .deref .. => 3
  | .jump .. => 4
  | .keccak .. => 5

/-- **A step's row's fields**, `(offset, bytes, value)`, the step `e` with access counts `cs` and
bytecode count `br`, in rustc's layout: `Xrow`, `Drow`, `Jrow` (24 bytes) and `Srow` (16) `pc`, `fp`,
the counts, `bytecode_read`, as `u32`s; `Krow` (176) `placed` at `0`, the counts at `32`, `fill` at
`152`, `pc`, `fp`, `bytecode_read` at `160`, `164`, `168`.
The asm's layout is checked by `E5.Row.krow_layout`, from the walks of `.LBB484_961` and `.LBB484_969`. -/
def rowFields (e : Emit) (cs : List Nat) (br : Nat) : List (Nat × Nat × Nat) :=
  match e.ins with
  | .keccak .. =>
    (List.range 4).map (fun i ↦ (8 * i, 8, (e.placed[i]!).toNat)) ++
      (List.range cs.length).map (fun i ↦ (32 + 4 * i, 4, cs.getD i 0)) ++
      [(152, 8, e.fill.toNat), (160, 4, e.pc.toNat), (164, 4, e.fp.toNat), (168, 4, br)]
  | _ =>
    [(0, 4, e.pc.toNat), (4, 4, e.fp.toNat)] ++
      (List.range cs.length).map (fun i ↦ (8 + 4 * i, 4, cs.getD i 0)) ++ [(8 + 4 * cs.length, 4, br)]

/-- Table `j`'s shape in `rh`. -/
def tableHdr (rh : List RowsHdr) (j : Nat) : RowsHdr := rh.getD j ⟨⟨0, 8⟩, []⟩

/-- Where row `n` of a table of shape `h`, rows of `size` bytes, sits: row `n % CHUNK` of chunk
`n / CHUNK`. -/
def rowAddr (h : RowsHdr) (size n : Nat) : BitVec 64 :=
  (h.chunks.getD (n / chunkRows) ⟨0, 0⟩).ptr + BitVec.ofNat 64 (size * (n % chunkRows))

/-- **`Rows::push` of table `j`'s row `fs`** (`rowFields`), from `d` to `d'`, the `RowSet` at `rw`
going from the shape `rh` to `rh'`: the table's `n` rows become `n + 1`; when `n` fills its chunks
(`n % CHUNK = 0`) one new chunk of capacity `CHUNK` (the outer `Vec` perhaps grown), else the same
chunks; the other tables' shapes kept; the row's fields at row `n % CHUNK` of chunk `n / CHUNK`; of
the `RowSet`'s 192 bytes and its blocks, only table `j`'s 32 bytes, its outer `Vec`'s block and the
row's bytes changed. -/
def RowPushed (d d' : DataMem) (rw : BitVec 64) (rh rh' : List RowsHdr) (j : Nat)
    (fs : List (Nat × Nat × Nat)) : Prop :=
  ∃ n, RowSetAt d rw rh ∧ RowSetAt d' rw rh' ∧ j < 6 ∧
    RowsAt d (rw + BitVec.ofNat 64 (32 * j)) (tableHdr rh j) n ∧
    RowsAt d' (rw + BitVec.ofNat 64 (32 * j)) (tableHdr rh' j) (n + 1) ∧
    (∀ i, i ≠ j → rh'[i]? = rh[i]?) ∧
    (∃ new : List VecHdr, (tableHdr rh' j).chunks = (tableHdr rh j).chunks ++ new ∧
      new.length = if n % chunkRows = 0 then 1 else 0) ∧
    (∀ f ∈ fs, WordAt d' (rowAddr (tableHdr rh' j) (rowBytes.getD j 0) n + BitVec.ofNat 64 f.1)
      f.2.1 f.2.2) ∧
    ∀ p, InRange rw 192 p ∨ InRegions (rowSetBlocks rh) p →
      ¬ InRange (rw + BitVec.ofNat 64 (32 * j)) 32 p →
      ¬ InRegions ((tableHdr rh j).outer.block 24) p →
      ¬ InRange (rowAddr (tableHdr rh' j) (rowBytes.getD j 0) n) (rowBytes.getD j 0) p →
      d'.get? p = d.get? p

/-- **A step's rows pushed**: the step `e`'s row on its instruction's table (`tableOf`), its access
counts its reads' from the cells' counts `mc` before it (`rowCounts`), its bytecode count its pc's
`bc` before it. -/
def RowsPushed (d d' : DataMem) (rw : BitVec 64) (rh rh' : List RowsHdr) (mc bc : Nat → Nat)
    (e : Emit) : Prop :=
  RowPushed d d' rw rh rh' (tableOf e.ins) (rowFields e (rowCounts e mc) (bc e.pc.toNat))

/-- **Table `j`'s rows of the steps `es'`**, after the steps `es`: each step's fields (`rowFields`) with
the counts of the steps before it, in order. -/
def stepRows (j : Nat) : List Emit → List Emit → List (List (Nat × Nat × Nat))
  | _, [] => []
  | es, e :: es' =>
    (if tableOf e.ins = j then [rowFields e (rowCounts e (esCnt es)) (esBc es e.pc.toNat)] else []) ++
      stepRows j (es ++ [e]) es'

/-- **The steps `es'`'s rows appended** after the steps `es`', from `d` to `d'`, the `RowSet` at `rw`
going from the shape `rh` to `rh'`: each table's rows and theirs (`stepRows`), its old chunks still its
first; the new rows' fields in place; the old blocks' bytes kept, but the chunks' `Vec`s' and the new
rows'. One step at a time (`RowsPushed`) or all at once (`RowSet::append`): it does not say in what
order the rows were written. -/
def RowsAppended (d d' : DataMem) (rw : BitVec 64) (rh rh' : List RowsHdr) (es es' : List Emit) : Prop :=
  ∃ n : Nat → Nat, RowSetAt d rw rh ∧ RowSetAt d' rw rh' ∧
    (∀ j < 6, RowsAt d (rw + BitVec.ofNat 64 (32 * j)) (tableHdr rh j) (n j) ∧
      RowsAt d' (rw + BitVec.ofNat 64 (32 * j)) (tableHdr rh' j) (n j + (stepRows j es es').length) ∧
      (tableHdr rh j).chunks <+: (tableHdr rh' j).chunks ∧
      ∀ i fs, (stepRows j es es')[i]? = some fs → ∀ f ∈ fs,
        WordAt d' (rowAddr (tableHdr rh' j) (rowBytes.getD j 0) (n j + i) + BitVec.ofNat 64 f.1) f.2.1 f.2.2) ∧
    ∀ p, InRegions (rowSetBlocks rh) p →
      (∀ j < 6, ¬ InRegions ((tableHdr rh j).outer.block 24) p ∧ ∀ i < (stepRows j es es').length,
        ¬ InRange (rowAddr (tableHdr rh' j) (rowBytes.getD j 0) (n j + i)) (rowBytes.getD j 0) p) →
      d'.get? p = d.get? p

/-- A `Vec<Lanes>`'s element: 25 lanes of 8 bytes. -/
abbrev lanesBytes : Nat := 200

end

end ProverX64V3Clmul.Execute.WalkMem
