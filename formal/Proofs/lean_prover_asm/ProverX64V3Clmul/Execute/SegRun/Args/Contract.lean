module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Shim.Spec
public import ProverX64V3Clmul.Execute.SegRun.Contract
public import Bridge.ProverX64V3Clmul.Code.Execute.PredictionArgs
public import ProverX64V3Clmul.Execute.SegRun.HashTableEraseMem
public import ProverX64V3Clmul.Execute.SegRun.HashTableSeg

/-!
# `Prediction::args`' contract (x86-64)

`Prediction::args(&self, k)` (`segments.rs:99`), ingested as
`ProverX64V3Clmul.Execute.PredictionArgs`, returns iteration `k`'s argument cells as a
`HashMap<u32, Cell>` (`BuildHasherDefault<Fold>`, a zero-sized hasher, so the map is its
`RawTable`'s 32 bytes). For each argument `(o, cell, ratio)` it inserts the key
`start(k).fp + o` (`u32` arithmetic) with the cell's word times `ratio ^ (k - 2)`: `F64::pow` is
inlined, square-and-multiply on the exponent low bit first, its product and square `F64::inv`'s
(`Args.Pow`). The table is reserved for the arguments' count first (`reserve_rehash`), so an insert
never grows it; hashbrown's static empty table (no block) stays when there are no arguments.

`ArgsPre rt S σ p hc hd ha`: the runtime with `S` bytes for `reserve_rehash` below the function's
own `argsFrame`; the direction flag clear and RSP `8` modulo `16`; the prediction at RSI
(`PredAt`) with its arguments' `Vec` at `+ 56` (`ArgsAt`, header `ha`); RDI the result's 32 bytes,
data memory apart from the stack, the runtime's memory, its GOT slots and the live blocks; the
prediction's 96 bytes and the arguments' `48 len` bytes read-only areas (`OwnArea`'s shape) apart
from the result; the constants the code and the seeds' `reserve_rehash` read (`emptyTable`,
hashbrown's empty table, which the function copies; `argsConsts`, 16-aligned: the static empty
group, the products' lookups, `.LCPI502_2`, and the rehash's sixteen `DELETED` bytes) read-only
areas holding their bytes, apart from the result; `k` (RDX) at least `2`; the arguments' offsets
distinct and their cells below `2 ^ 32`, so that the `u32` keys are the model's (`predArgs`) and
distinct.

`ArgsPost`: memory changes as `RtPost` allows with the result given; the result is a
`RawTable<(u32, Cell)>`, the generic table (`ProverAsm.Runtime.HashTable.RawTable Nat Cell`, so
that `retain`'s erase lemmas apply) holding `seedMap (predArgs p k)` under `Fold`'s hash, in memory
as `RawTableAtBy` with 40-byte buckets (`seedEntryAt`), its control bytes 16-aligned; its block
(`cellTableBlock`) handed out and live, or hashbrown's static empty table (mask and items `0`, its
control bytes the static empty group) and the live blocks unchanged. `SeedTableAt.toCell`: such a table is the segments' `CellTableAt` of
`t.toSeg`.

The contract is a `SpecOrAbort`: a failed allocation in `reserve_rehash` is its only stop
(`capacity_overflow` needs `2 ^ 60` cursors, `ArgsPre.cursors`). The callee is the seeds' `reserve_rehash`
(`SeedsReserveSpec`, `Seeds/Contract.lean`: the only table that it grows is the static empty one).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Args

open ProverX64V3Clmul.Runtime (SpecOrAbort)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Cell)
open ProverAsm.Model.Segments (Prediction Arg predArgs foldHash)
open ProverAsm.Runtime.HashTable (RawTable RawTableAtBy)

@[expose] public section

/-- `Prediction::args`' frame: six pushes, 168 bytes of locals, the return slot of its calls. -/
def argsFrame : Nat := 224

/-- An `Arg`'s bytes in the arguments' `Vec` (`(u32, Cell, F64)`). -/
def argBytes : Nat := 48

/-- hashbrown's `RawTable<(u32, Cell)>`'s block for a table of `mask + 1` buckets at `ctrl`: the
40-byte buckets below the control bytes, the control bytes and the trailing group. -/
def cellTableBlock (ctrl : BitVec 64) (mask : Nat) : Region :=
  (ctrl - BitVec.ofNat 64 (40 * (mask + 1)), 40 * (mask + 1) + mask + 1 + 16)

/-- A seeds' bucket's entry: the key (`u32`) at `0`, the cell at `8`; the padding unknown. -/
def seedEntryAt (d : DataMem) (b : BitVec 64) (k : Nat) (c : Cell) : Prop :=
  WordAt d b 4 k ∧ CellAt d (b + 8#64) c

/-- **The seeds' table at `a` holds `mp`**: the generic `RawTable<(u32, Cell)>` `t`, 40-byte
buckets, holding `mp` under `Fold`'s hash. -/
def SeedTableAt (d : DataMem) (a ctrl : BitVec 64) (t : RawTable Nat Cell)
    (mp : Nat → Option Cell) : Prop :=
  RawTableAtBy 40 seedEntryAt d a ctrl t ∧ t.Rep foldHash mp

/-- **A seeds' table is the segments' `CellTableAt`** of its `toSeg`. -/
theorem SeedTableAt.toCell {d : DataMem} {a ctrl : BitVec 64} {t : RawTable Nat Cell}
    {mp : Nat → Option Cell} (h : SeedTableAt d a ctrl t mp) : CellTableAt d a ctrl t.toSeg mp where
  hdr := ⟨h.1.ptr, h.1.mask, h.1.items, h.1.ctrlBytes⟩
  full i hi hf := h.1.elems i hi hf
  rep := h.2.toSeg

/-- hashbrown's empty `RawTable<T>` (`RawTable::NEW`): the static empty group's address, then
`bucket_mask`, `growth_left` and `items` all `0`. -/
def emptyTableLabel : Label := ".Lanon.607ba1a7bd7acfc380732952602b524f.15"

/-- hashbrown's static empty group (`Group::static_empty`): sixteen `EMPTY` bytes. -/
def emptyGroupLabel : Label := ".Lanon.607ba1a7bd7acfc380732952602b524f.14"

/-- `.LCPI502_0`: `F64::inv`'s product's lookup (`Args.Pow`). -/
def mulLookupLabel : Label := ".LCPI502_0"

/-- `.LCPI502_1`: the scaled lanes' lookup (`gSpill`). -/
def lanesLookupLabel : Label := ".LCPI502_1"

/-- `.LCPI502_2`: the qwords `0` and `-1`, `vpsubq`'s operand for `growth_left -= x`,
`items += 1`. -/
def stepLabel : Label := ".LCPI502_2"

/-- The seeds' `reserve_rehash`'s constant pool `.LCPI276_0`: sixteen `DELETED` bytes. -/
def seedsPoolLabel : Label := ".LCPI276_0"

/-- The seeds' constant pools, as `RehashSpecFor` takes them. -/
def seedsPools : List (Label × List UInt8) := [(seedsPoolLabel, List.replicate 16 HashTable.ctrlDeleted)]

/-- The 16-aligned constants of 16 bytes the code and the seeds' `reserve_rehash` read: the static
empty group, the two lookups, `.LCPI502_2`, the rehash's pool. -/
def argsConsts : List (Label × List UInt8) :=
  [(emptyGroupLabel, List.replicate 16 HashTable.ctrlEmpty),
    (mulLookupLabel, [0, 27, 54, 45, 108, 119, 90, 65, 216, 195, 238, 245, 180, 175, 130, 153]),
    (lanesLookupLabel, [0, 27, 45, 54, 90, 65, 119, 108, 175, 180, 130, 153, 245, 238, 216, 195]),
    (stepLabel, List.replicate 8 0 ++ List.replicate 8 255),
    (seedsPoolLabel, List.replicate 16 HashTable.ctrlDeleted)]

/-- `RawTable<(u32, Cell)>::reserve_rehash::<make_hasher<u32, Cell, Fold>>`, the seeds' copy. -/
def seedsRehashLabel : Label :=
  "_RINvMs6_NtCs3BTM885nGDo_9hashbrown3rawINtB6_8RawTableTmNtNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu7execute4CellEE14reserve_rehashNCINvNtB8_3map11make_hashermBR_INtNtCskADBYZwJmSU_4core4hash18BuildHasherDefaultNtBT_4FoldEE0EBX_"

/-- `n` bytes at `a` that `Prediction::args` reads, for a call with `S` bytes of stack below its
frame: data memory, not wrapping, apart from the stack and none of them the runtime's. -/
def ArgsArea [Kraken.Labels] (S : Nat) (σ : RtState) (m : MachineData) (a : BitVec 64) (n : Nat) :
    Prop :=
  Mapped m.dmem a n ∧ NoWrap a n ∧
    (∀ i < n, ¬ scratchRet m (S + argsFrame) (a + BitVec.ofNat 64 i)) ∧
    ∀ i < n, ¬ σ.own (a + BitVec.ofNat 64 i)

/-- **`Prediction::args`' precondition** but for the hole, iteration `k` (RDX) of the prediction `p` at RSI: what a claim's ghost run has too, whose memory
keeps its marks in the hole. -/
structure ArgsPreG [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (p : Prediction Arg)
    (hc hd ha : VecHdr) (m : MachineData) : Prop where
  rt : RtPre rt (S + argsFrame) σ m
  df : m.df = false
  align : (rspOf m).toNat % 16 = 8
  pred : PredAt m.dmem (reg m .rsi) hc hd p
  args : ArgsAt m.dmem (reg m .rsi + 56#64) ha p.args
  predArea : ArgsArea S σ m (reg m .rsi) predBytes
  argsArea : ArgsArea S σ m ha.ptr (argBytes * p.args.length)
  out : Mapped m.dmem (reg m .rdi) 32
  outNoWrap : NoWrap (reg m .rdi) 32
  outStack : Apart (reg m .rdi) 32 (rspOf m - BitVec.ofNat 64 (S + argsFrame)) (S + argsFrame + 8)
  outOwn : NotOwned σ [(reg m .rdi, 32)]
  outGot : GotApart (reg m .rdi) 32
  outPred : Apart (reg m .rdi) 32 (reg m .rsi) predBytes
  outArgs : ∀ i < argBytes * p.args.length, ¬ InRange (reg m .rdi) 32 (ha.ptr + BitVec.ofNat 64 i)
  table : ArgsArea S σ m (addrOf emptyTableLabel) 32
  tableWords : WordAt m.dmem (addrOf emptyTableLabel) 8 (addrOf emptyGroupLabel).toNat ∧
    ∀ i < 3, WordAt m.dmem (addrOf emptyTableLabel + BitVec.ofNat 64 (8 * (i + 1))) 8 0
  outTable : Apart (reg m .rdi) 32 (addrOf emptyTableLabel) 32
  consts : ∀ q ∈ argsConsts, ArgsArea S σ m (addrOf q.1) 16 ∧ BytesAt m.dmem (addrOf q.1) q.2 ∧
    (addrOf q.1).toNat % 16 = 0 ∧ Apart (reg m .rdi) 32 (addrOf q.1) 16
  groupPool : Apart (addrOf emptyGroupLabel) 16 (addrOf seedsPoolLabel) 16
  k2 : 2 ≤ (reg m .rdx).toNat
  /-- The shorter of the predicted cursors and their steps: a `Vec<u64>`'s buffer is below `2 ^ 63` bytes. So `capacity_overflow` is not reached. -/
  cursors : min p.at2.cursors.length p.dcur.length < 2 ^ 60
  nodup : (p.args.map (·.1)).Nodup
  fits : ∀ a ∈ p.args, (p.start (reg m .rdx).toNat).fp + a.1 < 2 ^ 32

/-- **`Prediction::args`' precondition**. -/
structure ArgsPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (p : Prediction Arg)
    (hc hd ha : VecHdr) (m : MachineData) : Prop extends ArgsPreG rt S σ p hc hd ha m where
  /-- No byte of the hole is data memory (`SeedsReserveSpec`). -/
  hole : HoleUnmapped m.dmem

/-- **`Prediction::args`' postcondition**: the result a `RawTable<(u32, Cell)>` holding iteration
`k`'s arguments (`SeedTableAt`), its control bytes 16-aligned, its block handed out (none of it
the result's: `reserve_rehash`'s allocation, no gift, of at least four buckets) and live unless it
is hashbrown's static empty table (`RawTable::NEW`, its control bytes the static empty group), the live blocks up to their order; memory changed as `RtPost` allows with the result
given, the runtime owning no byte it did not own but unmapped ones (it frees nothing); the hole
left alone (`HoleKept`). -/
def ArgsPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (p : Prediction Arg)
    (m m' : MachineData) : Prop :=
  ∃ (σ' : RtState) (ctrl : BitVec 64) (t : RawTable Nat Cell),
    RtPost rt (S + argsFrame) σ σ' (InRange (reg m .rdi) 32) m m' ∧ m'.df = false ∧ HoleKept m m' ∧
    (∀ q, σ'.own q → σ.own q ∨ (m.dmem.get? q).isNone) ∧
    SeedTableAt m'.dmem (reg m .rdi) ctrl t (seedMap (predArgs p (reg m .rdx).toNat)) ∧
    ((t.mask = 0 ∧ t.items = 0 ∧ ctrl = addrOf emptyGroupLabel ∧ σ'.live.Perm σ.live) ∨
      (3 ≤ t.mask ∧ σ'.live.Perm (cellTableBlock ctrl t.mask :: σ.live) ∧
        Handed (S + argsFrame) σ σ' (fun _ ↦ False) m m' (cellTableBlock ctrl t.mask).1
          (cellTableBlock ctrl t.mask).2))

/-- **The contract of `Prediction::args`** (`SeedsReserveSpec` its callee's). -/
def ArgsSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ (p : Prediction Arg) hc hd ha, SpecOrAbort (Kraken.label! PredictionArgs.entryLabel)
    (ArgsPre rt S σ p hc hd ha) (ArgsPost rt S σ p)

end

end ProverX64V3Clmul.Execute.SegRun.Args
