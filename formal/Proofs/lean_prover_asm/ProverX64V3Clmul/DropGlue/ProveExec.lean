module

public import ProverX64V3Clmul.DropGlue.Contract
public import ProverAsm.Contract.Bus.Callees
public import ProverAsm.Bus.X64.LayoutTables.Contract
public import Bridge.ProverX64V3Clmul.Code.Witness.LayoutLayoutLayout
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafBusFormVec3
public import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFlushesFlushes
public import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutTableTable3

/-!
# The drop glue `cpu::prove_execution` calls on its own values (B2.7)

The drops of the values `prove_execution` builds and frees, not covered by package B-F's contracts:

- `drop_glue::<cpu::layout::Layout>` (`LayoutDropSpec`, the `layout_of` fragment's `Err` exit and the end): its three
  `Vec<Block>`s, each block's `Vec<Coord>` (a `sum` coordinate's own `Vec<Coord>` first, recursively), then the
  placements' buffer;
- `drop_glue::<[Vec<leaf::BusForm>; 3]>` (`BusForms3DropSpec`, the end): three `Vec<BusForm>`s, each form's two
  `Vec`s;
- `drop_glue::<verifier::layout::Flushes>` (`FlushesDropSpec`, after `bus_wiring`): the pushes' and the pulls'
  `Vec<Vec<Form>>`, each row's forms through `drop_glue::<[Form]>` (`DropFormsSpec`);
- `drop_glue::<[verifier::layout::Table]>` (`TablesDropSpec`, after the tables' columns): each table's columns' names,
  its columns' and its padding's buffers, its flushes (`FlushesDropSpec`).

`drop_glue::<(Vec<Vec<F64>>, Vec<Vec<F64>>)>` is `VecVec2DropSpec`.

The first two are pure: the addresses they free and the bytes they read follow from memory, in the order of the
code, and their contracts are `GlueSpec`s. The last two free `Form`s' B-trees through `DropFormsSpec`, which gives
the forms' blocks back in an order of its own (`σ.live.Perm`); their contracts are stated as `DropFormsSpec` is, over
lane A's shapes (`FlushesShape`, `TableShape`), with its `Perm`.

The layouts, from the pinned assembly (`.Lfunc_begin328`, `350`, `459`, `1169`, `1170`): a `Vec` is
`(cap, ptr, len)` and owns its buffer when its capacity is not `0`. `Layout`: `push`, `pull`, `count` at `0`, `24`,
`48`, a `Block` 40 bytes, its `Vec<Coord>` at `0`; the placements' `Vec` at `72`. A `Coord` is 32 bytes, its tag a
`u32` at `0`, `sum`'s (`6`, the only tag `≥ 6`) `Vec<Coord>` at `8` (`cmpl $6, -40(%r15)`, `leaq -32(%r15)`). A
`BusForm` is 72 bytes, its two `Vec`s at `0` and `24` (`cmpq $0, -32(%r12)`, `cmpq $0, -8(%r12)` from `32`). The
`Flushes`' rows' `Vec<Form>`s are 24 bytes apart, their forms dropped as a slice (`movq 8(%rbp)`, `movq 16(%rbp)`);
a `Table` is 104 bytes, its flushes at `48` (`addq $48, %r12`).
-/

namespace ProverX64V3Clmul.DropGlue

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement.Commit (off)
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Statement.TranscriptTier (BlocksLive NotOwned stackRegion Disjoint)
open ProverAsm.Bus.X64.LayoutTables (FlushesShape FlushesAt TableShape TableAt dropFormsLabel DropFormsSpec)

@[expose] public section

/-! ## `Layout` -/

mutual

/-- The addresses the drop of the `Coord` `c` at `a` frees: a `sum`'s coordinates' `Vec`'s. -/
def coordFree (d : DataMem) (a : BitVec 64) : ProverAsm.Model.Layout.Coord → List (BitVec 64)
  | .sum cs => coordsVecFree d (off a 8) cs
  | _ => []

/-- The addresses the drop of the `Vec<Coord>` at `v` holding `cs` frees: each coordinate's, then its buffer. -/
def coordsVecFree (d : DataMem) (v : BitVec 64) (cs : List ProverAsm.Model.Layout.Coord) : List (BitVec 64) :=
  coordsFree d (ptrOf d v 1) cs ++ vecFree d v

/-- The addresses the drops of the `Coord`s `cs` from `p`, 32 bytes apart, free. -/
def coordsFree (d : DataMem) (p : BitVec 64) : List ProverAsm.Model.Layout.Coord → List (BitVec 64)
  | [] => []
  | c :: cs => coordFree d p c ++ coordsFree d (off p 32) cs

end

mutual

/-- The bytes the drop of the `Coord` `c` at `a` reads in heap blocks: a `sum`'s coordinates'. -/
def coordReads (d : DataMem) (a : BitVec 64) : ProverAsm.Model.Layout.Coord → List HeapBlock
  | .sum cs => coordsVecReads d (off a 8) cs
  | _ => []

/-- The bytes the drop of the `Vec<Coord>` at `v` holding `cs` reads in heap blocks: its coordinates, then theirs. -/
def coordsVecReads (d : DataMem) (v : BitVec 64) (cs : List ProverAsm.Model.Layout.Coord) : List HeapBlock :=
  (if cs = [] then [] else [(ptrOf d v 1, 32 * cs.length)]) ++ coordsReads d (ptrOf d v 1) cs

/-- The bytes the drops of the `Coord`s `cs` from `p` read in heap blocks. -/
def coordsReads (d : DataMem) (p : BitVec 64) : List ProverAsm.Model.Layout.Coord → List HeapBlock
  | [] => []
  | c :: cs => coordReads d p c ++ coordsReads d (off p 32) cs

end

/-- The addresses the drops of the `Block`s `bs` from `p`, 40 bytes apart, free: each one's `Vec<Coord>`'s. -/
def blocksFree (d : DataMem) (p : BitVec 64) : List ProverAsm.Model.Layout.Block → List (BitVec 64)
  | [] => []
  | b :: bs => coordsVecFree d p b.coords ++ blocksFree d (off p 40) bs

/-- The bytes the drops of the `Block`s `bs` from `p` read in heap blocks. -/
def blocksReads (d : DataMem) (p : BitVec 64) : List ProverAsm.Model.Layout.Block → List HeapBlock
  | [] => []
  | b :: bs => coordsVecReads d p b.coords ++ blocksReads d (off p 40) bs

/-- The addresses the drop of the `Vec<Block>` at `v` holding `bs` frees: each block's, then its buffer. -/
def blocksVecFree (d : DataMem) (v : BitVec 64) (bs : List ProverAsm.Model.Layout.Block) : List (BitVec 64) :=
  blocksFree d (ptrOf d v 1) bs ++ vecFree d v

/-- The bytes the drop of the `Vec<Block>` at `v` holding `bs` reads in heap blocks: its blocks, then theirs. -/
def blocksVecReads (d : DataMem) (v : BitVec 64) (bs : List ProverAsm.Model.Layout.Block) : List HeapBlock :=
  (if bs = [] then [] else [(ptrOf d v 1, 40 * bs.length)]) ++ blocksReads d (ptrOf d v 1) bs

/-- **The addresses the drop of the `Layout` at `a` holding `L` frees**, in order: `push`'s, `pull`'s, `count`'s,
the placements' buffer. -/
def layoutFree (L : ProverAsm.Model.Layout.LayoutRs) (d : DataMem) (a : BitVec 64) : List (BitVec 64) :=
  blocksVecFree d a L.push ++ blocksVecFree d (off a 24) L.pull ++ blocksVecFree d (off a 48) L.count ++
    vecFree d (off a 72)

/-- The bytes the drop of the `Layout` at `a` holding `L` reads in heap blocks. -/
def layoutReads (L : ProverAsm.Model.Layout.LayoutRs) (d : DataMem) (a : BitVec 64) : List HeapBlock :=
  blocksVecReads d a L.push ++ blocksVecReads d (off a 24) L.pull ++ blocksVecReads d (off a 48) L.count

/-- **`drop_glue::<Layout>`'s contract**, the `Layout` at RDI the model's `L` (`ProverAsm.Contract.Bus.Callees.LayoutAt`),
its 88 bytes read: `GlueSpec`'s, the hole left alone (`HoleKept`, its frees'). It always returns (`Spec`: the drop
only frees). -/
def LayoutDropSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ L σ bl, Spec (Kraken.label! ProverX64V3Clmul.Witness.LayoutLayoutLayout.entryLabel)
    (fun m ↦ ProverAsm.Contract.Bus.Callees.LayoutAt m.dmem (reg m .rdi) L ∧
      GluePre rt S σ [(reg m .rdi, 88)] (layoutFree L m.dmem (reg m .rdi)) (layoutReads L m.dmem (reg m .rdi)) bl m)
    (fun m m' ↦ GluePost rt S σ bl m m' ∧ HoleKept m m')

/-! ## `[Vec<BusForm>; 3]` -/

/-- The addresses the drop of a `BusForm` at `e` frees: its two `Vec`s' buffers. -/
def busFormFree (d : DataMem) (e : BitVec 64) : List (BitVec 64) := vecFree d e ++ vecFree d (off e 24)

/-- The addresses the drop of the `Vec<BusForm>` at `v` frees: each form's, then its buffer. -/
def busFormsFree (d : DataMem) (v : BitVec 64) : List (BitVec 64) :=
  arrayFree 72 (ptrOf d v 1) (fieldOf d v 2) (busFormFree d) ++ vecFree d v

/-- The bytes the drop of the `Vec<BusForm>` at `v` reads in heap blocks: its forms. -/
def busFormsReads (d : DataMem) (v : BitVec 64) : List HeapBlock :=
  if fieldOf d v 2 = 0 then [] else [(ptrOf d v 1, 72 * fieldOf d v 2)]

/-- **`drop_glue::<[Vec<BusForm>; 3]>`'s contract**: three `Vec<BusForm>`s 24 bytes apart, 72 bytes read, each
`Vec` within its capacity; `GlueSpec`'s, the hole left alone (`HoleKept`). -/
def BusForms3DropSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ bl, Spec (Kraken.label! ProverX64V3Clmul.Bus.LeafBusFormVec3.entryLabel)
    (fun m ↦ (∀ j < 3, VecOk m.dmem (off (reg m .rdi) (24 * j))) ∧
      GluePre rt S σ [(reg m .rdi, 72)]
        ((List.range 3).flatMap fun j ↦ busFormsFree m.dmem (off (reg m .rdi) (24 * j)))
        ((List.range 3).flatMap fun j ↦ busFormsReads m.dmem (off (reg m .rdi) (24 * j))) bl m)
    (fun m m' ↦ GluePost rt S σ bl m m' ∧ HoleKept m m')

/-! ## `Flushes` and `[Table]` -/

/-- `drop_glue::<Flushes>`'s entry state, with `S` bytes of stack: the runtime's; the `Flushes` at RDI holding `f`
in the memory `s` (lane A's `FlushesAt`), its blocks live; its 48 bytes not the runtime's; they, the stack and its
blocks pairwise apart. -/
def FlushesDropPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState)
    (f : ProverAsm.Model.Layout.Verifier.FlushesRs) (s : FlushesShape) (m : MachineData) : Prop :=
  let rs := [(reg m .rdi, 48)]
  RtPre rt S σ m ∧ m.df = false ∧ FlushesAt m.dmem (reg m .rdi) f s ∧ BlocksLive σ m.dmem s.blocks ∧
    NotOwned σ rs ∧ Disjoint (rs ++ stackRegion m S :: s.blocks)

/-- The return of a drop that gives the blocks `bs` back: the runtime takes them (in some order), memory changed
only in them, the runtime's memory and the stack; the hole left alone; the direction flag clear. -/
def BlocksDropPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (bs : List (BitVec 64 × Nat))
    (m m' : MachineData) : Prop :=
  ∃ σ', RtPost rt S σ σ' (InRegions bs) m m' ∧ σ.live.Perm (bs ++ σ'.live) ∧ HoleKept m m' ∧ m'.df = false

/-- **`drop_glue::<Flushes>`'s contract.** -/
def FlushesDropSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ f s, Spec (Kraken.label! ProverX64V3Clmul.Verifier.LayoutFlushesFlushes.entryLabel)
    (FlushesDropPre rt S σ f s) (BlocksDropPost rt S σ s.blocks)

/-- `drop_glue::<[Table]>`'s entry state: the slice of `ts.length` tables at RDI (RSI its length), table `i`
104 bytes from the last, holding `ts[i]` in the memory `ss[i]` (lane A's `TableAt`), their blocks live; the slice's
bytes not the runtime's; they, the stack and the blocks pairwise apart. -/
def TablesDropPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState)
    (ts : List ProverAsm.Model.Layout.Verifier.TableRs) (ss : List TableShape) (m : MachineData) : Prop :=
  let rs := [(reg m .rdi, 104 * ts.length)]
  let bs := ss.flatMap TableShape.blocks
  RtPre rt S σ m ∧ m.df = false ∧ (reg m .rsi).toNat = ts.length ∧ ss.length = ts.length ∧
    (∀ i (h : i < ts.length) (h' : i < ss.length), TableAt m.dmem (off (reg m .rdi) (104 * i)) ts[i] ss[i]) ∧
    BlocksLive σ m.dmem bs ∧ NotOwned σ rs ∧ Disjoint (rs ++ stackRegion m S :: bs)

/-- **`drop_glue::<[Table]>`'s contract.** -/
def TablesDropSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ ts ss, Spec (Kraken.label! ProverX64V3Clmul.Verifier.LayoutTableTable3.entryLabel)
    (TablesDropPre rt S σ ts ss) (BlocksDropPost rt S σ (ss.flatMap TableShape.blocks))

end

end ProverX64V3Clmul.DropGlue
