module

public import ProverX64V3Clmul.Runtime.FailStop
public import ProverX64V3Clmul.Execute.GrowOneAlloc
public import ProverX64V3Clmul.Execute.SegWalk.ErrCallees
public import ProverX64V3Clmul.Execute.WalkMem.Contract

/-!
# `walk::<Mem>`'s callees on the `Mem` (x86-64)

The contracts of the functions `walk::<Mem>` calls on its `Mem`, as its handlers' proofs
(`Execute/WalkMem/Pieces.lean`, B-E1…E5) take them:

| callee | contract | model |
|---|---|---|
| `Mem::grow(self, idx)` | `MemGrowSpec` | `Mem.grow` |
| `Mem::spread(out, self, c, &v)` | `MemSpreadSpec` | `Mem.spread` |
| `Mem::conflict(out, self, c, &v)` | `MemConflictSpec` | an error, the `Mem` unchanged |
| `Mem::link(self, a, b)` | `MemLinkSpec` | `Mem.link` |
| `GPow::extend(self.g, upto)` | `MemExtendSpec` | `Mem.gGrow`, the stride uncovered |
| `GPow::log_miss(self.g, x, bound)` | `MemLogMissSpec` | `GPow.logMiss` |
| `Index::insert(self.g.index, g^k, k)` | `MemNoteSpec` | `Mem.gNote`, `g^k` covered and not indexed |
| `RawVec<u32>::grow_one(self.unwritten_reads)` | `ReadsGrowOneSpec` | the `Mem` unchanged, the `Vec` not full |
| `walk::<Mem>::{closure#20}` | `SegWalk.KeccakFaultSpec` | shared with `walk::<Segment>` |

A call on the `Mem` at `ma` (`MemCallPre`, `MemCallPost`) steps the model's `Mem GPow`, held in
memory as `MemHeld`: `MemFullAt` and the facts a call needs (the regions apart, live, none the runtime's). The GPow ones are
`Hints.ExtendAbort`, `LogMissSpec` and `InsertSpec` at the `Mem`'s g-power table (`ma + 48`), as
the walk calls them; `Mem::grow`'s is `Grow.GrowSpec` on the `Mem`. Each contract is
over the stack `S` its proof needs; its one stop is a failed allocation (`SpecOrAbort`), but where the model fails (`Mem::spread`, `Mem::conflict`).

`Mem::conflict` has no success path: it always builds an `ExecError` (`Fault::Conflict`, tag `0`),
as `ExecError::new` makes it (`SegWalk.NewErrAt`). The walk calls it with a written cell, below
`used`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open ProverX64V3Clmul.Shim (SpecOrAlloc)
open ProverX64V3Clmul.Runtime (SpecOrAbort SpecOrFail)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters
open ProverAsm.Model.Execute (Mem Cell CellState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk (u32Arg OutOk NewErrAt SitesAt errBytes WordE GenTableAt)

@[expose] public section

/-! ## Labels -/

/-- `Mem::grow`. -/
def memGrowLabel : Label :=
  "_RNvMs9_NtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu7executeNtB5_3Mem4grow"
/-- `Mem::spread`. -/
def memSpreadLabel : Label :=
  "_RNvMs9_NtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu7executeNtB5_3Mem6spread"
/-- `Mem::link`. -/
def memLinkLabel : Label :=
  "_RNvMs9_NtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu7executeNtB5_3Mem4link"
/-- `Mem::conflict`. -/
def memConflictLabel : Label :=
  "_RNvMs9_NtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu7executeNtB5_3Mem8conflict"
/-- `RawVec<u32>::grow_one`, `lean_vm_core`'s copy: the links' `Vec<u32>`s and `spread`'s stack. -/
def u32GrowOneLabel : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecmE8grow_oneCsfRVUItdVKpH_23lean_vm_core_x86v3clmul"

/-! ## The `Mem` held -/

/-- Where the `Mem`'s machine lies: the `Mem`'s bytes and its blocks. -/
def memRegions (ma : BitVec 64) (hm : MemHdrs) (x : Mem GPow) : List Region :=
  (ma, memBytes) :: hm.blocks x

/-- **The `Mem` `x` at `ma` in memory `d`**, the runtime at `σ`: `MemFullAt` in the headers `hm`; its bytes data memory; its blocks live, positive; `bounded_dlog`'s table (`tb`); the
regions (`memRegions`) pairwise apart, apart from `TABLE` and its blocks and the module's constants,
none the runtime's or a GOT slot; the links' static empty group (`EmptyGroupOk`) apart from them and
from `TABLE`; no byte of the `Mem` in a live block (`liveOff`). -/
structure MemHeld [Kraken.Labels] (σ : RtState) (d : DataMem) (ma : BitVec 64) (hm : MemHdrs)
    (x : Mem GPow) (tb : Option GPowHdr) : Prop where
  full : MemFullAt d ma hm x
  mapped : Mapped d ma memBytes
  live : BlocksLive σ d (hm.blocks x)
  table : DlogTableAt σ d tb
  disj : Disjoint (memRegions ma hm x)
  notOwned : NotOwned σ (memRegions ma hm x)
  got : ∀ r ∈ memRegions ma hm x, GotApart r.1 r.2
  offTable : OffTable tb (memRegions ma hm x)
  consts : ConstsOff (memRegions ma hm x)
  vtable : ∀ r ∈ memRegions ma hm x, Apart (addrOf vtableLabel + 32#64) 8 r.1 r.2
  pos : ∀ b ∈ hm.blocks x, 0 < b.2
  liveOff : ∀ b ∈ σ.live, ∀ p, InRange b.1 b.2 p → ¬ InRange ma memBytes p
  empty : EmptyGroupOk σ d ma (memRegions ma hm x) ∧ (hm.t.mask = 0 → OffTable tb [(hm.ctrl, 16)])

/-! ## A call on the `Mem` -/

/-- **A call on the `Mem` `x` at `ma`**, the runtime at `σ`, with `S` bytes of stack below RSP
(and the 8 at RSP): the runtime's precondition, the direction flag clear, RSP `8` modulo `16`; the
`Mem` in memory (`MemHeld`); the module's constants, `TABLE`'s closure and its vtable (as the
g-power table's callees ask them), the vtable's word off `TABLE`'s memory; the stack apart from the `Mem`'s regions and its links' empty
group. -/
structure MemCallPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (ma : BitVec 64)
    (hm : MemHdrs) (x : Mem GPow) (tb : Option GPowHdr) (m : MachineData) : Prop where
  rt : RtPre rt S σ m
  df : m.df = false
  align : (rspOf m).toNat % 16 = 8
  held : MemHeld σ m.dmem ma hm x tb
  consts : HintsConsts σ m S
  vtable : VtableAt m.dmem ∧ VtableOffStack σ m S
  constsOff : ConstsOffTable
  tableOff : TableOffStack m S ∧ TableBlocksOffStack tb m S
  vtableTable : OffTable tb [(addrOf vtableLabel + 32#64, 8)]
  stack : ∀ r ∈ memRegions ma hm x, Apart r.1 r.2 (rspOf m - BitVec.ofNat 64 S) (S + 8)
  emptyStack : hm.t.mask = 0 → Apart hm.ctrl 16 (rspOf m - BitVec.ofNat 64 S) (S + 8)

/-- What a call on the `Mem` writes beside the stack and the runtime's memory: the `Mem`'s bytes
and its blocks. -/
def MemW (ma : BitVec 64) (hm : MemHdrs) (x : Mem GPow) (p : BitVec 64) : Prop :=
  InRegions (memRegions ma hm x) p

/-- The `Mem`'s bytes no callee writes: the program (`728`), the hint's name (`744`, 16 bytes) and
the pc (`764`, `u32`) a conflict reports. -/
def MemKept (ma : BitVec 64) (m m' : MachineData) : Prop :=
  ∀ i, (728 ≤ i ∧ i < 736) ∨ (744 ≤ i ∧ i < 760) ∨ (764 ≤ i ∧ i < 768) →
    m'.dmem.get? (ma + BitVec.ofNat 64 i) = m.dmem.get? (ma + BitVec.ofNat 64 i)

/-- **A call on the `Mem`, returned**: the `Mem` `x'` in memory in the headers `hm'` and
`bounded_dlog`'s table `tb'` (`MemHeld`), the links' table empty only if it was, at the same static
group; memory changed only in the `Mem` and its blocks (`MemW`),
in `W` and in `TABLE`'s memory, and stays mapped but the runtime's own and the `Mem`'s old blocks; the `Mem`'s program and conflict site kept (`MemKept`); the runtime
owns only what it owned, what was unmapped and the `Mem`'s old blocks; the `Mem`'s blocks swapped
for `hm'`'s, `TABLE`'s if built and the new blocks `eb` (an error's), each new one handed out, none of
`TABLE`'s new ones an error's; the direction flag clear; and the call's own result `ret hm' m'`. -/
def MemCallPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (ma : BitVec 64)
    (hm : MemHdrs) (x : Mem GPow) (tb : Option GPowHdr) (x' : Mem GPow) (W : BitVec 64 → Prop)
    (eb : List Region) (ret : MemHdrs → MachineData → Prop) (m m' : MachineData) : Prop :=
  m'.df = false ∧ ∃ (σ' : RtState) (hm' : MemHdrs) (tb' : Option GPowHdr),
    RtPostRel rt S σ σ' (fun p ↦ MemW ma hm x p ∨ W p ∨ TableMem tb' p) (InRegions (hm.blocks x)) m m' ∧ MemKept ma m m' ∧
    (∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions (hm.blocks x) p) ∧
    MemHeld σ' m'.dmem ma hm' x' tb' ∧ TableStep tb tb' ∧
    (hm'.t.mask = 0 → hm.t.mask = 0 ∧ hm'.ctrl = hm.ctrl) ∧
    LiveSwap σ σ' (hm.blocks x) (hm'.blocks x' ++ tableNew tb tb' ++ eb) ∧
    (∀ b ∈ hm'.blocks x' ++ eb, b ∈ hm.blocks x ∨
      Handed S σ σ' (InRegions (hm.blocks x)) m m' b.1 b.2) ∧
    (∀ b ∈ tableNew tb tb', Handed S σ σ' (InRegions (hm.blocks x)) m m' b.1 b.2 ∧ b ∉ eb) ∧
    ret hm' m'

/-! ## `Mem::grow` -/

/-- **`Mem::grow(self, idx)`** (RDI, RSI, `execute.rs:565`), `Machine::ensure`'s cold path: the
model's `grow`, `idx` a cell (`u32`) at or past `used`. -/
def MemGrowSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ hm (x : Mem GPow) tb, SpecOrAbort (Kraken.label! memGrowLabel)
    (fun m ↦ MemCallPre rt S σ (reg m .rdi) hm x tb m ∧ (reg m .rsi).toNat < 2 ^ 32 ∧
      x.used ≤ (reg m .rsi).toNat)
    (fun m m' ↦ MemCallPost rt S σ (reg m .rdi) hm x tb (x.grow (reg m .rsi).toNat)
      (fun _ ↦ False) [] (fun _ _ ↦ True) m m')

/-! ## `Mem::spread`, `Mem::conflict` -/

/-- **The program's sites from the `Mem` at `ma`, framed by `R`**: its program pointer (at `728`)
to the sites `ExecError::new` reads (`SitesAt`), which hold in every memory agreeing with `d` on
`R`, their bytes (`sitesFoot`) there among `R`. -/
def ProgSitesAt (d : DataMem) (ma : BitVec 64) (R : BitVec 64 → Prop) : Prop :=
  ∃ p : BitVec 64, WordAt d (ma + 728#64) 8 p.toNat ∧
    ∀ d' : DataMem, (∀ q, R q → d'.get? q = d.get? q) →
      SitesAt d' p ∧ ∀ q, SegWalk.sitesFoot d' p q → R q

/-- **The arguments of a call that may report a conflict**: the result's 104 bytes at RDI (`OutOk`)
and the word's 24 bytes at RCX (`OutOk`'s conditions: data memory apart from the stack, none the
runtime's or a GOT slot), each apart from the `Mem`'s regions and from `TABLE` and its blocks (`Mem::spread`
reads the word again after `Mem::grow`, which may write `TABLE`'s memory), the result apart from the
word and from the links' static empty group, from the read-only constants and from the vtable's
word (`Mem::spread` may write the result, and its callees read those after);
the word `v`; the strings `ExecError::new` reads (`ErrConstsAt`); the program's sites
(`ProgSitesAt`), whose reads `R`, which take in the strings, are mapped, none of the
runtime's, apart from the `Mem`'s regions, the result and the stack, and off `TABLE`'s memory
(`Mem::spread` calls `Mem::conflict` after `Mem::grow`, which may write it). -/
def ErrArgs [Kraken.Labels] (σ : RtState) (S : Nat) (ma : BitVec 64) (hm : MemHdrs) (x : Mem GPow)
    (tb : Option GPowHdr) (v : E) (m : MachineData) : Prop :=
  OutOk σ m S (reg m .rdi) errBytes ∧ OutOk σ m S (reg m .rcx) 24 ∧
    (∀ r ∈ memRegions ma hm x, Apart (reg m .rdi) errBytes r.1 r.2 ∧ Apart (reg m .rcx) 24 r.1 r.2) ∧
    OffTable tb [(reg m .rdi, errBytes)] ∧ OffTable tb [(reg m .rcx, 24)] ∧
    (hm.t.mask = 0 → Apart hm.ctrl 16 (reg m .rdi) errBytes) ∧
    Apart (reg m .rdi) errBytes (reg m .rcx) 24 ∧ ConstsOff [(reg m .rdi, errBytes)] ∧
    Apart (addrOf vtableLabel + 32#64) 8 (reg m .rdi) errBytes ∧ WordE m.dmem (reg m .rcx) v ∧
    ErrConstsAt σ m S ∧ ∃ R : BitVec 64 → Prop, ProgSitesAt m.dmem ma R ∧
    (∀ q, InRegions errConstRegions q → R q) ∧ ∀ q, R q → ¬ σ.own q ∧ (m.dmem.get? q).isSome ∧
      ¬ InRegions (memRegions ma hm x) q ∧ ¬ InRange (reg m .rdi) errBytes q ∧
      ¬ InRange (rspOf m - BitVec.ofNat 64 S) (S + 8) q ∧ ¬ TableMem tb q

/-- **`Mem::spread(out, self, c, &v)`** (RDI, RSI, EDX, RCX; `execute.rs:622`), into the
`Result<(), ExecError>` at `out`: the model's `spread`. `Ok` is the niche `-1` at `0`; an error is
the conflict's `ExecError` (`NewErrAt`, its fault `Fault::Conflict`, tag `0`, at the `Mem`'s pc (`764`);
its site's block `eb` new, none of the `Mem`'s blocks), and the `Mem` is then some `x'` the walk drops. -/
def MemSpreadSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ hm (x : Mem GPow) tb (v : E), SpecOrFail (Kraken.label! memSpreadLabel)
    (fun m ↦ MemCallPre rt S σ (reg m .rsi) hm x tb m ∧ ErrArgs σ S (reg m .rsi) hm x tb v m)
    (fun m ↦ ∃ e, x.spread (u32Arg m .rdx) v = .error e)
    (fun m m' ↦ let out := reg m .rdi
      match x.spread (u32Arg m .rdx) v with
      | .ok x' => MemCallPost rt S σ (reg m .rsi) hm x tb x' (InRange out errBytes) []
          (fun _ m' ↦ WordAt m'.dmem out 8 (2 ^ 64 - 1)) m m'
      | .error _ => ∃ x' eb, MemCallPost rt S σ (reg m .rsi) hm x tb x' (InRange out errBytes) eb
          (fun hm' m' ↦ ∃ f pc, NewErrAt m'.dmem out f pc eb ∧
            WordAt m.dmem (reg m .rsi + 764#64) 4 pc ∧ (∀ i < 4, f i = some 0) ∧
            ∀ b ∈ eb, b ∉ hm'.blocks x') m m')

/-- **`Mem::conflict(out, self, c, &v)`** (RDI, RSI, EDX, RCX; `execute.rs:643`), the cell `c`
below `used`: the `ExecError` of `Fault::Conflict` (tag `0`) at the `Mem`'s pc (`764`), its site's
block `eb` new, none of the `Mem`'s blocks; the `Mem` unchanged; `TABLE`'s `Once` word (at
`onceOff`) unchanged, so that a table not built stays not built and the error's block is none of
its blocks (`MemCallPost` alone would let the call build it). -/
def MemConflictSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ hm (x : Mem GPow) tb (v : E), Shim.SpecOrAlloc (Kraken.label! memConflictLabel)
    (fun m ↦ MemCallPre rt S σ (reg m .rsi) hm x tb m ∧ ErrArgs σ S (reg m .rsi) hm x tb v m ∧
      u32Arg m .rdx < x.used)
    (fun m m' ↦ let out := reg m .rdi
      ∃ eb, MemCallPost rt S σ (reg m .rsi) hm x tb x (InRange out errBytes) eb
        (fun hm' m' ↦ ∃ f pc, NewErrAt m'.dmem out f pc eb ∧
          WordAt m.dmem (reg m .rsi + 764#64) 4 pc ∧ (∀ i < 4, f i = some 0) ∧
          (∀ b ∈ eb, b ∉ hm'.blocks x) ∧
          ∀ w, WordAt m.dmem (addrOf tableLabel + BitVec.ofNat 64 onceOff) 4 w →
            WordAt m'.dmem (addrOf tableLabel + BitVec.ofNat 64 onceOff) 4 w) m m')

/-! ## `Mem::link` -/

/-- **`Mem::link`'s constant pools** (`memLinkPools`), for a call with `S` bytes of stack on the
regions `rs`: their bytes, 16-aligned, read-only data off the stack and off `TABLE`'s memory
(`Mem::grow` may write it), none the runtime's, apart from `rs`. -/
def LinkPoolsOk [Kraken.Labels] (σ : RtState) (m : MachineData) (S : Nat) (rs : List Region)
    (tb : Option GPowHdr) : Prop :=
  ProverAsm.Runtime.HashTable.PoolsAt m.dmem memLinkPools ∧
    OffTable tb (ProverAsm.Runtime.HashTable.poolRegions memLinkPools) ∧
    ∀ r ∈ ProverAsm.Runtime.HashTable.poolRegions memLinkPools, ConstArea σ m S r.1 r.2 ∧
      ∀ q ∈ rs, Apart r.1 r.2 q.1 q.2

/-- **`Mem::link(self, a, b)`** (RDI, ESI, EDX; `execute.rs:633`): the model's `link`. The code reads
its constant pools (`LinkPoolsOk`); each cell's list is short enough to double its capacity. -/
def MemLinkSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ hm (x : Mem GPow) tb, SpecOrAbort (Kraken.label! memLinkLabel)
    (fun m ↦ MemCallPre rt S σ (reg m .rdi) hm x tb m ∧
      LinkPoolsOk σ m S (memRegions (reg m .rdi) hm x) tb ∧ ∀ k, (x.links k).length < 2 ^ 59)
    (fun m m' ↦ MemCallPost rt S σ (reg m .rdi) hm x tb (x.link (u32Arg m .rsi) (u32Arg m .rdx))
      (fun _ ↦ False) [] (fun _ _ ↦ True) m m')

/-! ## The unwritten reads -/

/-- **`RawVec<u32>::grow_one(&mut self.unwritten_reads)`** (RDI `ma + 24`), as `Machine::read`
calls it on a full `Vec` (`execute.rs:674`): the model's `Mem` unchanged, its unwritten reads in
the new header `hm'.rd`, below its capacity. -/
def ReadsGrowOneSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ hm (x : Mem GPow) tb ma, SpecOrAbort (Kraken.label! u32GrowOneLabel)
    (fun m ↦ MemCallPre rt S σ ma hm x tb m ∧ reg m .rdi = ma + 24#64 ∧
      x.unwrittenReads.size = hm.rd.cap.toNat ∧ x.unwrittenReads.size < 2 ^ 59)
    (fun m m' ↦ MemCallPost rt S σ ma hm x tb x (fun _ ↦ False) []
      (fun hm' _ ↦ x.unwrittenReads.size < hm'.rd.cap.toNat) m m')

/-! ## The g-power table -/

/-- **`GPow::extend(&mut self.g, upto)`** (RDI `ma + 48`, RSI), as `Machine::g_grow` calls it
when `upto`'s stride is not covered: the model's `gGrow`. `upto` is below `MAX_INDEX`, `extend`'s assertion, so
only an allocation failure stops it. -/
def MemExtendSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ hm (x : Mem GPow) tb ma, SpecOrAbort (Kraken.label! gpowExtendLabel)
    (fun m ↦ MemCallPre rt S σ ma hm x tb m ∧ reg m .rdi = ma + 48#64 ∧
      x.g.strides.size ≤ (reg m .rsi).toNat / ProverAsm.Model.Hints.stride ∧
      (reg m .rsi).toNat < ProverAsm.Model.Hints.maxIndex)
    (fun m m' ↦ MemCallPost rt S σ ma hm x tb (x.gGrow (reg m .rsi).toNat) (fun _ ↦ False) []
      (fun _ _ ↦ True) m m')

/-- **`GPow::log_miss(&mut self.g, x, bound)`** (RDI `ma + 48`, RSI, RDX), `bound ≤ MAX_INDEX`:
the model's `logMiss`, its logarithm in EAX:EDX (`OptU32`). -/
def MemLogMissSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ hm (x : Mem GPow) tb ma, SpecOrAbort (Kraken.label! gpowLogMissLabel)
    (fun m ↦ MemCallPre rt S σ ma hm x tb m ∧ reg m .rdi = ma + 48#64 ∧
      (reg m .rdx).toNat ≤ ProverAsm.Model.Hints.maxIndex)
    (fun m m' ↦ let r := x.g.logMiss ⟨UInt64.ofBitVec (reg m .rsi)⟩ (reg m .rdx).toNat
      MemCallPost rt S σ ma hm x tb { x with g := r.2 } (fun _ ↦ False) []
        (fun _ m' ↦ OptU32 m' r.1) m m')

/-- **`Index::insert(&mut self.g.index, g^k, k)`** (RDI `ma + 72`, RSI, EDX), as `GPow::note`
calls it: `k`'s stride covered and `g^k` not in the index; the model's `gNote`. It stops only on an
allocation failure: a sound table's index has at most `2^32` slots (`GPow.Inv.index_size`). -/
def MemNoteSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ hm (x : Mem GPow) tb ma (k : Nat), SpecOrAbort (Kraken.label! indexInsertLabel)
    (fun m ↦ MemCallPre rt S σ ma hm x tb m ∧ reg m .rdi = ma + 72#64 ∧
      k < ProverAsm.Model.Hints.maxIndex ∧ x.g.covers k = true ∧
      (x.g.index.find (x.g.pow k)).isNone ∧ reg m .rsi = (x.g.pow k).lane.toBitVec ∧
      u32Arg m .rdx = k)
    (fun m m' ↦ MemCallPost rt S σ ma hm x tb (x.gNote k) (fun _ ↦ False) [] (fun _ _ ↦ True) m m')

end

end ProverX64V3Clmul.Execute.WalkMem
