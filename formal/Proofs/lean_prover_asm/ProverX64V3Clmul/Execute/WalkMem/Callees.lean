module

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
| `walk::<Mem>::{closure#20}` | `SegWalk.KeccakFaultSpec` | shared with `walk::<Segment>` |

A call on the `Mem` at `ma` (`MemCallPre`, `MemCallPost`) steps the model's `Mem GPow`, held in
memory as `MemHeld`: `MemFullAt`, the invariants the callees need that it leaves out (`MemInv`),
and the facts a call needs (the regions apart, live, none the runtime's). The GPow ones are
`Hints.ExtendSpec`, `LogMissSpec` and `InsertSpec` at the `Mem`'s g-power table (`ma + 48`), as
the walk calls them; `Mem::grow`'s is `Grow.GrowSpec` on the `Mem`. Each contract is a `SpecOrStop`
over the stack `S` its proof needs; a panic or an allocation failure ends the run at a stop entry.

`Mem::conflict` has no success path: it always builds an `ExecError` (`Fault::Conflict`, tag `0`),
as `ExecError::new` makes it (`SegWalk.NewErrAt`). The walk calls it with a written cell, below
`used`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters
open ProverAsm.Model.Execute (Mem Cell CellState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegRun (pageCells linkBucket)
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

/-- The blocks of the links' `Vec<u32>`s, bucket `i`'s header `lvh i`, in bucket order. -/
def linkBlocks (t : ProverAsm.Model.Segments.RawTable (List Nat)) (lvh : Nat → VecHdr) :
    List Region :=
  ((List.range (t.mask + 1)).filter fun i ↦ decide ((t.ctrl i).toNat < 0x80)).flatMap
    fun i ↦ (lvh i).block 4

/-- **What the callees need of the `Mem` at `a` beyond `MemFullAt`**: the cells past the pages
unwritten (a new page is zeroed); a linked cell below `used` (so `spread`'s `used + 1` passes cover
its stack); the links' table as hashbrown's generic table (`GenTableAt`: `growth_left`, the control
bytes 16-aligned, which `link`'s insert reads); the page table's and each link `Vec`'s block below
`2^63` bytes (`grow_one`'s precondition); the links' `Vec` blocks exactly `h.lv`, one per full
bucket (`spread` frees a bucket's). -/
structure MemInv (d : DataMem) (a : BitVec 64) (h : MemHdrs) (x : Mem GPow) : Prop where
  fresh : ∀ c, pageCells * x.pages ≤ c → x.cells c = Cell.unwritten
  linkedLt : ∀ c, (x.cells c).state = .linked → c < x.used
  linksGen : GenTableAt 32 HashTable.enc32 HashTable.foldHash32 UInt32.toNat d (a + 696#64) h.ctrl
    h.t
  ptCap : 8 * h.pt.cap.toNat < 2 ^ 63
  linkVecs : ∃ lvh : Nat → VecHdr, h.lv = linkBlocks h.t lvh ∧
    ∀ i ≤ h.t.mask, (h.t.ctrl i).toNat < 0x80 →
      VecHdrAt d (linkBucket h.ctrl i + 8#64) (lvh i) (h.t.val i).length ∧
        4 * (lvh i).cap.toNat < 2 ^ 63

/-- Where the `Mem`'s machine lies: the `Mem`'s bytes and its blocks. -/
def memRegions (ma : BitVec 64) (hm : MemHdrs) (x : Mem GPow) : List Region :=
  (ma, memBytes) :: hm.blocks x

/-- **The `Mem` `x` at `ma` in memory `d`**, the runtime at `σ`: `MemFullAt` and `MemInv` in the
headers `hm`; its bytes data memory; its blocks live, positive; `bounded_dlog`'s table (`tb`); the
regions (`memRegions`) pairwise apart, apart from `TABLE` and its blocks and the module's constants,
none the runtime's or a GOT slot; the links' static empty group (`EmptyGroupOk`) apart from them and
from `TABLE`. -/
structure MemHeld [Kraken.Labels] (σ : RtState) (d : DataMem) (ma : BitVec 64) (hm : MemHdrs)
    (x : Mem GPow) (tb : Option GPowHdr) : Prop where
  full : MemFullAt d ma hm x
  inv : MemInv d ma hm x
  mapped : Mapped d ma memBytes
  live : BlocksLive σ d (hm.blocks x)
  table : DlogTableAt σ d tb
  disj : Disjoint (memRegions ma hm x)
  notOwned : NotOwned σ (memRegions ma hm x)
  got : ∀ r ∈ memRegions ma hm x, GotApart r.1 r.2
  offTable : OffTable tb (memRegions ma hm x)
  lookups : LookupsOff (memRegions ma hm x)
  consts : ∀ r ∈ memRegions ma hm x,
    Apart (addrOf Field.Inv.frobLabel) 6144 r.1 r.2 ∧ Apart (addrOf vtableLabel + 32#64) 8 r.1 r.2
  pos : ∀ b ∈ hm.blocks x, 0 < b.2
  empty : EmptyGroupOk σ d ma (memRegions ma hm x) ∧ (hm.t.mask = 0 → OffTable tb [(hm.ctrl, 16)])

/-! ## A call on the `Mem` -/

/-- **A call on the `Mem` `x` at `ma`**, the runtime at `σ`, with `S` bytes of stack below RSP
(and the 8 at RSP): the runtime's precondition, the direction flag clear, RSP `8` modulo `16`; the
`Mem` in memory (`MemHeld`); the module's constants, `TABLE`'s closure and its vtable (as the
g-power table's callees ask them); the stack apart from the `Mem`'s regions and its links' empty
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
`bounded_dlog`'s table `tb'` (`MemHeld`); memory changed only in the `Mem` and its blocks (`MemW`),
in `W` and in `TABLE`'s memory, the `Mem`'s program and conflict site kept (`MemKept`); the runtime
owns only what it owned, what was unmapped and the `Mem`'s old blocks; the `Mem`'s blocks swapped
for `hm'`'s, `TABLE`'s if built and the new blocks `eb` (an error's), each new one handed out; the
direction flag clear; and the call's own result `ret hm' m'`. -/
def MemCallPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (ma : BitVec 64)
    (hm : MemHdrs) (x : Mem GPow) (tb : Option GPowHdr) (x' : Mem GPow) (W : BitVec 64 → Prop)
    (eb : List Region) (ret : MemHdrs → MachineData → Prop) (m m' : MachineData) : Prop :=
  m'.df = false ∧ ∃ (σ' : RtState) (hm' : MemHdrs) (tb' : Option GPowHdr),
    RtPost rt S σ σ' (fun p ↦ MemW ma hm x p ∨ W p ∨ TableMem tb' p) m m' ∧ MemKept ma m m' ∧
    (∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions (hm.blocks x) p) ∧
    MemHeld σ' m'.dmem ma hm' x' tb' ∧ TableStep tb tb' ∧
    LiveSwap σ σ' (hm.blocks x) (hm'.blocks x' ++ tableNew tb tb' ++ eb) ∧
    (∀ b ∈ hm'.blocks x' ++ eb, b ∈ hm.blocks x ∨
      Handed S σ σ' (InRegions (hm.blocks x)) m m' b.1 b.2) ∧
    (∀ b ∈ tableNew tb tb', Handed S σ σ' (InRegions (hm.blocks x)) m m' b.1 b.2) ∧ ret hm' m'

/-! ## `Mem::grow` -/

/-- **`Mem::grow(self, idx)`** (RDI, RSI, `execute.rs:565`), `Machine::ensure`'s cold path: the
model's `grow`, `idx` a cell (`u32`) at or past `used`. -/
def MemGrowSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ hm (x : Mem GPow) tb, SpecOrStop (Kraken.label! memGrowLabel)
    (fun m ↦ MemCallPre rt S σ (reg m .rdi) hm x tb m ∧ (reg m .rsi).toNat < 2 ^ 32 ∧
      x.used ≤ (reg m .rsi).toNat)
    (fun m m' ↦ MemCallPost rt S σ (reg m .rdi) hm x tb (x.grow (reg m .rsi).toNat)
      (fun _ ↦ False) [] (fun _ _ ↦ True) m m')

/-! ## `Mem::spread`, `Mem::conflict` -/

/-- **The program's sites from the `Mem` at `ma`, framed by `R`**: its program pointer (at `728`)
to the sites `ExecError::new` reads (`SitesAt`), which hold in every memory agreeing with `d` on
`R`. -/
def ProgSitesAt (d : DataMem) (ma : BitVec 64) (R : BitVec 64 → Prop) : Prop :=
  ∃ p : BitVec 64, WordAt d (ma + 728#64) 8 p.toNat ∧
    ∀ d' : DataMem, (∀ q, R q → d'.get? q = d.get? q) → SitesAt d' p

/-- **The arguments of a call that may report a conflict**: the result's 104 bytes at RDI (`OutOk`)
and the word's 24 bytes at RCX (`OutOk`'s conditions: data memory apart from the stack, none the
runtime's or a GOT slot), each apart from the `Mem`'s regions, the result apart from the word;
the word `v`; the program's sites (`ProgSitesAt`), whose reads `R` are mapped, none of the
runtime's, and apart from the `Mem`'s regions, the result and the stack. -/
def ErrArgs [Kraken.Labels] (σ : RtState) (S : Nat) (ma : BitVec 64) (hm : MemHdrs) (x : Mem GPow)
    (v : E) (m : MachineData) : Prop :=
  OutOk σ m S (reg m .rdi) errBytes ∧ OutOk σ m S (reg m .rcx) 24 ∧
    (∀ r ∈ memRegions ma hm x, Apart (reg m .rdi) errBytes r.1 r.2 ∧ Apart (reg m .rcx) 24 r.1 r.2) ∧
    Apart (reg m .rdi) errBytes (reg m .rcx) 24 ∧ WordE m.dmem (reg m .rcx) v ∧
    ∃ R : BitVec 64 → Prop, ProgSitesAt m.dmem ma R ∧ ∀ q, R q → ¬ σ.own q ∧ (m.dmem.get? q).isSome ∧
      ¬ InRegions (memRegions ma hm x) q ∧ ¬ InRange (reg m .rdi) errBytes q ∧
      ¬ InRange (rspOf m - BitVec.ofNat 64 S) (S + 8) q

/-- **`Mem::spread(out, self, c, &v)`** (RDI, RSI, EDX, RCX; `execute.rs:622`), into the
`Result<(), ExecError>` at `out`: the model's `spread`. `Ok` is the niche `-1` at `0`; an error is
the conflict's `ExecError` (`NewErrAt`, its site's block `eb` new), and the `Mem` is then some `x'`
the walk drops. -/
def MemSpreadSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ hm (x : Mem GPow) tb (v : E), SpecOrStop (Kraken.label! memSpreadLabel)
    (fun m ↦ MemCallPre rt S σ (reg m .rsi) hm x tb m ∧ ErrArgs σ S (reg m .rsi) hm x v m)
    (fun m m' ↦ let out := reg m .rdi
      match x.spread (u32Arg m .rdx) v with
      | .ok x' => MemCallPost rt S σ (reg m .rsi) hm x tb x' (InRange out errBytes) []
          (fun _ m' ↦ WordAt m'.dmem out 8 (2 ^ 64 - 1)) m m'
      | .error _ => ∃ x' eb, MemCallPost rt S σ (reg m .rsi) hm x tb x' (InRange out errBytes) eb
          (fun _ m' ↦ ∃ f pc, NewErrAt m'.dmem out f pc eb) m m')

/-- **`Mem::conflict(out, self, c, &v)`** (RDI, RSI, EDX, RCX; `execute.rs:643`), the cell `c`
below `used`: the `ExecError` of `Fault::Conflict` (tag `0`) at the `Mem`'s pc (`764`), its site's
block `eb` new; the `Mem` unchanged. -/
def MemConflictSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ hm (x : Mem GPow) tb (v : E), SpecOrStop (Kraken.label! memConflictLabel)
    (fun m ↦ MemCallPre rt S σ (reg m .rsi) hm x tb m ∧ ErrArgs σ S (reg m .rsi) hm x v m ∧
      u32Arg m .rdx < x.used)
    (fun m m' ↦ let out := reg m .rdi
      ∃ eb, MemCallPost rt S σ (reg m .rsi) hm x tb x (InRange out errBytes) eb
        (fun _ m' ↦ ∃ f pc, NewErrAt m'.dmem out f pc eb ∧
          WordAt m.dmem (reg m .rsi + 764#64) 4 pc ∧ ∀ i < 4, f i = some 0) m m')

/-! ## `Mem::link` -/

/-- **`Mem::link(self, a, b)`** (RDI, ESI, EDX; `execute.rs:633`): the model's `link`. -/
def MemLinkSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ hm (x : Mem GPow) tb, SpecOrStop (Kraken.label! memLinkLabel)
    (fun m ↦ MemCallPre rt S σ (reg m .rdi) hm x tb m)
    (fun m m' ↦ MemCallPost rt S σ (reg m .rdi) hm x tb (x.link (u32Arg m .rsi) (u32Arg m .rdx))
      (fun _ ↦ False) [] (fun _ _ ↦ True) m m')

/-! ## The g-power table -/

/-- **`GPow::extend(&mut self.g, upto)`** (RDI `ma + 48`, RSI), as `Machine::g_grow` calls it
when `upto`'s stride is not covered: the model's `gGrow`. -/
def MemExtendSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ hm (x : Mem GPow) tb ma, SpecOrStop (Kraken.label! gpowExtendLabel)
    (fun m ↦ MemCallPre rt S σ ma hm x tb m ∧ reg m .rdi = ma + 48#64 ∧
      x.g.strides.size ≤ (reg m .rsi).toNat / ProverAsm.Model.Hints.stride ∧
      (reg m .rsi).toNat < ProverAsm.Model.Hints.maxIndex)
    (fun m m' ↦ MemCallPost rt S σ ma hm x tb (x.gGrow (reg m .rsi).toNat) (fun _ ↦ False) []
      (fun _ _ ↦ True) m m')

/-- **`GPow::log_miss(&mut self.g, x, bound)`** (RDI `ma + 48`, RSI, RDX), `bound ≤ MAX_INDEX`:
the model's `logMiss`, its logarithm in EAX:EDX (`OptU32`). -/
def MemLogMissSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ hm (x : Mem GPow) tb ma, SpecOrStop (Kraken.label! gpowLogMissLabel)
    (fun m ↦ MemCallPre rt S σ ma hm x tb m ∧ reg m .rdi = ma + 48#64 ∧
      (reg m .rdx).toNat ≤ ProverAsm.Model.Hints.maxIndex)
    (fun m m' ↦ let r := x.g.logMiss ⟨UInt64.ofBitVec (reg m .rsi)⟩ (reg m .rdx).toNat
      MemCallPost rt S σ ma hm x tb { x with g := r.2 } (fun _ ↦ False) []
        (fun _ m' ↦ OptU32 m' r.1) m m')

/-- **`Index::insert(&mut self.g.index, g^k, k)`** (RDI `ma + 72`, RSI, EDX), as `GPow::note`
calls it: `k`'s stride covered and `g^k` not in the index; the model's `gNote`. -/
def MemNoteSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ hm (x : Mem GPow) tb ma (k : Nat), SpecOrStop (Kraken.label! indexInsertLabel)
    (fun m ↦ MemCallPre rt S σ ma hm x tb m ∧ reg m .rdi = ma + 72#64 ∧
      k < ProverAsm.Model.Hints.maxIndex ∧ x.g.covers k = true ∧
      (x.g.index.find (x.g.pow k)).isNone ∧ reg m .rsi = (x.g.pow k).lane.toBitVec ∧
      u32Arg m .rdx = k)
    (fun m m' ↦ MemCallPost rt S σ ma hm x tb (x.gNote k) (fun _ ↦ False) [] (fun _ _ ↦ True) m m')

end

end ProverX64V3Clmul.Execute.WalkMem
