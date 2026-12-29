module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Execute.Word
public import ProverX64V3Clmul.Hints.Contract
public import ProverX64V3Clmul.Hints.Find.Facts
public import ProverX64V3Clmul.Execute.SegRun.Repr
public import ProverX64V3Clmul.Execute.HeapBaseModel
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteMem2
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteMem2
public meta import Elf.X64.Sym.WalkCmd

/-!
# `heap_base::<Mem>` (x86-64)

`cpu::execute::heap_base::<Mem>(m, cell, what)` (`execute.rs:744`), ingested as
`ProverX64V3Clmul.Execute.ExecuteMem2`: the cell a heap run starts at, read back from memory and
inverted. `Mem::get(cell)` (inlined: the cell's word if `cell < used`, else zero), `in_k` (the word's
upper limbs zero), then `Mem::g_log` (inlined `GPow::log_below(p, MAX_CELLS)`: the index's lookup,
`GPow::log_miss` on a miss). The result at RDI is a `Result<u32, Fault>`, 48 bytes: `Ok` the word
`-1` in its first 4 bytes and the cell at `4`.

The `Mem` at RSI: the page table `Vec<Box<[Cell; PAGE]>>` at `0`, `used` at `736`, the g-power table
`GPow` at `48` (`Hints.Contract`'s layout: its index's slots at `72` and `80`, tags at `104` and
`112`, slot count at `88`). `cell` is EDX.

## The contract

`HeapFullSpec`: for the model's `Mem` `mm` in memory (`HeapFullPre`), the run ends as the model's
`heapBase mm c` (`HeapFullPost`): `Ok k` with `GPow::log`'s table, or the fault `NotInK` or
`NotAGPower`, as the code writes them (`FaultOut`), the table as `GPow::log` leaves it on a word in
`K`. The precondition is what every caller holds, not that the cell holds a pointer:

- a cell past `used` (19) reads `Cell::UNWRITTEN`'s zero word (`zero`), as the model's `word`;
- a cell below `used` is on a page (`usedLe`), so its page is in the table (109 unreachable); its
  page's entry and its 24 bytes are data memory apart from the stack and the result (`covered`);
- the home slot past the tags (114) or no slots (119, both `panic_bounds_check`): the index is
  well formed (`GPow.Inv`, `Index.WF`: a power of two of slots, a tag byte each).

The cell's address is not null (`covered`: its page is a live block). A miss in the index calls
`GPow::log_miss` by its contract (`Hints.LogMissSpec`), which may stop on an allocation
failure.

## The walks

From the entry (`entS`) to the cuts `.LBB_8` (38, the word in `K`) and `.LBB_1` (19, past `used`),
or the `NotInK` return; past `used` (`unS`, from the entry through 19) to 38; from 38 (`kS`) through
the home slot and its tag to the probe loop's head `.LBB_12` (60) or the miss `.LBB_15` (83); the
loop (`lS`) to itself, the miss, or the found exponent's `Ok` or `NotAGPower`; the miss (`mS`) to
the call of `log_miss`, and after it (`rS`) to `Ok` or `NotAGPower`. Each state's regions: the frame (`hbFrame`,
the pushes, the return slot of the call, the return address), the `Mem`'s first 744 bytes, the
result's 48 bytes, and the one dynamic address each walk reads (the page's entry and the cell, the
tag byte, the slot) as an alias.
-/

namespace ProverX64V3Clmul.Execute.HeapBase

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Calib
open ProverAsm.Statement.TranscriptTier ProverAsm.Model.Hints ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.ExecuteMem2
open ProverX64V3Clmul.Hints.FindProof (mixB mixMul)

@[expose] public section

/-- The `K` of a lane. -/
abbrev kOf (y : BitVec 64) : LeanVM.Parameters.K := ⟨UInt64.ofBitVec y⟩

/-- The frame: four pushes, 8 bytes of alignment, and the return slot of the call. -/
def hbFrame : Nat := 48

/-- `Cell::UNWRITTEN`'s copy the function reads past `used`. -/
def constLabel : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.58"

/-- The cell, EDX. -/
def cellOf (m : MachineData) : Nat := (reg m .rdx).toNat % 2 ^ 32

/-- The stack the function and its callees may use below its RSP. -/
abbrev budget (S : Nat) : Nat := S + logMissFrame + hbFrame

/-- The page table's entry for the cell, in the buffer `pp`. -/
def entryAt (pp : BitVec 64) (m : MachineData) : BitVec 64 := pp + BitVec.ofNat 64 (8 * (cellOf m / 65536))

/-- The cell's 32 bytes in the page `pg`. -/
def cellAt (pg : BitVec 64) (m : MachineData) : BitVec 64 := pg + BitVec.ofNat 64 (32 * (cellOf m % 65536))

/-- The `GPow` in the `Mem`. -/
def gpOf (m : MachineData) : BitVec 64 := reg m .rsi + 48#64

/-- A region apart from the call's stack window and the result. -/
def Away (m : MachineData) (S : Nat) (a : BitVec 64) (n : Nat) : Prop :=
  NoWrap a n ∧ Apart a n (rspOf m - BitVec.ofNat 64 (budget S)) (budget S + 8) ∧
    Apart a n (reg m .rdi) 48

/-- **`heap_base::<Mem>`'s machine, but for the cell**, the `GPow`'s blocks `h` and value `t`,
`bounded_dlog`'s table `tb`: the runtime's precondition with the budget's stack, the stack
16-aligned at the call; the result's 48 bytes the caller's, apart from the stack; the `Mem` and
`Cell::UNWRITTEN` data memory apart from the stack and the result; the `GPow` as `GPow::log_miss`'s
contract asks it (with the budget's stack), and apart from the result. -/
structure HeapCore [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (h : GPowHdr) (t : GPow)
    (tb : Option GPowHdr) (m : MachineData) : Prop where
  rt : RtPre rt (budget S) σ m
  df : m.df = false
  align : (rspOf m).toNat % 16 = 8
  out : Mapped m.dmem (reg m .rdi) 48
  outNW : NoWrap (reg m .rdi) 48
  outStack : Apart (reg m .rdi) 48 (rspOf m - BitVec.ofNat 64 (budget S)) (budget S + 8)
  outOwn : NotOwned σ [(reg m .rdi, 48)]
  outGot : GotApart (reg m .rdi) 48
  mem : Mapped m.dmem (reg m .rsi) 744
  memAway : Away m S (reg m .rsi) 744
  memOwn : NotOwned σ [(reg m .rsi, 744)]
  memFar : ∀ b ∈ h.blocks t, Apart (reg m .rsi) 744 b.1 b.2
  const : Mapped m.dmem (addrOf constLabel) 24
  constAway : Away m S (addrOf constLabel) 24
  consts : HintsConsts σ m (budget S)
  gpow : GPowAt m.dmem (gpOf m) h t
  inv : t.Inv
  heap : HeapOk σ m (budget S) (gpOf m, gpowBytes) (h.blocks t)
  constsOff : ConstsOff ((gpOf m, gpowBytes) :: h.blocks t)
  table : DlogTableAt σ m.dmem tb
  tableStack : TableOffStack m (budget S)
  vtable : VtableAt m.dmem
  vtableStack : VtableOffStack σ m (budget S)
  constsTable : ConstsOffTable
  offTable : OffTable tb ((gpOf m, gpowBytes) :: h.blocks t)
  tableBlocks : TableBlocksOffStack tb m (budget S)
  outFar : OffTable tb [(reg m .rdi, 48)] ∧ Apart (reg m .rdi) 48 (gpOf m) gpowBytes ∧
    ∀ b ∈ h.blocks t, Apart (reg m .rdi) 48 b.1 b.2

/-! ## The full contract -/

open ProverAsm.Model.Execute (Mem Fault heapBase inK) in
/-- **`heap_base::<Mem>`'s precondition**, the `Mem` the model's `mm` with the page table `pt`, its
pages at `pg` and the `GPow`'s blocks `h`: the machine (`HeapCore`); the pages (`PagesAt`), `used`
(at `736`, at most the pages' cells); `Cell::UNWRITTEN`'s 24 bytes zero; a covered cell's page entry
and 24 bytes apart from the stack and the result, the cell not at address zero. The cell is EDX
(`cellOf`). The layout is the code's: `used` at `736` (directive 7, `cmpq %rdx, 736(%rsi)`), the
table's length at `16` (11), its pointer at `8` (15), the entry `8` bytes per page of `2^16` cells
(10, 17), the cell `32` bytes at `32·(c mod 2^16)` (14, 16), its limbs at `0`, `8`, `16` (25-27),
`Cell::UNWRITTEN`'s 24 bytes (23); the walk keeps it as `SegRun.MemAt` and `KeccakConsts`
(`HeapFullPre.of_mem`). -/
structure HeapFullPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (pt : VecHdr)
    (pg : Nat → BitVec 64) (mm : Mem GPow) (h : GPowHdr) (tb : Option GPowHdr) (m : MachineData) :
    Prop extends HeapCore rt S σ h mm.g tb m where
  pages : SegRun.PagesAt m.dmem (reg m .rsi) pt pg mm.pages mm.cells
  used : WordAt m.dmem (reg m .rsi + 736#64) 8 mm.used
  usedLe : mm.used ≤ SegRun.pageCells * mm.pages
  zero : ∀ i < 3, WordAt m.dmem (addrOf constLabel + BitVec.ofNat 64 (8 * i)) 8 0
  covered : cellOf m < mm.used →
    Away m S (pt.ptr + BitVec.ofNat 64 (8 * (cellOf m / SegRun.pageCells))) 8 ∧
      Away m S (SegRun.cellAddr pg (cellOf m)) 24 ∧ SegRun.cellAddr pg (cellOf m) ≠ 0

open ProverAsm.Model.Execute (Fault) in
/-- **A fault as `heap_base` writes it** at `out`, `what` (RCX, R8) its message: `NotInK` the tag
`2` (`u32`), the word's limbs at `8`, `16`, `24`, `what` at `32`, `40` (directives 31-36);
`NotAGPower` the tag `3`, the word at `8`, `what` at `16`, `24` (98-101). Bytes `4..8` are padding,
which the callers copy into `ExecError::new` and do not read. -/
def FaultOut (d : DataMem) (out wp wl : BitVec 64) : Fault → Prop
  | .notInK v => WordAt d out 4 2 ∧ WordAt d (out + 8#64) 8 v.c0.lane.toNat ∧
      WordAt d (out + 16#64) 8 v.c1.lane.toNat ∧ WordAt d (out + 24#64) 8 v.c2.lane.toNat ∧
      WordAt d (out + 32#64) 8 wp.toNat ∧ WordAt d (out + 40#64) 8 wl.toNat
  | .notAGPower y => WordAt d out 4 3 ∧ WordAt d (out + 8#64) 8 y.lane.toNat ∧
      WordAt d (out + 16#64) 8 wp.toNat ∧ WordAt d (out + 24#64) 8 wl.toNat
  | _ => False

/-- **The run's effect from the entry**, the `GPow` from `t` to `t'`: `GPowPost` with the budget's
stack and the result's 48 bytes written, `bounded_dlog`'s table built at most, the new `GPow` and its
blocks apart from the table and its blocks (`OffTable`), the runtime owning none of the run's writes
but the `GPow`'s old blocks. -/
def HeapRun [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (h : GPowHdr) (t t' : GPow)
    (tb : Option GPowHdr) (m m' : MachineData) : Prop :=
  ∃ σ' h' tb', GPowPost rt (budget S) σ σ' (gpOf m) h h' t t'
      (fun p ↦ InRange (reg m .rdi) 48 p ∨ TableMem tb' p) tb tb' m m' ∧
    DlogTableAt σ' m'.dmem tb' ∧ TableStep tb tb' ∧
    OffTable tb' ((gpOf m, gpowBytes) :: h'.blocks t') ∧
    ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions (h.blocks t) p

open ProverAsm.Model.Execute (Mem heapBase) in
/-- **`heap_base::<Mem>`'s postcondition**, as the model's `heapBase mm c` (`c` the cell): the run's
effect (`HeapRun`) with the `GPow` from `mm.g` to `heapG mm c`; `Ok (k, _)` the result `Ok k` (the
word `-1` and `k` at `4`), an error `f` the fault (`FaultOut`). -/
def HeapFullPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (mm : Mem GPow)
    (h : GPowHdr) (tb : Option GPowHdr) (m m' : MachineData) : Prop :=
  HeapRun rt S σ h mm.g (heapG mm (cellOf m)) tb m m' ∧
    match heapBase mm (cellOf m) with
    | .ok (k, _) => WordAt m'.dmem (reg m .rdi) 4 (2 ^ 32 - 1) ∧ WordAt m'.dmem (reg m .rdi + 4#64) 4 k
    | .error f => FaultOut m'.dmem (reg m .rdi) (reg m .rcx) (reg m .r8) f

/-- **The full contract of `heap_base::<Mem>`**, given `GPow::log_miss`'s: it stops only on an allocation failure. -/
def HeapFullSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ pt pg mm h tb, ProverX64V3Clmul.Runtime.SpecOrAbort (Kraken.label! entryLabel) (HeapFullPre rt S σ pt pg mm h tb)
    (HeapFullPost rt S σ mm h tb)

/-! ## The states -/

/-- `cell >> 16`, as the code computes it. -/
def pageS : Sym := .bin .shr .W32 (.un .trunc .W32 (.reg .rdx)) (.lit 16)

/-- The page table's entry. -/
def entryA : Sym := .bin .add .W64 (.load 1 8 8) (.bin .mul .W64 pageS (.lit 8))

/-- The cell. -/
def cellA : Sym :=
  .bin .add .W64 (.load 3 0 8) (.bin .shl .W32 (.un (.zext .W16) .W32 (.un .trunc .W32 (.reg .rdx))) (.lit 5))

/-- The entry: region 0 the frame, 1 the `Mem`, 2 the result, 3 the page's entry, 4 the cell,
5 `Cell::UNWRITTEN`; all but the frame and the result read-only. -/
def entS : SState :=
  initRo [1, 3, 4, 5] [56, 744, 48, 8, 24, 24] [(.rsp, .ptr 0 48), (.rsi, .ptr 1 0), (.rdi, .ptr 2 0)]
    [(constLabel, 5)] [] [(entryA, 3, 0), (cellA, 4, 0)]

/-- The `cmovne`'s condition: the cell's address is not null. -/
def nonNull : SBool := (SBool.cmp .eq .W64 (.bin .and .W64 cellA cellA) (.lit 0)).not

/-- The word's 8 bytes at `o`, the cell's or `Cell::UNWRITTEN`'s. -/
def inV (o : Nat) : Sym := .ite nonNull (.load 4 o 8) (.load 5 o 8)

/-- The mix of RBX. -/
def mixS : Sym := .bin .shr .W64 (.bin .mul .W64 (.lit 11400714819323198485) (.reg .rbx)) (.lit 32)

/-- The home slot: the mix masked by `n - 1` in 32 bits. -/
def idxS : Sym := .bin .and .W32 (.un .trunc .W32 (.bin .add .W64 (.load 1 88 8) (.lit 18446744073709551615))) mixS

/-- The home slot's tag byte. -/
def tagA : Sym := .bin .add .W64 (.load 1 104 8) idxS

/-- At 38: region 0 the frame, 1 the `Mem`, 2 the result, 3 the tag byte. -/
def kS : SState :=
  initRo [1, 3] [56, 744, 48, 1] [(.rsp, .ptr 0 8), (.rsi, .ptr 1 0), (.rdi, .ptr 2 0)] [] [] [(tagA, 3, 0)]

/-- Slot RAX. -/
def slotA : Sym := .bin .add .W64 (.reg .r9) (.bin .shl .W64 (.reg .rax) (.lit 4))

/-- At the probe loop's head: region 0 the frame, 1 the `Mem`, 2 the result, 3 the slot. -/
def lS : SState :=
  initRo [1, 3] [56, 744, 48, 16] [(.rsp, .ptr 0 8), (.rsi, .ptr 1 0), (.rdi, .ptr 2 0)] [] [] [(slotA, 3, 0)]

/-- At the miss: the frame. -/
def mS : SState := init [56] [(.rsp, .ptr 0 8)]

/-- The entry, for a cell past `used`: region 0 the frame, 1 the `Mem`, 2 the result, 3
`Cell::UNWRITTEN`; the `Mem` and `Cell::UNWRITTEN` read-only. -/
def unS : SState :=
  initRo [1, 3] [56, 744, 48, 24] [(.rsp, .ptr 0 48), (.rsi, .ptr 1 0), (.rdi, .ptr 2 0)]
    [(constLabel, 3)] [] []

/-- After `log_miss`: region 0 the frame, 1 unused, 2 the result (R14). -/
def rS : SState := init [56, 744, 48] [(.rsp, .ptr 0 8), (.r14, .ptr 2 0)]

end

set_option Elab.async false

sym_walk wEnt := run code (jumpTable code) [19, 38, 109] 0 entS
sym_walk wUn := run code (jumpTable code) [9, 38] 0 unS
sym_walk wK := run code (jumpTable code) [60, 83, 114, 119] 38 kS
sym_walk wLoop := run code (jumpTable code) [60, 83] 60 lS
sym_walk wMiss := run code (jumpTable code) [] 83 mS
sym_walk wRet := run code (jumpTable code) [] 92 rS

public section

/-! ## The walks' leaves -/

theorem ent_mem : wEnt.S2.mem = [⟨0, 8, 8, .reg .rax⟩, ⟨0, 16, 8, .reg .rbx⟩, ⟨0, 24, 8, .reg .r12⟩,
    ⟨0, 32, 8, .reg .r14⟩, ⟨0, 40, 8, .reg .r15⟩] := by decide +kernel
theorem ent_regs : wEnt.S2.reg .rsp = some (.ptr 0 8) ∧ wEnt.S2.reg .rsi = some (.ptr 1 0) ∧
    wEnt.S2.reg .rdi = some (.ptr 2 0) ∧ wEnt.S2.reg .rbx = some (inV 0) ∧
    ∀ r ∈ [Reg64.rbp, .r12, .r13, .r14, .r15, .rcx, .r8], wEnt.S2.reg r = some (.reg r) := by
  decide +kernel

/-- The word not in `K`: `NotInK` written, the return. -/
theorem ent_notK : wEnt.S3.mem = [⟨2, 40, 8, .reg .r8⟩, ⟨2, 32, 8, .reg .rcx⟩, ⟨2, 24, 8, inV 16⟩,
    ⟨2, 16, 8, inV 8⟩, ⟨2, 8, 8, inV 0⟩, ⟨2, 0, 4, .lit 2⟩, ⟨0, 8, 8, .reg .rax⟩,
    ⟨0, 16, 8, .reg .rbx⟩, ⟨0, 24, 8, .reg .r12⟩, ⟨0, 32, 8, .reg .r14⟩, ⟨0, 40, 8, .reg .r15⟩] ∧
    wEnt.S3.reg .rsp = some (.ptr 0 56) ∧
    ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], wEnt.S3.reg r = some (.reg r) := by
  decide +kernel

/-- A cell past `used`: at 38, RBX `Cell::UNWRITTEN`'s first word. -/
theorem un_regs : wUn.S0.mem = [⟨0, 8, 8, .reg .rax⟩, ⟨0, 16, 8, .reg .rbx⟩, ⟨0, 24, 8, .reg .r12⟩,
    ⟨0, 32, 8, .reg .r14⟩, ⟨0, 40, 8, .reg .r15⟩] ∧ wUn.S0.reg .rsp = some (.ptr 0 8) ∧
    wUn.S0.reg .rsi = some (.ptr 1 0) ∧ wUn.S0.reg .rdi = some (.ptr 2 0) ∧
    wUn.S0.reg .rbx = some (.load 3 0 8) ∧
    ∀ r ∈ [Reg64.rbp, .r12, .r13, .r14, .r15, .rcx, .r8], wUn.S0.reg r = some (.reg r) := by
  decide +kernel

/-- RSP, the `Mem`, the result, RBX, RBP, R13, RCX and R8 as at 38. -/
abbrev KeptAt (S : SState) : Prop :=
  S.reg .rsp = some (.ptr 0 8) ∧ S.reg .rsi = some (.ptr 1 0) ∧ S.reg .rdi = some (.ptr 2 0) ∧
    S.reg .rbx = some (.reg .rbx) ∧ S.reg .rbp = some (.reg .rbp) ∧ S.reg .r13 = some (.reg .r13) ∧
    S.reg .rcx = some (.reg .rcx) ∧ S.reg .r8 = some (.reg .r8) ∧ S.mem = []

theorem k_leaves : KeptAt wK.S1 ∧ KeptAt wK.S3 ∧ wK.S3.reg .rax = some idxS ∧
    wK.S3.reg .rdx = some (.bin .add .W64 (.load 1 88 8) (.lit 18446744073709551615)) ∧
    wK.S3.reg .r9 = some (.load 1 80 8) := by decide +kernel

theorem l_leaves : KeptAt wLoop.S0 ∧ KeptAt wLoop.S3 ∧
    wLoop.S3.reg .rax = some (.bin .and .W64 (.bin .add .W64 (.reg .rax) (.lit 1)) (.reg .rdx)) ∧
    wLoop.S3.reg .rdx = some (.reg .rdx) ∧ wLoop.S3.reg .r9 = some (.reg .r9) := by decide +kernel

/-- The found slot's return. -/
theorem l_ok : wLoop.S2.mem = [⟨2, 0, 4, .lit 4294967295⟩, ⟨2, 4, 4, .load 3 8 4⟩] ∧
    wLoop.S2.reg .rsp = some (.ptr 0 56) ∧ wLoop.S2.reg .rbx = some (.load 0 16 8) ∧
    wLoop.S2.reg .r12 = some (.load 0 24 8) ∧ wLoop.S2.reg .r14 = some (.load 0 32 8) ∧
    wLoop.S2.reg .r15 = some (.load 0 40 8) ∧ wLoop.S2.reg .rbp = some (.reg .rbp) ∧
    wLoop.S2.reg .r13 = some (.reg .r13) := by decide +kernel

/-- The found slot's exponent past `MAX_CELLS`: `NotAGPower` written, the return. -/
theorem l_big : wLoop.S1.mem = [⟨2, 24, 8, .reg .r8⟩, ⟨2, 16, 8, .reg .rcx⟩, ⟨2, 8, 8, .reg .rbx⟩,
    ⟨2, 0, 4, .lit 3⟩] ∧
    wLoop.S1.reg .rsp = some (.ptr 0 56) ∧ wLoop.S1.reg .rbx = some (.load 0 16 8) ∧
    wLoop.S1.reg .r12 = some (.load 0 24 8) ∧ wLoop.S1.reg .r14 = some (.load 0 32 8) ∧
    wLoop.S1.reg .r15 = some (.load 0 40 8) ∧ wLoop.S1.reg .rbp = some (.reg .rbp) ∧
    wLoop.S1.reg .r13 = some (.reg .r13) := by decide +kernel

/-- At the call of `GPow::log_miss`. -/
theorem miss_leaf : wMiss.S0.mem = [⟨0, 0, 8, .retAddr⟩] ∧ wMiss.S0.reg .rsp = some (.ptr 0 0) ∧
    wMiss.S0.reg .rdi = some (.bin .add .W64 (.lit 48) (.reg .rsi)) ∧
    wMiss.S0.reg .rsi = some (.reg .rbx) ∧ wMiss.S0.reg .rdx = some (.lit 268435456) ∧
    wMiss.S0.reg .r14 = some (.reg .rdi) ∧ wMiss.S0.reg .rbp = some (.reg .rbp) ∧
    wMiss.S0.reg .r13 = some (.reg .r13) ∧ wMiss.S0.reg .r12 = some (.reg .rcx) ∧
    wMiss.S0.reg .r15 = some (.reg .r8) ∧ wMiss.S0.reg .rbx = some (.reg .rbx) := by decide +kernel

/-- The return after `GPow::log_miss`'s `Some`. -/
theorem ret_leaf : wRet.S0.mem = [⟨2, 0, 4, .lit 4294967295⟩, ⟨2, 4, 4, .un .trunc .W32 (.reg .rdx)⟩] ∧
    wRet.S0.reg .rsp = some (.ptr 0 56) ∧ wRet.S0.reg .rbx = some (.load 0 16 8) ∧
    wRet.S0.reg .r12 = some (.load 0 24 8) ∧ wRet.S0.reg .r14 = some (.load 0 32 8) ∧
    wRet.S0.reg .r15 = some (.load 0 40 8) ∧ wRet.S0.reg .rbp = some (.reg .rbp) ∧
    wRet.S0.reg .r13 = some (.reg .r13) := by decide +kernel

/-- The return after `GPow::log_miss`'s `None`: `NotAGPower` written. -/
theorem ret_none : wRet.S1.mem = [⟨2, 24, 8, .reg .r15⟩, ⟨2, 16, 8, .reg .r12⟩, ⟨2, 8, 8, .reg .rbx⟩,
    ⟨2, 0, 4, .lit 3⟩] ∧
    wRet.S1.reg .rsp = some (.ptr 0 56) ∧ wRet.S1.reg .rbx = some (.load 0 16 8) ∧
    wRet.S1.reg .r12 = some (.load 0 24 8) ∧ wRet.S1.reg .r14 = some (.load 0 32 8) ∧
    wRet.S1.reg .r15 = some (.load 0 40 8) ∧ wRet.S1.reg .rbp = some (.reg .rbp) ∧
    wRet.S1.reg .r13 = some (.reg .r13) := by decide +kernel

theorem heap_entry_zero : entryOffset = 0 := by decide +kernel

end

end ProverX64V3Clmul.Execute.HeapBase
