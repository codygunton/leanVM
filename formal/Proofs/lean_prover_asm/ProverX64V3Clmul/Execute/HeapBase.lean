module

public import ProverX64V3Clmul.Execute.Word
public import ProverX64V3Clmul.Hints.Contract
public import ProverX64V3Clmul.Hints.Find.Facts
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

## The contract, on the success path

The executor calls `heap_base` on a heap pointer the program wrote, a cell holding `g^b` for a base
`b < MAX_CELLS` of a run it allocated (`execute.rs`, `alloc`/`heap_base`). On such an input every
failure path of the code is unreachable, and `HeapPre` states the facts that make it so; the proofs
derive each exclusion from them, none is assumed:

- past `used` (19, the cell read as unwritten, which `in_k` rejects): the cell is below `used`
  (`used`), as every allocated cell is;
- past the page table (109, `panic_bounds_check`): its page is in the table (`inTable`), as the
  allocation grew the table to cover it;
- the word not in `K` (the `NotInK` return): its upper limbs are zero (`upper`), as a cell holding a
  `K` value is written;
- the home slot past the tags (114) or no slots (119, both `panic_bounds_check`): the index is
  well formed (`GPow.Inv`, `Index.WF`: a power of two of slots, a tag byte each);
- an exponent at or past `MAX_CELLS` (the `NotAGPower` return), from the index or from
  `GPow::log_miss`: the word's logarithm below `MAX_CELLS` exists (`logOk`), as it is `g^b`.

The cell's address is not null (`cellNe`: its page is a live block). A miss in the index calls
`GPow::log_miss` by its contract (`Hints.LogMissSpec`), which may stop.

`HeapPost`: the result `Ok k`, `k` the model's `GPow.log` of the word, and the table its new value,
as `GPow::log_miss` leaves it (`Hints.GPowPost`), or unchanged on a hit.

## The walks

From the entry (`entS`) to the cuts `.LBB_8` (38, the word in `K`) and `.LBB_1` (19, past `used`);
from 38 (`kS`) through the home slot and its tag to the probe loop's head `.LBB_12` (60) or the miss
`.LBB_15` (83); the loop (`lS`) to itself, the miss, or the found exponent's `Ok`; the miss (`mS`)
to the call of `log_miss`, and after it (`rS`) to `Ok`. Each state's regions: the frame (`hbFrame`,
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

/-- **`heap_base::<Mem>`'s precondition, its success path**, with the page buffer `pp`, the page
`pg`, the word's low limb `x`, the `GPow`'s blocks `h` and value `t`, and `bounded_dlog`'s table
`tb`: the runtime's precondition with the budget's stack, the stack 16-aligned at the call; the
result's 48 bytes the caller's, apart from the stack; the `Mem`, the page table's entry, the cell
and `Cell::UNWRITTEN` data memory apart from the stack and the result; the cell covered (`used`),
its page in the table, its word `x` in `K` (`upper`); the `GPow` as `GPow::log_miss`'s contract asks
it (with the budget's stack), and apart from the result; the logarithm found (`logOk`). -/
structure HeapPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (pp pg x : BitVec 64)
    (h : GPowHdr) (t : GPow) (tb : Option GPowHdr) (m : MachineData) : Prop where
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
  used : cellOf m < wordOf m.dmem (reg m .rsi + 736#64) 8
  pages : WordAt m.dmem (reg m .rsi + 8#64) 8 pp.toNat
  inTable : cellOf m / 65536 < wordOf m.dmem (reg m .rsi + 16#64) 8
  entry : WordAt m.dmem (entryAt pp m) 8 pg.toNat
  entryAway : Away m S (entryAt pp m) 8
  cell : WordAt m.dmem (cellAt pg m) 8 x.toNat
  upper : WordAt m.dmem (cellAt pg m + 8#64) 8 0 ∧ WordAt m.dmem (cellAt pg m + 16#64) 8 0
  cellAway : Away m S (cellAt pg m) 24
  cellNe : cellAt pg m ≠ 0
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
  logOk : (t.log (kOf x)).1.isSome

/-- **`heap_base::<Mem>`'s postcondition**: the result `Ok k`, `k` the word's logarithm, and the
`GPow` the model's new table, as `GPow::log_miss`'s contract leaves it (`GPowPost`, with the budget's
stack and the result's first 8 bytes written). `GPowPost`'s `RtPost` lists what the run writes,
the `GPow` and the result among them, as what the runtime may come to own; the last clause says
the runtime comes to own none of them, only the `GPow`'s old blocks it freed. -/
def HeapPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (x : BitVec 64) (h : GPowHdr)
    (t : GPow) (tb : Option GPowHdr) (m m' : MachineData) : Prop :=
  let r := t.log (kOf x)
  ∃ σ' h' tb' k, r.1 = some k ∧ WordAt m'.dmem (reg m .rdi) 4 (2 ^ 32 - 1) ∧
    WordAt m'.dmem (reg m .rdi + 4#64) 4 k ∧
    GPowPost rt (budget S) σ σ' (gpOf m) h h' t r.2
      (fun p ↦ InRange (reg m .rdi) 8 p ∨ TableMem tb' p) tb tb' m m' ∧
    DlogTableAt σ' m'.dmem tb' ∧ TableStep tb tb' ∧
    ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions (h.blocks t) p

/-- **The contract of `heap_base::<Mem>`**, given `GPow::log_miss`'s. -/
def HeapSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ pp pg x h t tb, SpecOrStop (Kraken.label! entryLabel) (HeapPre rt S σ pp pg x h t tb)
    (HeapPost rt S σ x h t tb)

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

/-- After `log_miss`: region 0 the frame, 1 unused, 2 the result (R14). -/
def rS : SState := init [56, 744, 48] [(.rsp, .ptr 0 8), (.r14, .ptr 2 0)]

end

set_option Elab.async false

sym_walk wEnt := run code (jumpTable code) [19, 38, 109] 0 entS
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
    ∀ r ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], wEnt.S2.reg r = some (.reg r) := by decide +kernel
/-- RSP, the `Mem`, the result, RBX, RBP and R13 as at 38. -/
abbrev KeptAt (S : SState) : Prop :=
  S.reg .rsp = some (.ptr 0 8) ∧ S.reg .rsi = some (.ptr 1 0) ∧ S.reg .rdi = some (.ptr 2 0) ∧
    S.reg .rbx = some (.reg .rbx) ∧ S.reg .rbp = some (.reg .rbp) ∧ S.reg .r13 = some (.reg .r13) ∧
    S.mem = []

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

/-- At the call of `GPow::log_miss`. -/
theorem miss_leaf : wMiss.S0.mem = [⟨0, 0, 8, .retAddr⟩] ∧ wMiss.S0.reg .rsp = some (.ptr 0 0) ∧
    wMiss.S0.reg .rdi = some (.bin .add .W64 (.lit 48) (.reg .rsi)) ∧
    wMiss.S0.reg .rsi = some (.reg .rbx) ∧ wMiss.S0.reg .rdx = some (.lit 268435456) ∧
    wMiss.S0.reg .r14 = some (.reg .rdi) ∧ wMiss.S0.reg .rbp = some (.reg .rbp) ∧
    wMiss.S0.reg .r13 = some (.reg .r13) := by decide +kernel

/-- The return after `GPow::log_miss`'s `Some`. -/
theorem ret_leaf : wRet.S0.mem = [⟨2, 0, 4, .lit 4294967295⟩, ⟨2, 4, 4, .un .trunc .W32 (.reg .rdx)⟩] ∧
    wRet.S0.reg .rsp = some (.ptr 0 56) ∧ wRet.S0.reg .rbx = some (.load 0 16 8) ∧
    wRet.S0.reg .r12 = some (.load 0 24 8) ∧ wRet.S0.reg .r14 = some (.load 0 32 8) ∧
    wRet.S0.reg .r15 = some (.load 0 40 8) ∧ wRet.S0.reg .rbp = some (.reg .rbp) ∧
    wRet.S0.reg .r13 = some (.reg .r13) := by decide +kernel

theorem heap_entry_zero : entryOffset = 0 := by decide +kernel

end

end ProverX64V3Clmul.Execute.HeapBase
