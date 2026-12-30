module

public import ProverAsm.Model.Segments.SizesBy
public import ProverX64V3Clmul.Runtime.FailStop
public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Execute.WalkMem.Contract
public import ProverX64V3Clmul.Execute.WalkMem.Wide
public import ProverX64V3Clmul.KeccakGkr.Frame

/-!
# `walk::<Mem>`'s loop and its handlers' obligations (x86-64)

`walk::<Mem>` runs its loop on locals in its frame: RSP is `R` (`loopRsp`, 2680 below the entry's)
throughout, and the frame's region (`frameReg`) runs from `R - 8`, the calls' return slot, to the
entry's return address. The loop's state (`LS`) is the model's (`Mem`, `Run`, Keccak steps, the
steps handed the trace) with the runtime's state and the headers of what holds it in memory.

- `Ctx`: what a call of the walk fixes: the entry state, the plan, its layout (`PlanHdr`), the stop.
- `Slots`: the loop's locals that stay put from the prologue to the exits, at their frame offsets
  (`slotWords`): the objects' addresses, the plan's slices, the stop's fields, the step limit, the
  taken streams', bytecode counts' and profile's headers, the saved registers.
- `Held`: the objects in memory at a state of the loop: the `Mem` at `ma` (`MemFullAt`), the taken
  streams (their headers in the frame), the bytecode counts, the `RowSet` in the frame at
  `R + 1488`, the `Vec<Lanes>`, the steps (`MemWalkKit.Held`), `fp` and `next_free` (`u32` at `92`,
  `956`); the run's placeholders at `ra`; all of it apart, live, none the runtime's.
- `On`: `Held` at a machine state with RSP `R`, the runtime's precondition for calls from there
  (`S + 8` bytes: a callee's stack and return slot), the constants the hints' callees read.
- `Step`: what a piece of the loop did between two of its states: memory changed only in the
  frame, the objects and their blocks, the result and `TABLE`'s memory; the blocks swapped, each
  new one handed out.

The handlers' obligations, one per entry of the jump tables (`HintOk`, `OpOk`, `HandlerOk`):

- a hint handler runs from its entry (`jtTarget 0 t`) in `HintPre` to the hint loop's next hint
  (`.LBB484_26`, directive 242) in the state the model's `runHint` gives (`HintPost`), or to the
  error exit (`.LBB484_1099`, 7658) with the error written, or a stop;
- an op handler runs from its entry (`jtTarget 2 t`) in `OpPre` to the back edge `.LBB484_856`
  (5720, EDI the pc) or the loop's head (126) in the state the model's `runOp` gives, the step's
  row handed the trace (`OpPost`), or to the error exit, or a stop.

A handler keeps the loop's locals (`slotWords` and the iteration's, `IterLocals`, `HintLoop`):
it writes the frame only elsewhere, and `fp`, `next_free` and the rows through `Held`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open ProverX64V3Clmul.Runtime (FailStop)
open ProverAsm.Model.Trace (esCnt esBc cntBump readCountsN rowCounts countsOf rowCounts_one
  rowCounts_three esCnt_append esBc_append)

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (Mem Run Plan Stop ExecError RHint Op Fault runHint runOp hintWF)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegRun (RunAt StreamAt runBytes walkResBytes ErrAt)

@[expose] public section

/-! ## The call -/

/-- **A call of `walk::<Mem>`**: the kit, the runtime and the callees' stack `S`, the entry state
`m0`, the plan, its program, its layout `ph`, the stop; and the pc `pc` of the pass the loop is in,
if its words are in place (`Ctx.pcWords`, `Held.pcAt`): `none` in the head's tests, which write
them, `some` the pc from there to the pass's end. -/
structure Ctx where
  K : MemWalkKit
  rt : Runtime
  S : Nat
  m0 : MachineData
  plan : Plan
  prog : LeanIsaProgram
  ph : PlanHdr
  stop : Stop
  pc : Option Nat

namespace Ctx

variable (c : Ctx)

/-- RSP in the loop: six pushes and 2632 bytes below the entry's. -/
def R : BitVec 64 := rspOf c.m0 - 2680#64

/-- The result's address (RDI at the entry). -/
def res : BitVec 64 := reg c.m0 .rdi

/-- The `Mem`'s (RDX). -/
def ma : BitVec 64 := reg c.m0 .rdx

/-- The `Run`'s (RCX). -/
def ra : BitVec 64 := reg c.m0 .rcx

/-- The `Vec<Lanes>`'s (R8). -/
def la : BitVec 64 := reg c.m0 .r8

/-- The plan's (RSI). -/
def pl : BitVec 64 := reg c.m0 .rsi

/-- The frame: from `R - 8` (a callee's return slot) to the entry's return address. -/
def frameReg : Region := (c.R - 8#64, walkFrame + 8)

/-- The `RowSet` the loop keeps in its frame. -/
def rows : BitVec 64 := c.R + 1488#64

/-- The address of the frame's byte `o`. -/
def slot (o : Nat) : BitVec 64 := c.R + BitVec.ofNat 64 o

/-- The regions the loop writes besides the objects' blocks: the frame, the result, the `Mem`, the
`Vec<Lanes>`'s header. (The `Run` it writes only at the exits.) -/
def fixedRegs : List Region :=
  [c.frameReg, (c.res, walkResBytes), (c.ma, memBytes), (c.ra, runBytes), (c.la, 24)]

/-- The call with the pass's pc's words `o`. -/
def withPc (o : Option Nat) : Ctx := { c with pc := o }

/-- **The pass's pc in the frame** (`20`, `80`, `u32`), which an error's call reads. -/
def pcWords : List (Nat × Nat × Nat) :=
  match c.pc with
  | none => []
  | some pc => [(20, 4, pc), (80, 4, pc)]

end Ctx

/-! ## The loop's state -/

/-- **The loop's state**: the runtime's, the model's (`mem`, `r`, `ks`, the steps `es` handed the
trace), and the headers of what holds it: the `Mem`'s (`hm`), `bounded_dlog`'s table (`tb`), the
taken streams' `Vec` (`hs`, entries' slices `ent`), the bytecode counts' (`hc`, `pcs` counts), the
`RowSet`'s chunks (`rh`), the `Vec<Lanes>`'s (`hk`). -/
structure LS where
  σ : RtState
  mem : Mem GPow
  r : Run
  ks : Array KeccakState
  es : List ProverAsm.Model.Trace.Emit
  hm : MemHdrs
  tb : Option GPowHdr
  hs : VecHdr
  ent : Nat → BitVec 64 × Nat
  hc : VecHdr
  pcs : Nat
  rh : List RowsHdr
  hk : VecHdr

/-- The blocks the loop's objects own. -/
def LS.blocks (s : LS) : List Region :=
  s.hm.blocks s.mem ++ s.hs.block 40 ++ s.hc.block 4 ++ rowSetBlocks s.rh ++ s.hk.block lanesBytes

/-- The regions of a state of the loop: the fixed ones and the blocks. -/
def LS.regions (c : Ctx) (s : LS) : List Region := c.fixedRegs ++ s.blocks

/-! ## The frame's locals -/

/-- **The loop's fixed locals**, `(offset, bytes, value)` in the frame at `R`: the `Mem` (`8`), the
result (`24`), the program (`40`), `ending_pc` (`444`, `u32`), the `Mem`'s g-power table, unwritten
reads and `72` (`704`, `1224`, `1360`), the `Run` (`984`) and its rows (`2096`), the lists' count
(`992`), the `Vec<Lanes>` (`1424`), the taken streams' capacity, pointer and length (`1440`,
`1272`, `712`), the bytecode counts' (`1432`, `1376`, `1456`), the profile's capacity (`1384`,
`None`), the stop's tag (`1480`, `u32`), the plan's slices (`at` `1824`, `1816`; the lists `1808`;
the streams' indices `2120`, `1800`), the step limit (`2128`), `2^60 - 1` (`2088`). -/
def slotWords (c : Ctx) (s : LS) (L : Nat) : List (Nat × Nat × Nat) :=
  [(8, 8, c.ma.toNat), (24, 8, c.res.toNat), (40, 8, c.ph.program.toNat),
    (444, 4, c.plan.prog.size - 1), (704, 8, (c.ma + 48#64).toNat),
    (1224, 8, (c.ma + 24#64).toNat), (1360, 8, (c.ma + 72#64).toNat), (984, 8, c.ra.toNat),
    (2096, 8, (c.ra + 48#64).toNat), (992, 8, c.ph.nLists), (1424, 8, c.la.toNat),
    (1440, 8, s.hs.cap.toNat), (1272, 8, s.hs.ptr.toNat), (712, 8, s.r.streams.size),
    (1432, 8, s.hc.cap.toNat), (1376, 8, s.hc.ptr.toNat), (1456, 8, s.pcs),
    (1384, 8, 2 ^ 64 - 1), (1824, 8, c.ph.atp.toNat), (1816, 8, c.plan.prog.size),
    (1808, 8, c.ph.lists.toNat), (2120, 8, c.ph.streams.toNat), (1800, 8, c.ph.nStreams),
    (2128, 8, L), (2088, 8, 2 ^ 60 - 1)] ++ c.pcWords

/-- The stop's tag word. -/
def stopTag : Stop → Nat
  | .never => 0
  | .first => 1
  | .at .. => 2

/-- **The stop's fields in the frame**: the tag (`1480`), its pc (`1356`, `u32`), stream (`1792`),
pops (`2112`) and the stream's address in the taken streams (`2104`); the fields are read for any
tag, and are the stop's for `Stop::At`. -/
def StopSlots (c : Ctx) (s : LS) (d : DataMem) : Prop :=
  WordAt d (c.slot 1480) 4 (stopTag c.stop) ∧ ∃ spc sst pops : Nat,
    WordAt d (c.slot 1356) 4 spc ∧ WordAt d (c.slot 1792) 8 sst ∧ WordAt d (c.slot 2112) 8 pops ∧
    WordAt d (c.slot 2104) 8 (s.hs.ptr + BitVec.ofNat 64 (40 * sst)).toNat ∧ sst < 2 ^ 32 ∧
    ∀ p q n, c.stop = .at p q n → spc = p ∧ sst = q ∧ pops = n

/-- The entry's callee-saved registers and return address, pushed at the frame's top. -/
def SavedSlots (c : Ctx) (d : DataMem) : Prop :=
  WordAt d (c.slot 2632) 8 (reg c.m0 .rbx).toNat ∧ WordAt d (c.slot 2640) 8 (reg c.m0 .r12).toNat ∧
    WordAt d (c.slot 2648) 8 (reg c.m0 .r13).toNat ∧ WordAt d (c.slot 2656) 8 (reg c.m0 .r14).toNat ∧
    WordAt d (c.slot 2664) 8 (reg c.m0 .r15).toNat ∧ WordAt d (c.slot 2672) 8 (reg c.m0 .rbp).toNat ∧
    WordAt d (c.slot 2680) 8 (retOf c.m0).toBitVec.toNat

/-- **The loop's fixed locals hold** (`slotWords`, the stop's, the saved registers), the step limit
`L`. -/
def Slots (c : Ctx) (s : LS) (L : Nat) (d : DataMem) : Prop :=
  (∀ w ∈ slotWords c s L, WordAt d (c.slot w.1) w.2.1 w.2.2) ∧ StopSlots c s d ∧ SavedSlots c d

/-- The fixed locals' offsets and sizes (`slotWords`'). -/
def slotOffs : List (Nat × Nat) :=
  [(8, 8), (24, 8), (40, 8), (444, 4), (704, 8), (1224, 8), (1360, 8), (984, 8), (2096, 8),
    (992, 8), (1424, 8), (1440, 8), (1272, 8), (712, 8), (1432, 8), (1376, 8), (1456, 8),
    (1384, 8), (1824, 8), (1816, 8), (1808, 8), (2120, 8), (1800, 8), (2128, 8), (2088, 8)]

/-- The pass's pc's words' (`Ctx.pcWords`'). -/
def pcOffs : List (Nat × Nat) := [(20, 4), (80, 4)]

/-- The offsets and sizes of `slotWords`: the pc's only in a pass. -/
def Ctx.slotOffs (c : Ctx) : List (Nat × Nat) :=
  WalkMem.slotOffs ++ if c.pc.isSome then pcOffs else []

/-- A word of `c.slotOffs` is one of all the offsets. -/
theorem Ctx.slotOffs_sub (c : Ctx) {w : Nat × Nat} (h : w ∈ c.slotOffs) :
    w ∈ WalkMem.slotOffs ++ pcOffs := by
  unfold Ctx.slotOffs at h
  split at h
  · exact h
  · exact List.mem_append_left _ (by simpa using h)

/-- The frame bytes of the fixed locals, the stop's, the saved registers and the rows: a handler
leaves them. -/
def slotBytes (c : Ctx) (p : BitVec 64) : Prop :=
  (∃ w ∈ c.slotOffs, InRange (c.slot w.1) w.2 p) ∨
    InRange (c.slot 1480) 4 p ∨ InRange (c.slot 1356) 4 p ∨ InRange (c.slot 1792) 8 p ∨
    InRange (c.slot 2112) 8 p ∨ InRange (c.slot 2104) 8 p ∨ InRange (c.slot 2632) 56 p

/-- **An iteration's locals**, from the loop's head to the step's end: the pc (`20` and `80`,
`u32`; `432`), the step count (`1232`), `fp` zero-extended (`48`), the program (`72`), the
product's reduction constant `27` (`128`, an `xmm` spill). -/
def IterLocals (c : Ctx) (pc steps fp : Nat) (d : DataMem) : Prop :=
  WordAt d (c.slot 20) 4 pc ∧ WordAt d (c.slot 80) 4 pc ∧ WordAt d (c.slot 432) 8 pc ∧
    WordAt d (c.slot 1232) 8 steps ∧ WordAt d (c.slot 48) 8 fp ∧
    WordAt d (c.slot 72) 8 c.ph.program.toNat ∧ WordAt d (c.slot 128) 8 27 ∧
    WordAt d (c.slot 136) 8 0

/-- The iteration's locals' bytes. -/
def iterBytes (c : Ctx) (p : BitVec 64) : Prop :=
  InRange (c.slot 20) 4 p ∨ InRange (c.slot 80) 4 p ∨ InRange (c.slot 432) 8 p ∨
    InRange (c.slot 1232) 8 p ∨ InRange (c.slot 48) 8 p ∨ InRange (c.slot 72) 8 p ∨
    InRange (c.slot 128) 8 p ∨ InRange (c.slot 136) 8 p

/-- **The hint loop's locals**: the hint's index `i` (`448`), the hints' count (`1016`), the hints'
pointer `hp` (`744`), the hints' streams' pointer `sp` (`968`). -/
def HintLoop (c : Ctx) (i n : Nat) (hp sp : BitVec 64) (d : DataMem) : Prop :=
  WordAt d (c.slot 448) 8 i ∧ WordAt d (c.slot 1016) 8 n ∧ WordAt d (c.slot 744) 8 hp.toNat ∧
    WordAt d (c.slot 968) 8 sp.toNat

/-- The hint loop's locals' bytes. -/
def hintLoopBytes (c : Ctx) (p : BitVec 64) : Prop :=
  InRange (c.slot 448) 8 p ∨ InRange (c.slot 1016) 8 p ∨ InRange (c.slot 744) 8 p ∨
    InRange (c.slot 968) 8 p

/-! ## The objects -/

/-- **The taken streams and bytecode counts**: stream `i` at `hs.ptr + 40 i` (`StreamAt`, its
entries `K.Entries`, its name on the shared reads `StreamNameIn`), the counts' `pcs` words,
one per op. -/
def TakenAt (c : Ctx) (s : LS) (d : DataMem) : Prop :=
  s.r.streams.size ≤ s.hs.cap.toNat ∧
    (∀ i (hi : i < s.r.streams.size),
      StreamAt d (s.hs.ptr + BitVec.ofNat 64 (40 * i)) (s.ent i) s.r.streams[i] ∧
      c.K.Entries d (s.ent i) s.r.streams[i] ∧
      SegWalk.StreamNameIn c.K.reads d (s.hs.ptr + BitVec.ofNat 64 (40 * i))) ∧
    s.pcs ≤ s.hc.cap.toNat ∧ s.pcs = c.plan.prog.size ∧
    ∀ i < s.pcs, WordAt d (s.hc.ptr + BitVec.ofNat 64 (4 * i)) 4 (s.r.bytecodeCount i)

/-- **The objects hold the loop's state `s`** in `d`: the `Mem` (`MemFullAt`), `fp` and
`next_free`, the taken streams and counts, the `RowSet` in the frame (`RowSetAt`), the
`Vec<Lanes>`, the steps (`Held`), the run's parts taken (`RunTaken`); the plan (`Shared`, whose layout is `c.ph`'s: `PlanAt`) and the `Mem`'s program pointer (`728`); `TABLE`; the blocks live, the regions
pairwise apart, none the runtime's or a GOT slot, apart from `TABLE`, the constants, the read-only
data (the jump tables, `JtAt`) and the plan's reads; all but the frame apart from the callees'
stack below it (`stack`). -/
structure Held [Host] (c : Ctx) (s : LS) (d : DataMem) : Prop where
  mem : MemFullAt d c.ma s.hm s.mem
  fp : WordAt d (c.slot 92) 4 s.r.fp
  nextFree : WordAt d (c.slot 956) 4 s.r.nextFree
  taken : TakenAt c s d
  rows : RowSetAt d c.rows s.rh
  /-- The rows' chunks lie as the build reads them. -/
  rowsForm : RowSetForm s.rh
  /-- The counts' and the Keccak steps' buffers lie as the build reads them. -/
  vecsForm : VecsForm s.hc s.hk
  lanes : VecHdrAt d c.la s.hk s.ks.size
  held : c.K.Held d c.rows c.la s.es s.ks (rowSetBlocks s.rh ++ s.hk.block lanesBytes)
  places : RunTaken d c.ra
  shared : c.K.Shared d c.pl c.plan c.prog c.ph
  prog : WordAt d (c.ma + 728#64) 8 c.ph.program.toNat
  /-- The pc a conflict reports, in a pass. -/
  pcAt : ∀ pc, c.pc = some pc → WordAt d (c.ma + 764#64) 4 pc
  table : DlogTableAt s.σ d s.tb
  live : BlocksLive s.σ d s.blocks
  mapped : ∀ r ∈ c.fixedRegs, Mapped d r.1 r.2
  disj : Disjoint (s.regions c)
  notOwned : NotOwned s.σ (s.regions c)
  got : ∀ r ∈ s.regions c, GotApart r.1 r.2
  offTable : OffTable s.tb (s.regions c)
  consts : ConstsOff (s.regions c)
  vtable : ∀ r ∈ s.regions c, Apart (addrOf vtableLabel + 32#64) 8 r.1 r.2
  ro : ∀ r ∈ s.regions c, ∀ q ∈ roData, Apart r.1 r.2 q.1 q.2
  reads : ∀ p, InRegions (s.regions c) p → ¬ c.K.reads p
  readsOk : ∀ p, c.K.reads p → ¬ s.σ.own p ∧ (d.get? p).isSome ∧
    ¬ TableMem s.tb p ∧ ¬ InRange (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 16) p
  jt : ∀ k, Placed ExecuteMem.code k → JtAt d k
  wconsts : WalkConsts d
  roTable : OffTable s.tb roData
  constsTable : OffTable s.tb constRegs
  memLiveOff : ∀ b ∈ s.σ.live, ∀ p, InRange b.1 b.2 p → ¬ InRange c.ma memBytes p
  roOk : ∀ q ∈ roData, Mapped d q.1 q.2 ∧ NoWrap q.1 q.2 ∧ ∀ i < q.2, ¬ s.σ.own (q.1 + BitVec.ofNat 64 i)
  pos : ∀ b ∈ s.blocks, 0 < b.2
  empty : EmptyGroupOk s.σ d c.ma (s.regions c) ∧ (s.hm.t.mask = 0 → OffTable s.tb [(s.hm.ctrl, 16)])
  stack : (∀ r ∈ s.blocks ++ c.fixedRegs.tail,
      Apart r.1 r.2 (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8)) ∧
    (s.hm.t.mask = 0 → Apart s.hm.ctrl 16 (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8)) ∧
    ∀ q ∈ roData, Apart q.1 q.2 (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8)
  /-- The strings `ExecError::new` reads (`ErrBytesAt`, `WalkMemPre.errConsts`): read-only data
  that does not wrap, none the runtime's, apart from the loop's regions, `TABLE` and its blocks,
  and the callees' stack. -/
  errConsts : ErrBytesAt d ∧ ∀ r ∈ errConstRegions, NoWrap r.1 r.2 ∧
    (∀ i < r.2, ¬ s.σ.own (r.1 + BitVec.ofNat 64 i)) ∧ (∀ q ∈ s.regions c, Apart q.1 q.2 r.1 r.2) ∧
    OffTable s.tb [r] ∧ Apart r.1 r.2 (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8)

/-- **At a state of the loop**: RSP `R`, the direction flag clear, the runtime's precondition for
calls with `S` bytes of stack (and the return slot), the constants the hints' callees read
(`HintsConsts`, the vtable, `TABLE` off the stack), the objects (`Held`), the fixed locals. -/
structure On [Host] (c : Ctx) (s : LS) (L : Nat) (m : MachineData) : Prop where
  rsp : rspOf m = c.R
  align : c.R.toNat % 16 = 0
  df : m.df = false
  rt : RtPre c.rt (c.S + 8) s.σ m
  consts : HintsConsts s.σ m (c.S + 8) ∧ VtableAt m.dmem ∧ VtableOffStack s.σ m (c.S + 8) ∧
    ConstsOffTable
  tableOff : TableOffStack m (c.S + 8) ∧ TableBlocksOffStack s.tb m (c.S + 8)
  held : Held c s m.dmem
  slots : Slots c s L m.dmem

/-- **A step of the loop** from `s` at `m` to `s'` at `m'`, handing out the error's blocks `eb`:
memory changed only in the frame, the objects, the result, the old blocks, `TABLE`'s memory and
the callees' stack below the frame;
the runtime owns only what it owned, what was unmapped and the old blocks; the blocks swapped,
each new one (and `TABLE`'s, if built, and `eb`) handed out; the taken parts' headers kept; the
links' table back at the static empty group only if it was there; none of the error's blocks one of
`TABLE`'s new ones. -/
structure Step [Kraken.Labels] (c : Ctx) (s s' : LS) (eb : List Region) (m m' : MachineData) :
    Prop where
  frame : ProverX64V3Clmul.KeccakGkr.Frame c.rt s.σ s'.σ (fun p ↦ InRegions c.fixedRegs p ∨ TableMem s'.tb p ∨
    InRange (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) p) (InRegions s.blocks) m m'
  live : LiveSwap s.σ s'.σ s.blocks (s'.blocks ++ tableNew s.tb s'.tb ++ eb)
  handed : ∀ b ∈ s'.blocks ++ tableNew s.tb s'.tb ++ eb,
    b ∈ s.blocks ∨ Handed (c.S + 8) s.σ s'.σ (InRegions s.blocks) m m' b.1 b.2
  table : TableStep s.tb s'.tb
  g : s'.hs = s.hs ∧ s'.ent = s.ent ∧ s'.hc = s.hc ∧ s'.pcs = s.pcs
  /-- The links' table is empty after only if it was before, at the same static group. -/
  mask : s'.hm.t.mask = 0 → s.hm.t.mask = 0 ∧ s'.hm.ctrl = s.hm.ctrl
  /-- None of `TABLE`'s new blocks is an error's: the returned blocks are pairwise apart
  (`WalkMemRet`). -/
  errNew : ∀ b ∈ eb, b ∉ tableNew s.tb s'.tb

/-- A handler leaves the frame's locals: the fixed ones, the iteration's (`hl`: the hint loop's
too). -/
def KeepsLocals (c : Ctx) (hl : Bool) (m m' : MachineData) : Prop :=
  ∀ p, slotBytes c p ∨ iterBytes c p ∨ (hl ∧ hintLoopBytes c p) → m'.dmem.get? p = m.dmem.get? p

/-- An op handler leaves the fixed locals (the iteration's it may reuse: the loop's head writes
them again). -/
def KeepsSlots (c : Ctx) (m m' : MachineData) : Prop :=
  ∀ p, slotBytes c p → m'.dmem.get? p = m.dmem.get? p

/-- **An error at the result that names its fault's variant and its pc**: `ErrAt` owning `eb`, the
fault's tag `t` and, in a pass, the pass's pc at the words `ErrIs` reads. -/
def ErrFor (c : Ctx) (d : DataMem) (eb : List Region) (t : Nat) : Prop :=
  ErrAt d c.res eb ∧ ∀ q, c.pc = some q →
    wordOf d (c.res + BitVec.ofNat 64 (8 * 3)) 8 % 2 ^ 32 = t ∧
      wordOf d (c.res + BitVec.ofNat 64 (8 * 12)) 8 % 2 ^ 32 = q

/-! ## The hint handlers -/

/-- **The run's streams are enough**: the plan's, so that a mark and a hint's stream number (`PlanWF.streams`) are in range, and
the one that a `Stop::At` names. -/
def StreamsOk (plan : Plan) (stop : Stop) (r : Run) : Prop :=
  plan.streams.size ≤ r.streams.size ∧ ∀ p q n, stop = .at p q n → q < r.streams.size

theorem StreamsOk.of_size {plan : Plan} {stop : Stop} {r r' : Run} (h : StreamsOk plan stop r) (he : r'.streams.size = r.streams.size) :
    StreamsOk plan stop r' :=
  ⟨he ▸ h.1, fun p q n hs ↦ he ▸ h.2 p q n hs⟩

/-- **At a hint handler's entry**, the hint `h` the `i`th of `n` at `hp + 40 i` in the plan's list
at the pc, its stream `sid`, the loop in `s`: RSP `R` (`On`), R14 the hint (also at `96`), EBX its
stream, RBP the `Mem`, EAX the tag, its fields (`hintFields`), `hintWF` and no print; the iteration's locals
and the hint loop's. -/
structure HintPre [Host] (c : Ctx) (s : LS) (L : Nat) (i n : Nat) (hp sp : BitVec 64)
    (h : RHint) (sid : Nat) (m : MachineData) : Prop where
  on : On c s L m
  iter : IterLocals c s.r.pc s.r.steps s.r.fp m.dmem
  loop : HintLoop c i n hp sp m.dmem
  r14 : reg m .r14 = hp + BitVec.ofNat 64 (40 * i)
  w96 : WordAt m.dmem (c.slot 96) 8 (hp + BitVec.ofNat 64 (40 * i)).toNat
  rbx : (reg m .rbx).toNat = sid
  sidLt : sid < 2 ^ 32
  /-- A witness hint's stream is one of the run's. -/
  sidIn : h.streamName.isSome → sid < s.r.streams.size
  rbp : reg m .rbp = c.ma
  rax : (reg m .rax).toNat = hintTag h
  wf : hintWF h
  noPrint : h.isPrint = false
  hint : hintFields m.dmem (hp + BitVec.ofNat 64 (40 * i)) h ∧
    WordAt m.dmem (hp + BitVec.ofNat 64 (40 * i)) 4 (hintTag h)
  hintMapped : Mapped m.dmem (hp + BitVec.ofNat 64 (40 * i)) 40
  hintReads : NoWrap (hp + BitVec.ofNat 64 (40 * i)) 40 ∧
    ∀ j < 40, c.K.reads (hp + BitVec.ofNat 64 (40 * i) + BitVec.ofNat 64 j)
  refReads : ∀ p, hintRefs m.dmem (hp + BitVec.ofNat 64 (40 * i)) h p → c.K.reads p

/-- **A call from the loop may stop at a capacity overflow in an error's text** (`Wide`). -/
abbrev Ctx.Wide [Host] (c : Ctx) : Prop := WalkMem.Wide c.K c.rt c.S

/-- **A hint handler's end**: at the hint loop's next hint (`.LBB484_26`, 242) with RSP `R`, the
loop in a state `s'` whose model is `runHint`'s, the Keccak steps, the steps handed and the rows'
headers kept; or at the error exit (`.LBB484_1099`, 7658) with the error, owning `eb`, written to
the result, its fault the model's and its pc the pass's (`ErrFor`), and `runHint` failing; either
way a `Step`, the locals kept. Or a stop: a failed allocation, or, where `runHint` fails and `W` holds, any allocation failure's entry. -/
def HintPostIf [Host] (W : Prop) (c : Ctx) (k : Nat) (s : LS) (L : Nat) (h : RHint) (sid : Nat)
    (m : MachineData) (st : MachineState) : Prop :=
  (KeepsLocals c true m st.data ∧
  ((st.pc = Host.addrOf (k + 242) ∧ ∃ s' : LS, On c s' L st.data ∧ Step c s s' [] m st.data ∧
      runHint s.mem s.r h sid = .ok (s'.mem, s'.r) ∧ s'.ks = s.ks ∧ s'.es = s.es ∧
      s'.rh = s.rh ∧ s'.hk = s.hk) ∨
    (st.pc = Host.addrOf (k + 7658) ∧ ∃ (s' : LS) (eb : List Region) (f : Fault),
      On c s' L st.data ∧ Step c s s' eb m st.data ∧ ErrFor c st.data.dmem eb (SegWalk.faultTag f) ∧
      (∀ b ∈ eb, b ∉ s'.blocks) ∧ runHint s.mem s.r h sid = .error f ∧ s'.ks = s.ks ∧ s'.es = s.es))) ∨
    FailStop ((∃ f, runHint s.mem s.r h sid = .error f) ∧ W) st

/-- **`HintPostIf` where only an error's text may stop at a capacity overflow** (`Ctx.Wide`). -/
abbrev HintPost [Host] (c : Ctx) (k : Nat) (s : LS) (L : Nat) (h : RHint) (sid : Nat) (m : MachineData) (st : MachineState) : Prop := HintPostIf c.Wide c k s L h sid m st

/-- **Hint handler `t`'s obligation** (`RHint`'s tag `t`, the target of `.LJTI484_0`'s entry `t`),
for the walk's kit `K`, runtime `rt` and callees' stack `S` (a call from the loop's RSP `R - 8` has
`S` bytes below): from its entry in `HintPre`, the machine reaches `HintPostIf W`. -/
def HintOkIf [Host] (W : Prop) (K : MemWalkKit) (rt : Runtime) (S : Nat) (t : Nat) : Prop :=
  ∀ k, Placed ExecuteMem.code k → ∀ (c : Ctx) s L i n hp sp h sid m, c.K = K → c.rt = rt →
    c.S = S → hintTag h = t →
    HintPre c s L i n hp sp h sid m →
    Eventually (step1 Host.exe) (HintPostIf W c k s L h sid m) ⟨m, Host.addrOf (k + jtTarget 0 t)⟩

/-- **`HintOkIf` where only an error's text may stop at a capacity overflow** (`Wide`). -/
abbrev HintOk [Host] (K : MemWalkKit) (rt : Runtime) (S : Nat) (t : Nat) : Prop := HintOkIf (Wide K rt S) K rt S t

/-! ## The op handlers -/

/-- The op `48 pc` bytes past `ops`, as the dispatch loads it: RAX `ops`, RCX `48 pc`, R13
`pc + 2`; the tag and the next byte, the `u32` at `4`, the words at `8`, `16`, `24`. -/
def OpRegs (d : DataMem) (ops : BitVec 64) (pc : Nat) (m : MachineData) : Prop :=
  let a := ops + BitVec.ofNat 64 (48 * pc)
  reg m .rax = ops ∧ reg m .rcx = BitVec.ofNat 64 (48 * pc) ∧
    reg m .r13 = BitVec.ofNat 64 (pc + 2) ∧ Mapped d a 48 ∧
    WordAt d a 1 (reg m .r15).toNat ∧ WordAt d (a + 1#64) 1 (reg m .r10).toNat ∧
    WordAt d (a + 4#64) 4 (reg m .r9).toNat ∧ WordAt d (a + 8#64) 8 (reg m .rbx).toNat ∧
    reg m .r8 = reg m .rbx >>> 32 ∧ WordAt d (a + 16#64) 8 (reg m .rbp).toNat ∧
    WordAt d (a + 24#64) 8 (reg m .r14).toNat

/-- **At an op handler's entry**, the op `op` at the pc, the loop in `s` (the model past the hints,
the g-power cover and the bytecode count: the state the op runs from): RSP `R` (`On`), RAX and RCX
the op's place, its bytes in R15, R10, R9, RBX, R8, RBP, R14 (`OpRegs`); the iteration's locals, the count before
(`1264`); the counts in range, the step count below the limit; the cells' counts the steps handed
so far's (`esCnt`), the pc's count theirs and this step's (`esBc`); nothing past `used` (`clean`). -/
structure OpPre [Host] (c : Ctx) (s : LS) (L : Nat) (op : Op) (m : MachineData) : Prop where
  on : On c s L m
  iter : IterLocals c s.r.pc s.r.steps s.r.fp m.dmem
  pcLt : s.r.pc < c.plan.prog.size
  ins : OpIns op (ProverAsm.Model.Trace.insAt c.prog s.r.pc)
  op : c.plan.prog[s.r.pc]? = some op
  regs : OpRegs m.dmem c.ph.ops s.r.pc m
  opReads : NoWrap (c.ph.ops + BitVec.ofNat 64 (48 * s.r.pc)) 48 ∧
    ∀ j < 48, c.K.reads (c.ph.ops + BitVec.ofNat 64 (48 * s.r.pc) + BitVec.ofNat 64 j)
  count : WordAt m.dmem (c.slot 1264) 8 (s.r.bytecodeCount s.r.pc - 1)
  cnt : s.mem.CountsLe ∧ s.mem.counts ≤ 30 * s.r.steps ∧ (∀ i, s.r.bytecodeCount i ≤ s.r.steps + 1) ∧
    s.r.steps < ProverAsm.Model.Execute.maxSteps
  rows : s.mem.cnt = esCnt s.es ∧ s.r.bytecodeCount = cntBump (esBc s.es) s.r.pc
  clean : s.mem.Clean
  /-- The run's lists are within its steps. -/
  sizes : ProverAsm.Model.Segments.SizesBy (s.mem, s.r, s.ks)

/-- The loop's head's registers: EDI the pc, EDX `ending_pc`, RCX the step count, RAX the lists'
count, RBP the `Mem`, R14 the `Run`. -/
def HeadRegs (c : Ctx) (r : Run) (m : MachineData) : Prop :=
  reg m .rdi = BitVec.ofNat 64 r.pc ∧ reg m .rdx = BitVec.ofNat 64 (c.plan.prog.size - 1) ∧
    reg m .rcx = BitVec.ofNat 64 r.steps ∧ reg m .rax = BitVec.ofNat 64 c.ph.nLists ∧
    reg m .rbp = c.ma ∧ reg m .r14 = c.ra

/-- **An op handler's end**, the op `op` run from `s`: the model's `runOp` gives `(mem', r', ks')`
and the step's row is handed the trace (`emitOf`); then either at the back edge `.LBB484_856`
(5720), EDI the pc, the loop in `s'` with that model, `r'`'s pc the next one; or at the loop's head
(126), its registers, `s'` with the step counted; the new pc and `fp` `u32`s, the counts in range
(`CountsIn`, the step counted); or at the error
exit with `runOp` failing; each a `Step`, the fixed locals kept (`KeepsSlots`). Or a stop, as `HintPostIf`'s. -/
def OpPostIf [Host] (W : Prop) (c : Ctx) (k : Nat) (s : LS) (L : Nat) (op : Op) (m : MachineData)
    (st : MachineState) : Prop :=
  (KeepsSlots c m st.data ∧
  ((∃ s' : LS, On c s' L st.data ∧ Step c s s' [] m st.data ∧
      runOp c.plan s.ks s.mem s.r op = .ok (s'.mem, s'.r, s'.ks) ∧
      s'.es = s.es ++ [ProverAsm.Model.Execute.emitOf c.prog s.mem s.r op] ∧
      st.pc = Host.addrOf (k + 5720) ∧ reg st.data .rdi = BitVec.ofNat 64 s.r.pc ∧
      s'.r.pc = s.r.pc + 1 ∧ s'.r.fp < 2 ^ 32 ∧ WordAt st.data.dmem (c.slot 1232) 8 s.r.steps ∧
      CountsIn s'.mem { s'.r with steps := s.r.steps + 1 }) ∨
    (∃ (s' : LS) (r' : Run), On c s' L st.data ∧ Step c s s' [] m st.data ∧
      runOp c.plan s.ks s.mem s.r op = .ok (s'.mem, r', s'.ks) ∧ s'.r = { r' with steps := s.r.steps + 1 } ∧
      s'.es = s.es ++ [ProverAsm.Model.Execute.emitOf c.prog s.mem s.r op] ∧
      st.pc = Host.addrOf (k + 126) ∧ HeadRegs c s'.r st.data ∧ s'.r.pc < 2 ^ 32 ∧
      s'.r.fp < 2 ^ 32 ∧ CountsIn s'.mem s'.r) ∨
    (st.pc = Host.addrOf (k + 7658) ∧ ∃ (s' : LS) (eb : List Region) (f : Fault),
      On c s' L st.data ∧ Step c s s' eb m st.data ∧ ErrFor c st.data.dmem eb (SegWalk.faultTag f) ∧
      (∀ b ∈ eb, b ∉ s'.blocks) ∧ runOp c.plan s.ks s.mem s.r op = .error f))) ∨
    FailStop ((∃ f, runOp c.plan s.ks s.mem s.r op = .error f) ∧ W) st

/-- **`OpPostIf` where only an error's text may stop at a capacity overflow** (`Ctx.Wide`). -/
abbrev OpPost [Host] (c : Ctx) (k : Nat) (s : LS) (L : Nat) (op : Op) (m : MachineData) (st : MachineState) : Prop := OpPostIf c.Wide c k s L op m st

/-- **Op handler `t`'s obligation** (`Op`'s tag `t`, the target of `.LJTI484_2`'s entry `t`), for
`K`, `rt` and `S` as `HintOk`'s: from its entry in `OpPre`, the machine reaches `OpPostIf W`. -/
def OpOkIf [Host] (W : Prop) (K : MemWalkKit) (rt : Runtime) (S : Nat) (t : Nat) : Prop :=
  ∀ k, Placed ExecuteMem.code k → ∀ (c : Ctx) s L op m, c.K = K → c.rt = rt → c.S = S →
    opTag op = t → OpPre c s L op m →
    Eventually (step1 Host.exe) (OpPostIf W c k s L op m) ⟨m, Host.addrOf (k + jtTarget 2 t)⟩

/-- **`OpOkIf` where only an error's text may stop at a capacity overflow** (`Wide`). -/
abbrev OpOk [Host] (K : MemWalkKit) (rt : Runtime) (S : Nat) (t : Nat) : Prop := OpOkIf (Wide K rt S) K rt S t

/-- The handlers: the hints' sixteen and the ops' six. -/
inductive Handler where
  | hint (t : Fin 16)
  | op (t : Fin 6)

/-- **A handler's obligation.** -/
def HandlerOkIf [Host] (W : Prop) (K : MemWalkKit) (rt : Runtime) (S : Nat) : Handler → Prop
  | .hint t => HintOkIf W K rt S t
  | .op t => OpOkIf W K rt S t

/-- **`HandlerOkIf` where only an error's text may stop at a capacity overflow** (`Wide`). -/
abbrev HandlerOk [Host] (K : MemWalkKit) (rt : Runtime) (S : Nat) : Handler → Prop := HandlerOkIf (Wide K rt S) K rt S

/-- **The pc's count before the step** (as `1264` holds it) is the steps' (`esBc`), below `2^32`. -/
theorem OpPre.bc_prev [Host] {c : Ctx} {s : LS} {L : Nat} {op : Op} {m : MachineData}
    (h : OpPre c s L op m) :
    s.r.bytecodeCount s.r.pc - 1 = esBc s.es s.r.pc ∧ s.r.bytecodeCount s.r.pc - 1 < 2 ^ 32 := by
  have h1 : s.r.bytecodeCount s.r.pc = esBc s.es s.r.pc + 1 := by rw [h.rows.2]; simp [cntBump]
  have h2 := h.cnt.2.2.1 s.r.pc
  have h3 := h.cnt.2.2.2
  have hm : ProverAsm.Model.Execute.maxSteps = 134217728 := by decide
  rw [hm] at h3
  rw [h1, Nat.add_sub_cancel]
  exact ⟨rfl, by omega⟩

end

end ProverX64V3Clmul.Execute.WalkMem
