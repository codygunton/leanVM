module

public import ProverX64V3Clmul.Execute.WalkMem.Contract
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

open ProverAsm.Model.Trace (esCnt esBc cntBump readCountsN rowCounts countsOf)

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

/-- The iteration's locals' bytes. -/
def iterBytes (c : Ctx) (p : BitVec 64) : Prop :=
  InRange (c.slot 20) 4 p ∨ InRange (c.slot 80) 4 p ∨ InRange (c.slot 432) 8 p ∨
    InRange (c.slot 1232) 8 p ∨ InRange (c.slot 48) 8 p ∨ InRange (c.slot 72) 8 p ∨
    InRange (c.slot 128) 8 p ∨ InRange (c.slot 136) 8 p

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

end

end ProverX64V3Clmul.Execute.WalkMem
