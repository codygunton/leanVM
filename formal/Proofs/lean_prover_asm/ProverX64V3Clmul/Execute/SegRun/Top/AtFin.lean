module

public import ProverAsm.Model.Segments.LoopsCounts
public import ProverX64V3Clmul.Execute.ExecOnce.Contract
public import ProverX64V3Clmul.Execute.ExecOnce.LiveFrom
public import ProverX64V3Clmul.Execute.WalkMem.Callees
public import ProverX64V3Clmul.Execute.SegRun.Contract
public import ProverX64V3Clmul.Execute.SegRun.Outs.Contract
public import ProverX64V3Clmul.Execute.SegRun.Worker.Contract
public import ProverX64V3Clmul.Execute.SegRun.Worker.OutRows
public import ProverAsm.Runtime.FixupsTable
public import ProverAsm.Model.Segments.SegWalk
public import ProverAsm.Model.Segments.Frame
public import ProverAsm.Model.Execute.Equiv
public import ProverAsm.Model.Execute.EmitKeccak
public import ProverAsm.Model.Segments.Exec
public import ProverX64V3Clmul.Execute.SegWalk.Kit.Walk

/-!
# `segments::run` at `finish`'s first block (x86-64): the cut `AtFin`

`AtFin` is what `segments::run` (`Execute.SegmentsRun.code`, `segments.rs:192`) has at directive `3625`
(`.LBB485_567`), where the inlined `finish` starts: every segment's output is merged. It is stated on the machine
(pc, RSP, memory), for a call from the machine `m0` (`Ctx`). This module proves nothing of the code before the cut:
`AtFin` is the interface that the merge's part must reach and that `finish`'s part starts from.

Every cut of the call holds `Base`:

- RSP is `R = rspOf m0 - 2440`: the six pushed registers are at `R + 2392 ...`, the return address at `R + 2440`
  (`Saved`);
- `Sofar`: memory and the runtime went from `m0` and `σ0` as the runtime's contracts allow: the C library may unmap
  the pages of its own memory and of the blocks that it took back (`RtPostRel`), so only the other bytes stay mapped
  (`Sofar.kept`), and the threads are the same (`Sofar.threads`).

The model is `Loops (execDriver plan) (segMachine plan) threads` (`ProverAsm.Model.Segments`) over `WalkState GPow`.
What does not change on the way from the dispatch to `finish` is in `PassE`: its `GoOk` holds the model's state facts
that the dispatch started with, and `InsMatch plan prog` (`GoOk.ins`): `SegRunPre.goOk` gives them all from the
precondition `SegRunPre` at the dispatch.

The cuts on the way, by directive, which name the producers in the fields' docstrings: `Head` 44, `Ready` 1873,
`Launch` 2006, `Ran` 2131, `MergeHead` 2241. Part (a) ends at `Ready`, (b) at `Launch`, (c) at `Ran`, (d) at the first
`MergeHead`, (e) at `AtFin`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (Mem Run Plan ExecError WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Loops Walk Prediction Arg SegOut RunSegs mergeAll prep bounds
  segmentCount reach execDriver segMachine LoopsRows SegsCountRows)
open ProverAsm.Model.Trace (CountRow)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Execute.SegRun (OutRowsRan)
open ProverX64V3Clmul.Execute.SegRun (slot OutAt OutHdrs mergedSeg mergeMems MemAt PredAt ArgsAt RunAt outBytes WalkKit outsBlocks)
open ProverAsm.Runtime (SegFixupsAt SegFixupsReads)
open ProverX64V3Clmul.Execute.SegRun.Args (argsConsts emptyTableLabel emptyGroupLabel seedsPoolLabel)
open ProverAsm.Statement.RawVec

@[expose] public section

/-! ## The call -/

/-- **A call of `segments::run`**: what `SegmentsRunSpec` quantifies, the machine `m0` at the
entry and the code's place `k`. -/
structure Ctx [Kraken.Labels] where
  K : MemWalkKit
  /-- The segment workers' kit's shared reads (`Ctx.KS`). -/
  KSreads : BitVec 64 → Prop
  /-- The segment workers' kit's streams' entries' predicate (`Ctx.KS`). -/
  KSentries : DataMem → BitVec 64 × Nat → Option (Array (List LeanVM.Parameters.E)) → Prop
  E : DispatchEnv
  rt : Runtime
  S : Nat
  σ0 : RtState
  plan : Plan
  prog : LeanIsaProgram
  threads : Nat
  x0 : WalkState GPow
  es0 : List ProverAsm.Model.Trace.Emit
  bl0 : List Region
  tb0 : Option GPowHdr
  m0 : MachineData
  k : Nat
  /-- What the outputs' array's address is held to while they merge (`OutsPin`): the merge's cuts have the address under `∃`, and this keeps it
  the segments' run's. No other fact reads it; `Pin.lean` moves the cuts' facts between two values of it. -/
  pin : BitVec 64 → Prop := fun _ ↦ True

namespace Ctx

variable [Kraken.Labels] (c : Ctx)

/-- **The segment workers' kit** (`WorkerSpec`'s): the worker's kit (`SegWalk.Kit.workerKit`), so
what an output's blocks hold is `HeapAt walkConsts` (`Heap`) whatever its shared reads: a pass's
kit (`workerKit` of other reads) has the same `Heap` by `rfl`. -/
noncomputable def KS : WalkKit GPow := SegWalk.Kit.workerKit c.KSreads c.KSentries

/-- RSP in the body: the entry's less the six pushes and the 2392 bytes of locals. -/
def R : BitVec 64 := rspOf c.m0 - 2440#64

/-- The `Mem`, the `Run`, the Keccak steps' `Vec`, the result, the plan: the entry's arguments. -/
def ma : BitVec 64 := reg c.m0 .rdx
def ra : BitVec 64 := reg c.m0 .rcx
def la : BitVec 64 := reg c.m0 .r8
def res : BitVec 64 := reg c.m0 .rdi
def pl : BitVec 64 := reg c.m0 .rsi

/-- The entry's machine with the memory `d`: the machine the precondition's facts are about, at a
cut. -/
def virt (d : DataMem) : MachineData := { c.m0 with dmem := d }

/-- The machine at directive `i`. -/
def At [Host] (i : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (c.k + i) ∧ rspOf st.data = c.R

/-- The model's run (`ExecOnce.SegRunPost`'s). -/
abbrev Run' : WalkState GPow → Except ExecError (Option (WalkState GPow)) → Prop :=
  Loops (execDriver c.plan) (segMachine c.plan) c.threads

/-- What the postcondition lets the call write, `TABLE`'s memory aside. -/
def W (p : BitVec 64) : Prop := WalkMem.WalkW c.m0 c.bl0 p ∨ c.E.writes c.m0 p

end Ctx

/-! ## What every cut holds -/

/-- The callee-saved registers the prologue pushes, from `R + 2392` up. -/
def savedRegs : List Reg64 := [.rbx, .r12, .r13, .r14, .r15, .rbp]

/-- **The frame's saved words**: the pushed registers (`savedRegs`, the entry's) and the return
address, which the epilogue restores. -/
def Saved [Kraken.Labels] (c : Ctx) (d : DataMem) : Prop :=
  (∀ i (hi : i < savedRegs.length), WordAt d (c.R + BitVec.ofNat 64 (2392 + 8 * i)) 8
    (reg c.m0 savedRegs[i]).toNat) ∧
  WordAt d (c.R + 2440#64) 8 (wordOf c.m0.dmem (rspOf c.m0) 8)

/-- The caller's objects: the result, the `Mem`, the `Run`, the Keccak steps' `Vec`. -/
def objRegions [Kraken.Labels] (c : Ctx) : List Region :=
  [(c.res, walkResBytes), (c.ma, memBytes), (c.ra, runBytes), (c.la, 24)]

/-- **The bytes the call writes itself**: its stack (`scratch`), the objects, the live blocks
`lv`. -/
def Wable [Kraken.Labels] (c : Ctx) (lv : List Region) (p : BitVec 64) : Prop :=
  scratch c.m0 (c.S + segRunFrame) p ∨ InRegions (objRegions c ++ lv) p

/-- `p` is none of the runtime's GOT slots' bytes. -/
def OffGot [Kraken.Labels] (p : BitVec 64) : Prop :=
  ∀ l ∈ runtimeSyms, ∀ i < 8, p ≠ gotAddr l + BitVec.ofNat 64 i

/-- The read-only regions whose bytes `segments::run`'s precondition keeps off what a dispatch writes: its
constant pools, its other read-only objects, the workers' pools. -/
def statRegions [Kraken.Labels] : List Region :=
  ProverAsm.Statement.tableRegions runRoData ++ (segRunRoRegions ++ SegWalk.segPoolRegions)

/-- A read-only byte: of the image, of the plan's shared reads or of the plan's first word. -/
def RoByte [Kraken.Labels] (c : Ctx) (q : BitVec 64) : Prop :=
  InRegions segRunImageRegions q ∨ c.K.reads q ∨ InRange c.pl 8 q

/-- **Static at the entry**: data memory, none of the runtime's, off the call's stack, none of what the call
writes. -/
def Static0 [Kraken.Labels] (c : Ctx) (q : BitVec 64) : Prop :=
  ¬ c.σ0.own q ∧ (c.m0.dmem.get? q).isSome ∧ ¬ scratchRet c.m0 (c.S + segRunFrame) q ∧
    ¬ WalkMem.WalkW c.m0 c.bl0 q

/-- **A dispatch and the read-only regions**, memory `d`: it writes none of `statRegions`, and the pool's
environment reads none of them but the constant pools. -/
def DispOff [Kraken.Labels] (c : Ctx) (d : DataMem) : Prop :=
  (∀ q, InRegions statRegions q → ¬ c.E.writes (c.virt d) q) ∧
    ∀ q, InRegions (segRunRoRegions ++ SegWalk.segPoolRegions) q → ¬ c.E.reads (c.virt d) q

/-- **So far as the postcondition allows**: from `m0` and `σ0` to memory `d` and the runtime at `σ`,
memory changed only in the runtime's memory, the scratch stack (the frame among it), the writes
`W`, `TABLE`'s memory and unmapped bytes, and stays mapped but for the runtime's memory at the entry and the objects'
old blocks, which the C library may unmap once it has them; the runtime's invariant, its live
blocks apart, its GOT slots; it owns only what it owned, what was unmapped or the objects' old
blocks; the caller's live blocks `bl0` swapped for `lv` (the objects' blocks and the function's
own, each handed out); `TABLE` gone from its state to `tb`; the hole left alone; the pool's
environment kept. -/
structure Sofar [Kraken.Labels] (c : Ctx) (σ : RtState) (lv : List Region) (tb : Option GPowHdr)
    (d : DataMem) : Prop where
  inv : c.rt.Inv σ d
  apart : LiveApart σ d
  same : SameOutside c.m0.dmem d (fun p ↦ c.σ0.own p ∨ scratch c.m0 (c.S + segRunFrame) p ∨
    c.W p ∨ TableMem tb p ∨ (c.m0.dmem.get? p).isNone)
  kept : KeptOff (fun p ↦ c.σ0.own p ∨ InRegions c.bl0 p) c.m0.dmem d
  /-- No call of the runtime changes the threads that the state names (`RtPostRel`). -/
  threads : SameThreads c.σ0 σ
  own : ∀ p, σ.own p → c.σ0.own p ∨ (c.m0.dmem.get? p).isNone ∨ InRegions c.bl0 p
  got : GotSlots σ d
  /-- The caller's live blocks `bl0` swapped for the call's `lv` and the blocks of the `TABLE` built
  since the entry (`tableNew c.tb0 tb`), as `SegRunPost`'s swap; `handed` and `fresh` are about
  `lv` only. -/
  swap : ExecOnce.LiveFrom c.σ0 σ c.m0 c.bl0 (lv ++ tableNew c.tb0 tb)
  handed : ∀ b ∈ lv, b ∈ c.bl0 ∨
    Handed (c.S + segRunFrame) c.σ0 σ (InRegions c.bl0) c.m0 (c.virt d) b.1 b.2
  table : ∀ t, DlogTableAt c.σ0 c.m0.dmem t → DlogTableAt σ d tb ∧ TableStep t tb ∧
    ∀ hb, tb = some hb → ∀ b ∈ hb.blocks ProverAsm.Model.Hints.babyTable, 0 < b.2
  hole : HoleKept c.m0 (c.virt d)
  pool : c.E.Ok σ (c.virt d) c.threads
  /-- No live block on the call's stack (`SegRunPre.stackLive`): a block handed out since is off
  it (`Handed`). -/
  stackLive : StackOffLive σ (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame)) (c.S + segRunFrame + 8)
  /-- The runtime's precondition for the call's stack (`SegRunPre.rt`, kept): what a callee's
  `RtPre` at `R - 8` is built from. -/
  rtPre : RtPre c.rt (c.S + segRunFrame) σ (c.virt d)
  /-- A live block that is not the caller's is the call's own: not live at the entry, not one the
  pool needs, apart from `TABLE` and from what the pool reads; so the call may free it. -/
  fresh : ∀ b ∈ lv, (b ∉ c.bl0 → b ∉ c.σ0.live) ∧ ¬ c.E.needs (c.virt d) b ∧ OffTable tb [b] ∧
    ∀ q, c.E.reads (c.virt d) q → ¬ InRange b.1 b.2 q
  /-- The objects are off the call's stack (an entry fact). -/
  objsOff : ∀ r ∈ objRegions c, Apart r.1 r.2 (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame))
    (c.S + segRunFrame + 8)
  /-- The objects are apart from every live block. -/
  objsLive : ∀ r ∈ objRegions c, ∀ x ∈ σ.live, Apart r.1 r.2 x.1 x.2
  /-- What the pool reads is data memory, neither the runtime's nor on the call's stack: a callee
  keeps it. -/
  reads : ∀ q, c.E.reads (c.virt d) q → ¬ σ.own q ∧ ¬ scratchRet c.m0 (c.S + segRunFrame) q ∧
    (d.get? q).isSome
  /-- What the call writes itself (`Wable`) is data memory, not the runtime's, not `TABLE`'s, none
  of the GOT slots, none the pool reads. -/
  wOk : ∀ p, Wable c lv p → ¬ σ.own p ∧ ¬ TableMem tb p ∧ ¬ c.E.reads (c.virt d) p ∧ OffGot p ∧
    (d.get? p).isSome
  /-- What the pool reads is not `TABLE`'s: a `TABLE` built since the entry is in blocks handed out,
  which hold none of it. -/
  tabReads : ∀ q, c.E.reads (c.virt d) q → ¬ TableMem tb q
  /-- The blocks of the `TABLE` built since the entry were free then: each byte the runtime's,
  unmapped or one of the objects' old blocks' (`handed` says it for `lv`). -/
  tabSrc : ∀ b ∈ tableNew c.tb0 tb, ∀ i < b.2, c.σ0.own (b.1 + BitVec.ofNat 64 i) ∨
    (c.m0.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone ∨ InRegions c.bl0 (b.1 + BitVec.ofNat 64 i)
  /-- The read-only bytes: static at the entry, not `TABLE`'s, with the value they had at the entry.
  Producers: at the entry `SegRunPre`; across a dispatch the pool's memory off them
  (`Sofar.callE`'s `hWpR`). -/
  image : ∀ q, RoByte c q → Static0 c q ∧ ¬ TableMem tb q ∧ d.get? q = c.m0.dmem.get? q
  /-- What the next dispatch writes and what the pool's environment reads, off the read-only regions.
  Producers: at the entry `SegRunPre`; across a dispatch the pool's environment
  (`Sofar.callE`'s `hdo'`). -/
  dispOff : DispOff c d

/-- **Where the call is**: at directive `i`, RSP `R`, the frame's saved words, `Sofar`. -/
structure Base [Host] (c : Ctx) (i : Nat) (σ : RtState) (lv : List Region)
    (tb : Option GPowHdr) (st : MachineState) : Prop where
  at' : c.At i st
  df : st.data.df = false
  saved : Saved c st.data.dmem
  sofar : Sofar c σ lv tb st.data.dmem

/-- **The continuation**: every run of the model from `s` is one from the entry's `x0`, its steps
`es0` and then `es'`. -/
def Cont [Kraken.Labels] (c : Ctx) (s : WalkState GPow) : Prop := ∀ r, c.Run' s r → c.Run' c.x0 r

/-- **What the loop keeps of the model's state** `x` with the steps `es`: the counts in range, the
counts the steps', every marked stream long enough for a loop, the g-power table sound, the plan's
streams; and the plan's ops are the program's instructions' kinds (`ins`). Producer: `SegRunPre.goOk`, at the dispatch. -/
structure GoOk [Kraken.Labels] (c : Ctx) (x : WalkState GPow) (es : List ProverAsm.Model.Trace.Emit) :
    Prop where
  counts : CountsOk x.1 x.2.1
  cnts : x.1.cnt = ProverAsm.Model.Trace.esCnt es ∧
    x.2.1.bytecodeCount = ProverAsm.Model.Trace.esBc es
  marks : ∀ pc l st, c.plan.lists pc = some l → l.mark = some st →
    ProverAsm.Model.Segments.mayBeLoop (ProverAsm.Model.Segments.streamLen x st) = true
  inv : x.1.g.Inv
  streams : c.plan.streams.size ≤ x.2.1.streams.size
  ins : InsMatch c.plan c.prog

/-- **A dispatch's rows' continuation**, `GoOk` where it starts: the dispatch of `p` (stream of `n`
entries) from `yp`, the steps `es'` pushed since the entry the emits of rows `rs`: a merge into `w` of
the segments' runs to `s'` and the outputs `gs`, whose rows made serial are `rows` (`SegsCountRows`),
then a run with segments from `w`, makes the rows of a run from `x0`. -/
def PassE [Kraken.Labels] (c : Ctx) (p : Prediction Arg) (n : Nat) (yp : WalkState GPow)
    (es' : List ProverAsm.Model.Trace.Emit) : Prop :=
  GoOk c yp (c.es0 ++ es') ∧
  ∃ rs : List CountRow, es' = rs.map (·.emit) ∧ ∀ w y s' gs rows rs'',
    ProverAsm.Model.Segments.Dispatch (segMachine c.plan) p
      (bounds n (segmentCount n c.threads)) yp (some w) →
    RunSegs (segMachine c.plan) p (bounds n (segmentCount n c.threads)) 0 yp (some (s', gs)) →
    SegsCountRows c.plan c.prog p (bounds n (segmentCount n c.threads)) (segmentCount n c.threads) 0
      yp s' (fun _ ↦ 0) rows →
    LoopsRows c.plan c.prog c.threads w y rs'' →
    LoopsRows c.plan c.prog c.threads c.x0 y (rs ++ rows ++ rs'')

/-! ## The frame's words at the loop's head -/

/-- **The words the loop's head reads in the frame** (`.LBB485_1` and the walks' calls): the
objects (`8` the `Mem`, `120` the `Run`, `272` the steps' `Vec`), the result (`320`), the plan
(`440`) and its slices' words (`1016`, `760`, `752`, `1008`: the plan's words `8`, `16`, `40`,
`32`), the addresses `976` (`Mem + 696`), `656` (`Mem + 48`), `968` (`Mem + 728`), `1000`
(`Run + 24`), `992` (`Run + 48`), `64` (`IN_TASK`'s address `it`), and the constants `744` (`0`),
`984` (`2 ^ 55 - 2`), `432` (`.Lanon.fa7bb112913a791c48da4d7d7df50f96.331`). -/
structure HeadSlots [Kraken.Labels] (c : Ctx) (it : BitVec 64) (d : DataMem) : Prop where
  ma : WordAt d (c.R + 8#64) 8 c.ma.toNat
  ra : WordAt d (c.R + 120#64) 8 c.ra.toNat
  la : WordAt d (c.R + 272#64) 8 c.la.toNat
  res : WordAt d (c.R + 320#64) 8 c.res.toNat
  pl : WordAt d (c.R + 440#64) 8 c.pl.toNat
  plan8 : WordAt d (c.R + 1016#64) 8 (wordOf c.m0.dmem (c.pl + 8#64) 8)
  plan16 : WordAt d (c.R + 760#64) 8 (wordOf c.m0.dmem (c.pl + 16#64) 8)
  plan40 : WordAt d (c.R + 752#64) 8 (wordOf c.m0.dmem (c.pl + 40#64) 8)
  plan32 : WordAt d (c.R + 1008#64) 8 (wordOf c.m0.dmem (c.pl + 32#64) 8)
  links : WordAt d (c.R + 976#64) 8 (c.ma + 696#64).toNat
  g : WordAt d (c.R + 656#64) 8 (c.ma + 48#64).toNat
  prog : WordAt d (c.R + 968#64) 8 (c.ma + 728#64).toNat
  counts : WordAt d (c.R + 1000#64) 8 (c.ra + 24#64).toNat
  rows : WordAt d (c.R + 992#64) 8 (c.ra + 48#64).toNat
  inTask : WordAt d (c.R + 64#64) 8 it.toNat
  zero : WordAt d (c.R + 744#64) 8 0
  mask : WordAt d (c.R + 984#64) 8 36028797018963966
  anon : WordAt d (c.R + 432#64) 8
    (addrOf ".Lanon.fa7bb112913a791c48da4d7d7df50f96.331").toNat

/-! ## The environment the calls need -/

/-- The `Mem` with the placeholder `GPow::new(0)` for its g-power table: what the `Mem` holds while
the segments run and merge (`dispatch` takes the table out, `segments.rs:298`). -/
def gless (m : Mem GPow) : Mem GPow := { m with g := GPow.new 0 }

/-- `n` bytes at `a` that the call's callees read: data memory, not wrapping, off the call's
stack and none of them the runtime's. -/
def Area [Host] (c : Ctx) (σ : RtState) (d : DataMem) (a : BitVec 64) (n : Nat) : Prop :=
  Mapped d a n ∧ NoWrap a n ∧
    (∀ i < n, ¬ scratchRet (c.virt d) (c.S + segRunFrame) (a + BitVec.ofNat 64 i)) ∧
    ∀ i < n, ¬ σ.own (a + BitVec.ofNat 64 i)

/-- **The environment of `segments::run`'s callees**, the runtime at `σ`, `TABLE` at `tb`, memory
`d`: `SegRunPre`'s facts that are about no object's contents (the plan shared, the shared reads,
the jump tables, the module's constants and read-only data, `TABLE`, the error strings, the GOT
slots), on the entry's machine with memory `d`. -/
structure RunEnv [Host] (c : Ctx) (σ : RtState) (tb : Option GPowHdr) (d : DataMem) : Prop where
  shared : ∃ ph, c.K.Shared d c.pl c.plan c.prog ph ∧ WordAt d (c.ma + 728#64) 8 ph.program.toNat
  readsOk : ∀ p, c.K.reads p → (d.get? p).isSome ∧ ¬ σ.own p ∧
    ¬ scratchRet (c.virt d) (c.S + segRunFrame) p ∧ ¬ TableMem tb p
  jt : ∀ k, Placed ExecuteMem.code k → JtAt d k
  wconsts : WalkConsts d
  roTable : OffTable tb roData
  constsTable : OffTable tb constRegs
  ro : ∀ r ∈ roData, Area c σ d r.1 r.2
  consts : HintsConsts σ (c.virt d) (c.S + segRunFrame) ∧ VtableAt d ∧
    VtableOffStack σ (c.virt d) (c.S + segRunFrame) ∧ ConstsOffTable
  table : DlogTableAt σ d tb ∧ TableOffStack (c.virt d) (c.S + segRunFrame) ∧
    TableBlocksOffStack tb (c.virt d) (c.S + segRunFrame)
  errConsts : ErrConstsAt σ (c.virt d) (c.S + segRunFrame) ∧ OffTable tb errConstRegions
  /-- `segments::run`'s constant pools (`runRoData`, from `SegRunPre.runRo`): in place,
  16-aligned, off the stack, none of them the runtime's. -/
  runRo : ∀ q ∈ runRoData, Area c σ d (addrOf q.1) 16 ∧ BytesAt d (addrOf q.1) q.2 ∧
    (addrOf q.1).toNat % 16 = 0
  /-- The segment workers' kit's read-only data (`KS.ro`) and shared reads (`KS.reads`), which an
  output's facts (`KS.Heap`, `OutAt`) read: data memory, neither the runtime's nor on the call's
  stack; its bytes are constant, so a callee keeps them. Producer: open, at the entry, by the
  composition that fixes `c.KS` (Agent B). `WorkerPre` holds only at the launch, so it does not
  produce this; its `kitRo` (a fact about the kit alone: the read-only data among `walkConsts`)
  reduces the read-only part to `walkConsts`' regions, all among `segRunImageRegions`, which
  `ExecOnceStatics` places at `execute_once`'s call; the shared reads need the kit's inclusion in
  the call's (as `Layout.runOff_of_pre`'s `hkitReads`). -/
  kitSafe : ∀ p, InRegions c.KS.ro p ∨ c.KS.reads p → (d.get? p).isSome ∧ ¬ σ.own p ∧
    ¬ scratchRet (c.virt d) (c.S + segRunFrame) p

/-- **What `Prediction::args`' calls need beyond their registers** (`ArgsPre`'s `table`,
`tableWords`, `consts`, `groupPool`): hashbrown's `RawTable::NEW` and the 16-byte constants, in
place, off the stack, none of them the runtime's. -/
structure ArgsEnv [Host] (c : Ctx) (σ : RtState) (d : DataMem) : Prop where
  table : Area c σ d (addrOf emptyTableLabel) 32
  tableWords : WordAt d (addrOf emptyTableLabel) 8 (addrOf emptyGroupLabel).toNat ∧
    ∀ i < 3, WordAt d (addrOf emptyTableLabel + BitVec.ofNat 64 (8 * (i + 1))) 8 0
  consts : ∀ q ∈ argsConsts, Area c σ d (addrOf q.1) 16 ∧ BytesAt d (addrOf q.1) q.2 ∧
    (addrOf q.1).toNat % 16 = 0
  groupPool : Apart (addrOf emptyGroupLabel) 16 (addrOf seedsPoolLabel) 16

/-! ## The cuts -/

/-- **The loop's pass from `Head` at `s` to its dispatch**: `walk` stopped at `t` (`Stop::First`),
the tests before the dispatch (`prep`) led to the dispatch of `p`, whose stream has `n` entries,
from `v`, and memory holds `v` prepared (`m.reserve(reach)`, `m.g.grow_to(reach)`): `y`. -/
structure Pass [Kraken.Labels] (c : Ctx) (s t : WalkState GPow) (p : Prediction Arg) (n : Nat)
    (y : WalkState GPow) : Prop where
  walk : Walk (execDriver c.plan).toInterp .first s (.ok (true, t))
  prep : prep (execDriver c.plan) c.threads t (.ready p n y)
  cont : Cont c s

/-- The dispatch's bounds and segment count. -/
def Pass.bs (n threads : Nat) : List Nat := bounds n (segmentCount n threads)

/-- **The objects hold `w` while the segments run and merge**: as `WalkMem.ObjsAt`, but the `Mem`
held with the placeholder table (`MemHeld` of `gless`): the `Run` (`RunAt`, its streams' entries
and names, its profile `None`, the `RowSet` at `48`), the `Vec<Lanes>`, the steps `es` (`Held`);
`bl` the objects' blocks; the links' static empty group, if used, off the call's stack and the live
blocks; the counts' and the steps' buffers as the build reads them (`VecsForm`); the `RowSet`'s `Vec`s aligned (`RhAligned`; producers: `RowSet::new`, an earlier `finish`, the serial
walk's `Rows::push`). -/
def ObjsHeld [Host] (c : Ctx) (σ : RtState) (tb : Option GPowHdr) (d : DataMem)
    (w : WalkState GPow) (es : List ProverAsm.Model.Trace.Emit) (bl : List Region) : Prop :=
  ∃ (hm : MemHdrs) (hs : VecHdr) (ent : Nat → BitVec 64 × Nat) (hc : VecHdr) (pcs : Nat)
      (rh : List RowsHdr) (hk : VecHdr),
    WalkMem.MemHeld σ d c.ma hm (gless w.1) tb ∧ RunAt d c.ra hs ent hc pcs w.2.1 ∧
    (∀ i (hi : i < w.2.1.streams.size), c.K.Entries d (ent i) w.2.1.streams[i] ∧
      SegWalk.StreamNameIn c.K.reads d (hs.ptr + BitVec.ofNat 64 (40 * i))) ∧
    WordAt d (c.ra + 240#64) 8 (2 ^ 64 - 1) ∧ RowSetAt d (c.ra + 48#64) rh ∧
    VecHdrAt d c.la hk w.2.2.size ∧
    c.K.Held d (c.ra + 48#64) c.la es w.2.2 (rowSetBlocks rh ++ hk.block lanesBytes) ∧
    bl = hm.blocks (gless w.1) ++ hs.block 40 ++ hc.block 4 ++ rowSetBlocks rh ++
      hk.block lanesBytes ∧
    EmptyGroupOk σ d c.ma
      (((rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame), c.S + segRunFrame + 8) :: σ.live) ++
        objRegions c) ∧ RhAligned rh ∧ WalkMem.VecsForm hc hk

/-- **`frame1`'s buffer**: the byte at `R + 7` is `0` with the block's pointer at `R + 48` (`buf` the
block), or not `0` and there is none. -/
def BufAt [Kraken.Labels] (c : Ctx) (buf : List Region) (d : DataMem) : Prop :=
  ∃ f, WordAt d (c.R + 7#64) 1 f ∧ ((f ≠ 0 ∧ buf = []) ∨
    (f = 0 ∧ ∃ b : Region, buf = [b] ∧ WordAt d (c.R + 48#64) 8 b.1.toNat))

/-- **The headers and pointers the tail frees by**: the taken g-power table's (at `R + 1744`), the
pages' `Vec`'s (`776`), the prediction's cursors', steps' and arguments' (`328`, `360`, `384`), the
outputs' block and count (`24`, `192`), the bounds' block and length (`112`). -/
structure Hdrs where
  hg : GPowHdr
  hp : VecHdr
  hc : VecHdr
  hd : VecHdr
  ha : VecHdr
  ob : BitVec 64
  cap : Nat
  bp : BitVec 64
  nb : Nat

/-- The blocks of the `Vec`s, which the tail frees in this order: the outputs', the pages', the
bounds', the prediction's three. -/
def Hdrs.vecs (h : Hdrs) : List Region :=
  [(h.ob, outBytes * h.cap)] ++ h.hp.block 8 ++ [(h.bp, 8 * h.nb)] ++ h.hc.block 8 ++ h.hd.block 8 ++
    h.ha.block 48

/-- The function's own blocks but the outputs' own, `t` the g-power table taken into the frame. -/
def Hdrs.all (h : Hdrs) (t : GPow) (buf : List Region) : List Region :=
  h.vecs ++ (h.hg.blocks t ++ buf)

/-- **The function's own blocks by name**, from `Launch` to the tail (memory `d`, the dispatch from
`yp`): `own` is the `Vec`s' blocks (`h`), the g-power table's, `frame1`'s buffer `buf` and the blocks
`outs` the outputs own, no block twice; the headers and pointers in the frame. The outputs' own `Vec`'s
words are in the frame from the merge on (`OutsHeld.cap`). -/
structure OwnHeld [Kraken.Labels] (c : Ctx) (yp : WalkState GPow) (own : List Region)
    (outs : Region → Prop) (h : Hdrs) (buf : List Region) (d : DataMem) : Prop where
  table : GPowAt d (c.R + 1744#64) h.hg yp.1.g
  pages : ∃ n, VecHdrAt d (c.R + 776#64) h.hp n
  cursors : ∃ n, VecHdrAt d (c.R + 328#64) h.hc n
  steps : ∃ n, VecHdrAt d (c.R + 360#64) h.hd n
  args : ∃ n, VecHdrAt d (c.R + 384#64) h.ha n
  bounds : WordAt d (c.R + 112#64) 8 h.bp.toNat
  flag : BufAt c buf d
  /-- The `Run`'s counts are as many as the program's instructions (`SegRunPre.countsLen`). -/
  len : WordAt d (c.ra + 40#64) 8 c.plan.prog.size
  mem : ∀ b, b ∈ own ↔ b ∈ h.all yp.1.g buf ∨ outs b
  nodup : (h.all yp.1.g buf).Nodup
  off : ∀ b, outs b → b ∉ h.all yp.1.g buf

/-- **What the merge keeps of the outputs for their drop**, at every cut from part (d) to `finish` or
the failed merge (memory `d`; `L` outputs at `ob`, output `i` owning the blocks `obl i`): the blocks
are the function's (`own`), none the outputs' block, pairwise apart, none holding the kit's data;
the g-power table taken into the frame (`R + 1744`), its blocks the function's and none an output's;
the outputs' `Vec`'s capacity (the frame's word `192`); every block of the function's by name (`held`), for the
tail; the outputs' counts' lengths (`counts`), for `finish`. Producer: part (d), from `Launch.RanKeep` and
`RanCounts`. -/
structure OutsHeld [Kraken.Labels] (c : Ctx) (yp : WalkState GPow) (own : List Region)
    (ob : BitVec 64) (obl : Nat → List Region) (L : Nat) (d : DataMem) : Prop where
  sub : ∀ i < L, obl i ⊆ own
  fresh : ∀ i < L, ∀ x ∈ obl i, x ≠ (ob, outBytes * L)
  apart : Disjoint (outsBlocks obl L)
  kitOff : ∀ i < L, ∀ q, InRegions c.KS.ro q ∨ c.KS.reads q → ¬ InRegions (obl i) q
  table : ∃ hg, GPowAt d (c.R + 1744#64) hg yp.1.g ∧ hg.blocks yp.1.g ⊆ own ∧
    ∀ i < L, ∀ x ∈ obl i, x ∉ hg.blocks yp.1.g
  cap : WordAt d (c.R + 192#64) 8 L
  held : ∃ h buf, OwnHeld c yp own (fun b ↦ ∃ i < L, b ∈ obl i) h buf d ∧ h.ob = ob ∧ h.cap = L
  /-- Every output's counts are as many as the `Run`'s, one per instruction of the program
  (`OwnHeld.len`): `finish`'s count pass reads them by the `Run`'s length. -/
  counts : ∃ m, WordAt d (c.ra + 40#64) 8 m ∧ ∀ i < L, WordAt d (slot ob i + 40#64) 8 m

/-- **The outputs with their walks' rows**, at every cut from part (d) to `finish`: `OutsHeld`, and output `i`'s
`RowSet` holds the rows of segment `i`'s walk (`OutRowsRan`, from the dispatch's state `yp`), which `finish` appends
and the model's rows are read from. Not after `finish`: its fixups change the rows' counts. Producer: part (d), from
the segment worker's `SegRan`. -/
structure OutsRan [Kraken.Labels] (c : Ctx) (yp : WalkState GPow) (p : Prediction Arg) (n : Nat)
    (own : List Region) (ob : BitVec 64) (obl : Nat → List Region) (L : Nat) (d : DataMem) : Prop
    extends OutsHeld c yp own ob obl L d where
  rows : ∀ i < L, OutRowsRan c.plan yp p (Pass.bs n c.threads) i (slot ob i) (obl i) d

/-- **`AtFin` (3625, `.LBB485_567`)**: every output merged (`MergeHead`'s facts at `j = L`):
`mergeAll` of all of `gs` to `some w`, each output `mergedSeg` with its heap and fixups;
the function's blocks by name, the g-power table taken
among them, and the outputs' rows (`OutsRan`); the outputs'
`Vec` (base at `24`, end at `104`, length at `16`, capacity at
`192`); `finish`'s own facts of the outputs (`SegRun.AtCut`, for the same outputs), the bytes `segBytes` that the
fixups read being the outputs' or their blocks'; `finish` next. -/
structure AtFin [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (σ : RtState)
    (tb : Option GPowHdr) (st : MachineState) : Prop where
  base : Base c 3625 σ (bl ++ own) tb st
  pass : ∃ v, Pass c s t p n v ∧ yp = (execDriver c.plan).prepare v (reach p n)
  passE : PassE c p n yp es'
  slots : ∃ it, HeadSlots c it st.data.dmem
  env : RunEnv c σ tb st.data.dmem ∧ ArgsEnv c σ st.data.dmem
  model : ∃ (s' : WalkState GPow) (gs : List SegOut) (w : WalkState GPow) (ob : BitVec 64)
      (obl : Nat → List Region),
    RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)) ∧
    gs.length = segmentCount n c.threads ∧ 0 < gs.length ∧
    mergeAll (segMachine c.plan) p (Pass.bs n c.threads) ((Pass.bs n c.threads).length - 1) 0 s'
      gs = some w ∧
    ObjsHeld c σ tb st.data.dmem w (c.es0 ++ es') bl ∧
    (∀ i (g : SegOut), gs[i]? = some g →
      let g' : SegOut := (g.1, mergedSeg ((mergeMems c.plan p (Pass.bs n c.threads)
        ((Pass.bs n c.threads).length - 1) 0 s' gs).getD i s'.1) g
        (Nat.beq (i + 1) gs.length), g.2.2)
      (∃ x : OutHdrs, OutAt st.data.dmem (slot ob i) x g') ∧
      c.KS.Heap st.data.dmem (slot ob i) (slot ob i + 288#64) (slot ob i + 560#64) g'.1 g'.2.1
        g'.2.2 (obl i) ∧
      ∃ fx fp ctrl tt cp nch addr, SegFixupsAt st.data.dmem (slot ob i) g'.2.1 fp ctrl tt cp nch addr fx) ∧
    (ob, outBytes * gs.length) ∈ own ∧ OutsRan c yp p n own ob obl gs.length st.data.dmem ∧
    WordAt st.data.dmem (c.R + 24#64) 8 ob.toNat ∧
    WordAt st.data.dmem (c.R + 104#64) 8 (ob + BitVec.ofNat 64 (outBytes * gs.length)).toNat ∧
    WordAt st.data.dmem (c.R + 16#64) 8 gs.length ∧
    WordAt st.data.dmem (c.R + 192#64) 8 gs.length ∧
    ∃ it fx segBytes, SegRun.AtCut c.plan yp p (Pass.bs n c.threads) c.R it ob c.ma c.ra gs.length c.threads fx
        segBytes st.data.dmem ∧
      ∀ q, segBytes q → InRange ob (outBytes * gs.length) q ∨ ∃ i < gs.length, InRegions (obl i) q
  ownLive : ∀ b ∈ own, b ∈ σ.live ∧ 0 < b.2
  disj : Disjoint (bl ++ own)
  objs : Disjoint ([(c.R - 8#64, 2456), (c.res, walkResBytes), (c.ma, memBytes), (c.ra, runBytes),
      (c.la, 24)] ++ bl ++ own) ∧ Mapped st.data.dmem (c.R - 8#64) 2456 ∧
    Mapped st.data.dmem c.ma memBytes ∧ Mapped st.data.dmem c.ra runBytes

end

public section

/-- A block of the call's own is live. -/
theorem Sofar.live_of_lv [Kraken.Labels] {c : Ctx} {σ : RtState} {lv : List Region} {tb : Option GPowHdr}
    {d : DataMem} (h : Sofar c σ lv tb d) {b : Region} (hb : b ∈ lv) : b ∈ σ.live :=
  h.swap.named b (List.mem_append_left _ hb)

/-- **`GoOk` from `segments::run`'s precondition**, for the model's state `x` at the dispatch (`Ready.pre`) or at the
entry: this is where `InsMatch` comes from (`SegRunPre.ins`). -/
theorem _root_.ProverX64V3Clmul.Execute.ExecOnce.SegRunPre.goOk [Host] {c : Ctx} {σ : RtState} {x : WalkState GPow}
    {es : List ProverAsm.Model.Trace.Emit} {bl : List Region} {tb : Option GPowHdr} {m : MachineData}
    (h : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads x es bl tb m) : GoOk c x es := by
  obtain ⟨_, _, _, _, _, _, _, hm, -⟩ := h.objs.objs
  exact ⟨h.counts, h.cnts, h.marks, hm.inv, h.streamsLen, h.ins⟩

section

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState} {tb : Option GPowHdr} {st : MachineState}

/-- **The plan's ops are the program's instructions' kinds**, at `AtFin`. -/
theorem AtFin.ins (h : AtFin c s t yp p n es' bl own σ tb st) : InsMatch c.plan c.prog := h.passE.1.ins

/-- **At `AtFin` the program has an instruction**: the plan in place has it (`PlanAt.nonempty`). -/
theorem AtFin.nonempty (h : AtFin c s t yp p n es' bl own σ tb st) : 0 < c.plan.prog.size := by
  obtain ⟨ph, hS, -⟩ := h.env.1.shared
  exact (c.K.shared_plan _ _ _ _ _ hS).nonempty

end

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.SegRunPre.goOk
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.AtFin.nonempty
