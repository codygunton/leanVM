module

public import ProverX64V3Clmul.Execute.ExecOnce.Contract
public import ProverX64V3Clmul.Execute.WalkMem.Callees
public import ProverX64V3Clmul.Execute.SegRun.Contract
public import ProverX64V3Clmul.Execute.SegRun.Outs.Contract
public import ProverX64V3Clmul.Execute.SegRun.Worker.Fixups
public import ProverAsm.Model.Segments.Exec
public import ProverX64V3Clmul.Execute.SegWalk.Kit.Walk

/-!
# `segments::run` by its cuts (x86-64): the interfaces between the lane's parts

`segments::run` (`Execute.SegmentsRun.code`, `segments.rs:192`) is proved part by part. Each part
proves, from the machine at one of the cuts below, that it inevitably reaches one of its exit cuts
or a stop entry (`AtStop`: an allocation failure). The cuts are what the parts share. They are
stated on the machine (pc, RSP, memory), not as a part's symbolic template: each part builds its
own templates and ghosts from them. Directives are the ingested code's (`.LBB485_567` is `3625`).

| cut | directive | from | to |
|---|---|---|---|
| `Head` | 44 (`.LBB485_1`, the `'loops` head) | entry, `Again` | `Ready`, `Again`, `Ret` (a) |
| `Again` | 1589, 4753 (`continue 'loops`) | (a), `Tail` | `Head` (a) |
| `Ready` | 1873 (`.LBB485_256`) | (a) | `Launch` (b) |
| (`Checks k`, internal to (a)) | 1123 (`.LBB485_134`) | (a1), (a2) | (a2) |
| `Launch` | 2006 | (b) | `Ran` (c) |
| `Ran` | 2131 | (c) | `MergeHead 0`, `Fail` (d) |
| `MergeHead c` | 2241 (`.LBB485_319`) | (d), (e) | `MergeHead (c+1)`, `AtCut`, `MergeFail` (e) |
| `MergeFail` | 4345 (`.LBB485_694`) | (e) | `Fail` (`Merge.FailDrop`) |
| `Fail` | 4355 (`.LBB485_696`) | (d), (e) | `Tail` (tails) |
| `AtCut` | 3625 (`.LBB485_567`, `SegRun.AtCut`) | (e) | `Tail` (finish) |
| `Tail` | 4693 (`.LBB485_756`) | finish, `Fail` | `Again`, `Ret` (tails) |
| `Ret` | 4843 (`.LBB485_786`, the epilogue) | (a), tails | the return (assembly) |

Every cut of a call of `segments::run` from the machine `m0` (`Ctx`) holds:

- `RSP = R`, `R = rspOf m0 - 2440`: the six pushed registers at `R + 2392 ...`, the return address
  at `R + 2440` (`Saved`);
- `Sofar`: memory and the runtime went from `m0` and `σ0` as the postcondition allows so far (its
  frame part: the writes, the runtime's memory, the live blocks swapped for `lv`, `TABLE`, the
  hole);
- the model's state, and the continuation from it to the run's `Loops` from `x0`.

The model is `Loops (execDriver plan) (segMachine plan) threads` (`ProverAsm.Model.Segments`) over
`WalkState GPow`.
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
open ProverX64V3Clmul.Execute.SegRun (SegDone SegRan SegRanFix WorkerEnv WorkerEnvAt slot OutAt OutHdrs mergedSeg mergeMems MemAt PredAt ArgsAt
  RunAt outBytes ErrAt ErrIs WalkKit outsBlocks)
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
def W (p : BitVec 64) : Prop := WalkMem.WalkW c.m0 c.bl0 p ∨ c.E.writes c.σ0 c.m0 p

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
or a dispatch writes. -/
def Static0 [Kraken.Labels] (c : Ctx) (q : BitVec 64) : Prop :=
  ¬ c.σ0.own q ∧ (c.m0.dmem.get? q).isSome ∧ ¬ scratchRet c.m0 (c.S + segRunFrame) q ∧
    ¬ WalkMem.WalkW c.m0 c.bl0 q ∧ ¬ c.E.writes c.σ0 c.m0 q

/-- **A dispatch and the read-only regions**, the runtime at `σ`, memory `d`: it writes none of `statRegions`, and the pool's
environment reads none of them but the constant pools. -/
def DispOff [Kraken.Labels] (c : Ctx) (σ : RtState) (d : DataMem) : Prop :=
  (∀ q, InRegions statRegions q → ¬ c.E.writes σ (c.virt d) q) ∧
    ∀ q, InRegions (segRunRoRegions ++ SegWalk.segPoolRegions) q → ¬ c.E.reads σ (c.virt d) q

/-- **So far as the postcondition allows**: from `m0` and `σ0` to memory `d` and the runtime at `σ`,
memory changed only in the runtime's memory, the scratch stack (the frame among it), the writes
`W`, `TABLE`'s memory and unmapped bytes, and stays mapped; the runtime's invariant, its live
blocks apart, its GOT slots; the pool, the runtime's memory and the live blocks as a run leaves them
(`DispatchEnv.Next`), the caller's blocks `bl0` replaced by `lv` (the objects' blocks and the
function's own, each handed out) and the blocks of the `TABLE` built since the entry; `TABLE` gone
from its state to `tb`; the hole left alone. -/
structure Sofar [Kraken.Labels] (c : Ctx) (σ : RtState) (lv : List Region) (tb : Option GPowHdr)
    (d : DataMem) : Prop where
  inv : c.rt.Inv σ d
  apart : LiveApart σ d
  same : SameOutside c.m0.dmem d (fun p ↦ c.σ0.own p ∨ scratch c.m0 (c.S + segRunFrame) p ∨
    c.W p ∨ TableMem tb p ∨ (c.m0.dmem.get? p).isNone)
  kept : Kept c.m0.dmem d
  got : GotSlots σ d
  /-- The pool's environment, the runtime's memory and the live blocks since the entry, the caller's
  blocks `bl0` replaced by the call's `lv` and those of the `TABLE` built since (`tableNew c.tb0 tb`).
  A setup of the pool in between has its new blocks here (`DispatchEnv.Next.live`), in no list of the
  call's. -/
  next : c.E.Next c.threads c.σ0 σ c.m0 (c.virt d) c.bl0 (lv ++ tableNew c.tb0 tb)
  handed : ∀ b ∈ lv, b ∈ c.bl0 ∨
    Handed (c.S + segRunFrame) c.σ0 σ (c.E.Old c.σ0 c.m0 c.bl0) c.m0 (c.virt d) b.1 b.2
  table : ∀ t, DlogTableAt c.σ0 c.m0.dmem t → DlogTableAt σ d tb ∧ TableStep t tb ∧
    ∀ hb, tb = some hb → ∀ b ∈ hb.blocks ProverAsm.Model.Hints.babyTable, 0 < b.2
  /-- `TABLE` stays once built. -/
  tabStep : TableStep c.tb0 tb
  hole : HoleKept c.m0 (c.virt d)
  /-- No live block on the call's stack (`SegRunPre.stackLive`): a block handed out since is off
  it (`Handed`). -/
  stackLive : StackOffLive σ (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame)) (c.S + segRunFrame + 8)
  /-- The runtime's precondition for the call's stack (`SegRunPre.rt`, kept): what a callee's
  `RtPre` at `R - 8` is built from. -/
  rtPre : RtPre c.rt (c.S + segRunFrame) σ (c.virt d)
  /-- The call's own blocks are apart from `TABLE` (`Sofar.not_needs` and `Sofar.not_reads`: they are none
  of the pool's, so the call may free them). -/
  fresh : ∀ b ∈ lv, OffTable tb [b]
  /-- The objects are off the call's stack (an entry fact). -/
  objsOff : ∀ r ∈ objRegions c, Apart r.1 r.2 (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame))
    (c.S + segRunFrame + 8)
  /-- The objects are apart from every live block. -/
  objsLive : ∀ r ∈ objRegions c, ∀ x ∈ σ.live, Apart r.1 r.2 x.1 x.2
  /-- What the pool reads is data memory, neither the runtime's nor on the call's stack: a callee
  keeps it. -/
  reads : ∀ q, c.E.reads σ (c.virt d) q → ¬ σ.own q ∧ ¬ scratchRet c.m0 (c.S + segRunFrame) q ∧
    (d.get? q).isSome
  /-- What the call writes itself (`Wable`) is data memory, not the runtime's, not `TABLE`'s, none
  of the GOT slots, none the pool reads. -/
  wOk : ∀ p, Wable c lv p → ¬ σ.own p ∧ ¬ TableMem tb p ∧ ¬ c.E.reads σ (c.virt d) p ∧ OffGot p ∧
    (d.get? p).isSome
  /-- What the pool reads is not `TABLE`'s: a `TABLE` built since the entry is in blocks handed out,
  which hold none of it. -/
  tabReads : ∀ q, c.E.reads σ (c.virt d) q → ¬ TableMem tb q
  /-- A scratch line that a dispatch may free is apart from `TABLE`. Producer: at the entry
  `SegRunPre.poolOff`. -/
  tabLine : ∀ b, c.E.line σ (c.virt d) b → OffTable tb [b]
  /-- The blocks of the `TABLE` built since the entry come from where new memory comes from
  (`handed` says it for `lv`). -/
  tabSrc : ∀ b ∈ tableNew c.tb0 tb, ∀ i < b.2, c.E.Src c.σ0 c.m0 c.bl0 (b.1 + BitVec.ofNat 64 i)
  /-- The read-only bytes: static at the entry, not `TABLE`'s, with the value they had at the entry.
  Producer: at the entry `SegRunPre` (`writesOff`). -/
  image : ∀ q, RoByte c q → Static0 c q ∧ ¬ TableMem tb q ∧ d.get? q = c.m0.dmem.get? q
  /-- The pool's environment read none of the workers' and `segments::run`'s own read-only regions at the
  entry (an entry fact, `SegRunPre.segRo`, `segPools`); `Sofar.dispOff` has it for every cut. -/
  roReads : ∀ q, InRegions (segRunRoRegions ++ SegWalk.segPoolRegions) q → ¬ c.E.reads c.σ0 c.m0 q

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

/-- **The rows' continuation** (`SegRunPost`'s `LoopsRows`): the steps `es'` pushed since the entry
are the emits of rows `rs`, and the rows of every run with segments from `s` follow `rs` to make
the rows of a run from the entry's `x0`. -/
def ContE [Kraken.Labels] (c : Ctx) (s : WalkState GPow) (es' : List ProverAsm.Model.Trace.Emit) :
    Prop :=
  ∃ rs : List CountRow, es' = rs.map (·.emit) ∧ ∀ y rs'', LoopsRows c.plan c.prog c.threads s y rs'' →
    LoopsRows c.plan c.prog c.threads c.x0 y (rs ++ rs'')

/-- **What the loop keeps of the model's state** `x` with the steps `es`: the counts in range, the
counts the steps', every marked stream long enough for a loop, the g-power table sound, the plan's
streams. `SegRunPre`'s `counts`, `cnts`, `marks`, `streamsLen` and its objects' `MemFullAt.inv`. -/
structure GoOk [Kraken.Labels] (c : Ctx) (x : WalkState GPow) (es : List ProverAsm.Model.Trace.Emit) :
    Prop where
  counts : CountsOk x.1 x.2.1
  cnts : x.1.cnt = ProverAsm.Model.Trace.esCnt es ∧
    x.2.1.bytecodeCount = ProverAsm.Model.Trace.esBc es
  marks : ∀ pc l st, c.plan.lists pc = some l → l.mark = some st →
    ProverAsm.Model.Segments.mayBeLoop (ProverAsm.Model.Segments.streamLen x st) = true
  inv : x.1.g.Inv
  streams : c.plan.streams.size ≤ x.2.1.streams.size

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

/-- **The prediction's arguments fit** `Prediction::args`' `u32` cells at every bound, without
two at one offset (`ArgsPre`'s `nodup`, `fits`). -/
def ArgsFit (p : Prediction Arg) (bs : List Nat) : Prop :=
  (p.args.map (·.1)).Nodup ∧ ∀ b ∈ bs, ∀ a ∈ p.args, (p.start b).fp + a.1 < 2 ^ 32

/-! ## The cuts -/

/-- **`Head` (44, `.LBB485_1`)**: the loop's head, the model at `s` with the steps `es0 ++ es'`:
`segments::run`'s precondition on the entry's machine with the current memory (`virt`), for `s`,
the objects' blocks `bl`, `TABLE` at `tb`, the runtime at `σ`; the frame's words; no block of the
function's own live. -/
structure Head [Host] (c : Ctx) (s : WalkState GPow)
    (es' : List ProverAsm.Model.Trace.Emit) (bl : List Region) (σ : RtState) (tb : Option GPowHdr)
    (st : MachineState) : Prop where
  base : Base c 44 σ bl tb st
  pre : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads s (c.es0 ++ es') bl tb
    (c.virt st.data.dmem)
  slots : ∃ it, HeadSlots c it st.data.dmem
  cont : Cont c s
  contE : ContE c s es'

/-- **`Again` (1589 and 4753)**: `continue 'loops` with `Head`'s facts at `s`, and `frame1`'s
buffer: the byte at `R + 7` is `0` iff the buffer `buf` (its pointer in R12 at 1589, at `R + 48`
at 4753) is a live block of the function's own, the last of `lv`. -/
structure Again [Host] (c : Ctx) (i : Nat) (s : WalkState GPow)
    (es' : List ProverAsm.Model.Trace.Emit) (bl : List Region) (σ : RtState) (tb : Option GPowHdr)
    (st : MachineState) : Prop where
  site : i = 1589 ∨ i = 4753
  head : Head c s es' bl σ tb { st with pc := Host.addrOf (c.k + 44) }
  pc : st.pc = Host.addrOf (c.k + i)
  buf : ∃ f, WordAt st.data.dmem (c.R + 7#64) 1 f ∧
    (f = 0 → ∃ b : Region, b ∈ σ.live ∧ b ∉ bl ∧ 0 < b.2 ∧
      (i = 1589 → reg st.data .r12 = b.1) ∧ (i = 4753 → WordAt st.data.dmem (c.R + 48#64) 8 b.1.toNat))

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

/-- **`Ready` (1873, `.LBB485_256`)**: the dispatch of `p` next (`Pass`), the objects holding
`D.prepare v (reach p n)` (`yp`) with the steps `es0 ++ es'`, owning `bl`; the prediction at
`R + 328` (`PredAt`, its cursors' `Vec`s `hc`, `hd`, its arguments `ArgsAt` at `R + 384`); the
bounds' `Vec<usize>` (pointer at `112`, length at `80`: `bounds n segs`), the segment count at `72`,
`reach` at `256`; the function's own live blocks `own` (the prediction's three `Vec`s, the bounds',
`frame1`'s buffer, and no other: `blocks`); `Head`'s slots and precondition for `yp` (`SegRunPre`). -/
structure Ready [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg)
    (n : Nat) (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (σ : RtState)
    (tb : Option GPowHdr) (st : MachineState) : Prop where
  base : Base c 1873 σ (bl ++ own) tb st
  pass : ∃ v, Pass c s t p n v ∧ yp = (execDriver c.plan).prepare v (reach p n)
  passE : PassE c p n yp es'
  env : RunEnv c σ tb st.data.dmem ∧ ArgsEnv c σ st.data.dmem
  pre : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads yp (c.es0 ++ es') bl tb
    (c.virt st.data.dmem)
  slots : ∃ it, HeadSlots c it st.data.dmem
  pred : ∃ hc hd ha, PredAt st.data.dmem (c.R + 328#64) hc hd p ∧
    ArgsAt st.data.dmem (c.R + 384#64) ha p.args ∧
    hc.block 8 ⊆ own ∧ hd.block 8 ⊆ own ∧ ha.block 48 ⊆ own
  bounds : ∃ bp : BitVec 64,
    WordAt st.data.dmem (c.R + 112#64) 8 bp.toNat ∧
    WordAt st.data.dmem (c.R + 80#64) 8 (segmentCount n c.threads + 1) ∧
    (∀ j < segmentCount n c.threads + 1, WordAt st.data.dmem (bp + BitVec.ofNat 64 (8 * j)) 8
      ((Pass.bs n c.threads).getD j 0)) ∧
    (bp, 8 * (segmentCount n c.threads + 1)) ∈ own ∧ reg st.data .rbx = bp
  segs : WordAt st.data.dmem (c.R + 72#64) 8 (segmentCount n c.threads)
  reach : WordAt st.data.dmem (c.R + 256#64) 8 (reach p n)
  ownLive : ∀ b ∈ own, b ∈ σ.live ∧ 0 < b.2
  ownApart : Disjoint (bl ++ own)
  /-- `own` exactly: the prediction's three `Vec`s, the bounds' and `frame1`'s buffer `fb`, a block
  exactly when the flag at `R + 7` is `0`, its pointer at `R + 48`. (`predict` takes `at1` by value and
  frees its cursors.) -/
  blocks : ∃ (hc hd ha : VecHdr) (bp : BitVec 64) (fb : List Region),
    PredAt st.data.dmem (c.R + 328#64) hc hd p ∧ ArgsAt st.data.dmem (c.R + 384#64) ha p.args ∧
    WordAt st.data.dmem (c.R + 112#64) 8 bp.toNat ∧
    own.Perm (hc.block 8 ++ hd.block 8 ++ ha.block 48 ++ fb ++
      [(bp, 8 * (segmentCount n c.threads + 1))]) ∧
    ∃ f, WordAt st.data.dmem (c.R + 7#64) 1 f ∧
      (f = 0 → ∃ b : Region, fb = [b] ∧ WordAt st.data.dmem (c.R + 48#64) 8 b.1.toNat) ∧
      (f ≠ 0 → fb = [])

/-- **The segment worker's environment at `Launch`** (the job's closure, directives 1960-2005): the
closure at `R + 448` points to `R + 1704`, which holds `R + 704` (the outputs' pointer `ob`) and
`R + 1024`, the captures: the bounds' pointer `bp` and length (`80`), the prediction at `R + 328`, the
pages' `Vec` at `R + 776`, `par_lo` at `R + 768`, the g-power table at `R + 1744`, the `Run` (`120`),
its counts at `Run + 24` (`1000`), the plan (`440`). -/
def launchEnv [Kraken.Labels] (c : Ctx) (ob bp : BitVec 64) : WorkerEnv where
  env := c.R + 448#64
  mc := c.R + 1704#64
  op := c.R + 704#64
  base := ob
  dc := c.R + 1024#64
  bp := bp
  pr := c.R + 328#64
  pv := c.R + 776#64
  plo := c.R + 768#64
  ga := c.R + 1744#64
  sv := c.ra
  cv := c.ra + 24#64
  pl := c.pl

/-- **`Launch` (2006)**: `Ready`'s facts but the frame's dispatch words, after `par_lo`, the pages'
pointers (`m.page_ptrs()`, a `Vec<SendPtr<Cell>>` at `776` (capacity) and `784` (pointer), `pg`'s
pages), the g-power table taken (its 648 bytes at `R + 1744`, `GPow::new(0)` in the `Mem`), the
outputs' `Vec<Option<Out>>` (`segs` slots of `outBytes` at `ob`), the job's closure environment
(`R + 1704`, `R + 1712`, `448`). The `Mem` at `ma` holds `yp`'s but its table (`MemAt`). The
callees' environment as at `Ready` (`env`; `segments::run`'s precondition no longer holds for `yp`:
the `Mem` holds `GPow::new(0)`); the job's closure the segment worker's environment (`launchEnv`, `WorkerEnvAt`) over the outputs at `ob`
and the bounds at `bp`, both the function's own. -/
structure Launch [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg)
    (n : Nat) (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (σ : RtState)
    (tb : Option GPowHdr) (st : MachineState) : Prop where
  base : Base c 2006 σ (bl ++ own) tb st
  pass : ∃ v, Pass c s t p n v ∧ yp = (execDriver c.plan).prepare v (reach p n)
  passE : PassE c p n yp es'
  slots : ∃ it, HeadSlots c it st.data.dmem
  pred : ∃ hc hd ha, PredAt st.data.dmem (c.R + 328#64) hc hd p ∧
    ArgsAt st.data.dmem (c.R + 384#64) ha p.args
  mem : ∃ h pg ctrl tt, MemAt st.data.dmem c.ma h pg ctrl tt yp.1 ∧
    WordAt st.data.dmem (c.R + 776#64) 8 yp.1.pages ∧
    ∃ pp : BitVec 64, WordAt st.data.dmem (c.R + 784#64) 8 pp.toNat ∧
      ∀ i < yp.1.pages, WordAt st.data.dmem (pp + BitVec.ofNat 64 (8 * i)) 8 (pg i).toNat
  table : ∃ hg, GPowAt st.data.dmem (c.R + 1744#64) hg yp.1.g
  outs : ∃ ob : BitVec 64, Mapped st.data.dmem ob (outBytes * segmentCount n c.threads) ∧
    (ob, outBytes * segmentCount n c.threads) ∈ own
  segs : WordAt st.data.dmem (c.R + 72#64) 8 (segmentCount n c.threads)
  ownLive : ∀ b ∈ own, b ∈ σ.live ∧ 0 < b.2
  ownApart : Disjoint (bl ++ own)
  env : RunEnv c σ tb st.data.dmem ∧ ArgsEnv c σ st.data.dmem
  wenv : ∃ ob bp : BitVec 64,
    WorkerEnvAt st.data.dmem (launchEnv c ob bp) (segmentCount n c.threads + 1) ∧
    (ob, outBytes * segmentCount n c.threads) ∈ own ∧ (bp, 8 * (segmentCount n c.threads + 1)) ∈ own ∧
    ∀ j < segmentCount n c.threads + 1, WordAt st.data.dmem (bp + BitVec.ofNat 64 (8 * j)) 8
      ((Pass.bs n c.threads).getD j 0)
  /-- The run's streams' names on the call's shared reads, for the streams' `Vec` `hs` at the `Run`:
  what `WorkerPre.names` asks (`Launch.launch_names`). Producer: part (b), from `Ready.pre.objs`
  (`WalkMem.ObjsAt.names`), the `Run` and its streams' block kept to here. -/
  names : ∀ (hs : VecHdr) (len : Nat), VecHdrAt st.data.dmem c.ra hs len →
    ∀ i < yp.2.1.streams.size,
      SegWalk.StreamNameIn c.K.reads st.data.dmem (hs.ptr + BitVec.ofNat 64 (40 * i))
  /-- `TABLE` and its blocks apart from `walk::<Segment>`'s jump tables, for `WorkerPre.jt`
  (`Launch.launch_workerJt`). A fact about `tb` alone, so it is `Ready`'s: producer part (b), by
  `Launch.segJtTable_of_pre` from `Ready.pre`. -/
  segJtTable : OffTable tb SegRun.segJtRegions

/-- **`Ran` (2131)**: the segments ran: output `j` of the `segs` at `ob` (the function's own) holds
segment `j`'s result (`SegRan`, from `yp` with the pages `pg`), owning the blocks `obl j` (the
function's own), and its fixups (`SegRanFix`, read in its slot and blocks); the outputs and their
blocks ending below `2 ^ 64` (live blocks, `LiveMapped`: no byte the merge's fixups read is the last
address); the pool's environment back (`Sofar.pool`). -/
structure Ran [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg)
    (n : Nat) (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (σ : RtState)
    (tb : Option GPowHdr) (st : MachineState) : Prop where
  base : Base c 2131 σ (bl ++ own) tb st
  pass : ∃ v, Pass c s t p n v ∧ yp = (execDriver c.plan).prepare v (reach p n)
  passE : PassE c p n yp es'
  slots : ∃ it, HeadSlots c it st.data.dmem
  ran : ∃ (ob : BitVec 64) (pg : Nat → BitVec 64) (obl : Nat → List Region),
    (ob, outBytes * segmentCount n c.threads) ∈ own ∧ (∀ j < segmentCount n c.threads, obl j ⊆ own) ∧
    ob.toNat + outBytes * segmentCount n c.threads < 2 ^ 64 ∧
    (∀ j < segmentCount n c.threads, ∀ b ∈ obl j, b.1.toNat + b.2 < 2 ^ 64) ∧
    ∀ j < segmentCount n c.threads,
      SegRan c.KS c.plan yp p (Pass.bs n c.threads) j ob pg (obl j) st.data.dmem ∧
        SegRanFix c.plan yp p (Pass.bs n c.threads) j ob (obl j) st.data.dmem
  ownLive : ∀ b ∈ own, b ∈ σ.live ∧ 0 < b.2

/-- **The merge's facts the model does not give** (rule 38, kind (b), discharged from
`Model/Segments/CountBound` and `MAX_STEPS`): each output's `used` fits a `u32` index, its
overlay's counts plus the deltas and its `counts` fit a `u32`, the step counts fit a `u64`. -/
def Fits (m : Mem GPow) (r : Run) (gs : List SegOut) : Prop :=
  ∀ g ∈ gs, g.2.1.used ≤ 2 ^ 32 ∧ g.2.1.counts < 2 ^ 32 ∧ r.steps + g.1.steps < 2 ^ 64 ∧
    ∀ x o, g.2.1.overlay x = some o →
      o.cell.count + ((ProverAsm.Model.Segments.memCell m x).count - o.init) < 2 ^ 32

/-- **The predicted starts the merge computes fit its words** (`pred.start(b)`, in `u32` for the
frame and `next_free`; the cursors are modulo `2 ^ 64`): discharged from `qualifies`
(`reach < MAX_CELLS`) and `Reserved`. -/
def StartsFit (p : Prediction Arg) (bs : List Nat) : Prop :=
  ∀ b ∈ bs, (p.start b).fp < 2 ^ 32 ∧ (p.start b).nextFree < 2 ^ 32

/-- **The objects hold `w` while the segments run and merge**: as `WalkMem.ObjsAt`, but the `Mem`
held with the placeholder table (`MemHeld` of `gless`): the `Run` (`RunAt`, its streams' entries
and names, its profile `None`, the `RowSet` at `48`), the `Vec<Lanes>`, the steps `es` (`Held`);
`bl` the objects' blocks; the links' static empty group, if used, off the call's stack and the live
blocks. -/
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
        objRegions c)

/-- **An allocated table's block** whose buckets are `size` bytes, `mask + 1` of them (a power of two,
`size (mask + 1)` a multiple of 16): the buckets below the control bytes `ctrl`, the control bytes
and the trailing group. The seeds' `Args.cellTableBlock` (`size = 40`), the overlay's
`HashTable.block 48`'s. -/
def tabBlk (size : Nat) (ctrl : BitVec 64) (mask : Nat) : Region :=
  (ctrl - BitVec.ofNat 64 (size * (mask + 1)), size * (mask + 1) + mask + 1 + 16)

/-- **Output `j`'s table at its byte `o`** (control bytes at `o`, mask at `o + 8`; buckets of `size`
bytes), if allocated, **has a block that is not the outputs' block** (memory `d`; the outputs' base
and count at the frame's words `24` and `16`). -/
def TabOff [Kraken.Labels] (c : Ctx) (j o size : Nat) (d : DataMem) : Prop :=
  ∀ (ob : BitVec 64) (L : Nat) (ctrl : BitVec 64) (mask : Nat), WordAt d (c.R + 24#64) 8 ob.toNat →
    WordAt d (c.R + 16#64) 8 L → WordAt d (slot ob j + BitVec.ofNat 64 o) 8 ctrl.toNat →
    WordAt d (slot ob j + BitVec.ofNat 64 (o + 8)) 8 mask → mask ≠ 0 →
    tabBlk size ctrl mask ≠ (ob, outBytes * L)

/-- **Output `j`'s streams' block and its seeds' and overlay's tables' blocks are not the outputs'
block** (memory `d`; the outputs' base and count at the frame's words `24` and `16`, the streams'
`Vec` at output `j`'s slot, the tables at its bytes `376` and `408`), as `MergeHead.pred`'s last
conjunct for the prediction's blocks: the window of the merge's copy of the streams' cursors
(`Merge.StrWin`) and those of its scans of the two tables (`Merge.HeadB.winTab`) need it. All are
blocks of output `j`'s `KS.Heap`, so one freshness fact of the outputs gives the three. -/
def StreamsOff [Kraken.Labels] (c : Ctx) (j : Nat) (d : DataMem) : Prop :=
  (∀ (ob : BitVec 64) (L : Nat) (hs : VecHdr) (len : Nat), WordAt d (c.R + 24#64) 8 ob.toNat →
    WordAt d (c.R + 16#64) 8 L → VecHdrAt d (slot ob j) hs len →
    ∀ x ∈ hs.block 40, x ≠ (ob, outBytes * L)) ∧
  TabOff c j 376 40 d ∧ TabOff c j 408 48 d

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

/-- The headers and pointers in memory `d`, the table `t`. -/
structure Hdrs.At [Kraken.Labels] (h : Hdrs) (c : Ctx) (t : GPow) (d : DataMem) : Prop where
  table : GPowAt d (c.R + 1744#64) h.hg t
  pages : ∃ n, VecHdrAt d (c.R + 776#64) h.hp n
  cursors : ∃ n, VecHdrAt d (c.R + 328#64) h.hc n
  steps : ∃ n, VecHdrAt d (c.R + 360#64) h.hd n
  args : ∃ n, VecHdrAt d (c.R + 384#64) h.ha n
  cap : WordAt d (c.R + 192#64) 8 h.cap ∧ h.cap ≠ 0
  outs : WordAt d (c.R + 24#64) 8 h.ob.toNat
  bounds : WordAt d (c.R + 112#64) 8 h.bp.toNat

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

/-- **The counts' lengths where the segments ran** (memory `d`, `L` outputs at `ob`): each output that is not
`None` has as many counts as the `Run`. Producer: the segment worker (`SegRan`), through part (c). -/
def RanCounts [Kraken.Labels] (c : Ctx) (ob : BitVec 64) (L : Nat) (d : DataMem) : Prop :=
  ∃ m, WordAt d (c.ra + 40#64) 8 m ∧
    ∀ i < L, ¬ WordAt d (slot ob i) 8 (2 ^ 64 - 1) → WordAt d (slot ob i + 40#64) 8 m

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

/-- **`MergeHead j` (2241, `.LBB485_319`)**: the merge of output `j` next. The segments ran
(`RunSegs` to `some (s', gs)`, `L` of them) and the first `j` merged (`mergeAll` of `gs.take j` to
`some w`); the `Mem` at `ma` holds `w`'s with the placeholder table (`MemHeld` of `gless`), the
`Run` at `ra` holds `w`'s; outputs below `j` are merged (`mergedSeg`), the rest as they ran, each
owning its blocks `obl i` (`KS.Heap`) and holding its fixups (`SegFixupsAt`, of the overlay of its
`OutAt`); the merge's frame words (`24` the outputs' base, `104` their end, `16`, `72`, `424` `L`,
`240` `j`, `176` output `j`; the prediction at `328`, its copies at `480`, `256`, `224`, `312`,
`952`, `248`, `896`, `696`, `700`, `692`; the bounds at `112`, `80`); the callees' environment
(`RunEnv`, `ArgsEnv`). What each output's fixups read (`SegFixupsReads`) is its slot's bytes or its
blocks `obl i` (an empty overlay's static group is not read: its segment has no fixup): produced
where `SegFixupsAt` is first established (`SegRanFix`, from the segment worker's postcondition;
ProofSegC's part (c)) and carried with `SegFixupsAt`. The prediction's cursors' and steps' blocks
are not the outputs' block (at the frame's words `24`, `16`; `pred`'s last conjunct): an internal
fact of the cuts, produced by part (d) (`Ran` to `MergeHead 0`) and part (e) (`MergeHead (j+1)`),
for the merge's windows over them (`Merge.LoopA`). Output `j`'s streams' block and its seeds' and
overlay's tables' blocks are not the outputs' block (`strOff`, `StreamsOff`): the same kind of fact,
with the same producers, for the windows over them (`Merge.LoopB`, `Merge.SeedsWin`). -/
structure MergeHead [Host] (c : Ctx) (s t yp : WalkState GPow)
    (p : Prediction Arg) (n : Nat) (j : Nat) (es' : List ProverAsm.Model.Trace.Emit)
    (bl own : List Region) (σ : RtState) (tb : Option GPowHdr) (st : MachineState) : Prop where
  base : Base c 2241 σ (bl ++ own) tb st
  pass : ∃ v, Pass c s t p n v ∧ yp = (execDriver c.plan).prepare v (reach p n)
  passE : PassE c p n yp es'
  slots : ∃ it, HeadSlots c it st.data.dmem
  env : RunEnv c σ tb st.data.dmem ∧ ArgsEnv c σ st.data.dmem
  fit : StartsFit p (Pass.bs n c.threads) ∧ ArgsFit p (Pass.bs n c.threads)
  pred : ∃ hc hd ha, PredAt st.data.dmem (c.R + 328#64) hc hd p ∧
    ArgsAt st.data.dmem (c.R + 384#64) ha p.args ∧
    hc.block 8 ⊆ own ∧ hd.block 8 ⊆ own ∧ ha.block 48 ⊆ own ∧
    WordAt st.data.dmem (c.R + 480#64) 8 hc.ptr.toNat ∧ WordAt st.data.dmem (c.R + 256#64) 8 hd.ptr.toNat ∧
    ∀ (ob : BitVec 64) (L : Nat), WordAt st.data.dmem (c.R + 24#64) 8 ob.toNat →
      WordAt st.data.dmem (c.R + 16#64) 8 L → ∀ x ∈ hc.block 8 ++ hd.block 8, x ≠ (ob, outBytes * L)
  setup : let nn := min p.at2.cursors.length p.dcur.length
    nn < 2 ^ 60 ∧ WordAt st.data.dmem (c.R + 224#64) 8 nn ∧
    WordAt st.data.dmem (c.R + 312#64) 8 (8 * nn) ∧
    WordAt st.data.dmem (c.R + 952#64) 8 (nn &&& 1152921504606846968) ∧
    WordAt st.data.dmem (c.R + 248#64) 8 ((8 * nn) &&& 9223372036854775744) ∧
    WordAt st.data.dmem (c.R + 896#64) 4 p.at2.fp ∧ WordAt st.data.dmem (c.R + 696#64) 4 p.at2.nextFree ∧
    WordAt st.data.dmem (c.R + 700#64) 4 p.stride ∧ WordAt st.data.dmem (c.R + 692#64) 4 p.dnf
  bounds : ∃ bp : BitVec 64,
    WordAt st.data.dmem (c.R + 112#64) 8 bp.toNat ∧
    WordAt st.data.dmem (c.R + 80#64) 8 (segmentCount n c.threads + 1) ∧
    (∀ i < segmentCount n c.threads + 1, WordAt st.data.dmem (bp + BitVec.ofNat 64 (8 * i)) 8
      ((Pass.bs n c.threads).getD i 0)) ∧
    (bp, 8 * (segmentCount n c.threads + 1)) ∈ own ∧
    WordAt st.data.dmem (c.R + 424#64) 8 (segmentCount n c.threads) ∧
    WordAt st.data.dmem (c.R + 72#64) 8 (segmentCount n c.threads)
  model : ∃ (s' : WalkState GPow) (gs : List SegOut) (w : WalkState GPow) (ob : BitVec 64)
      (obl : Nat → List Region),
    RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)) ∧
    gs.length = segmentCount n c.threads ∧ j < gs.length ∧
    mergeAll (segMachine c.plan) p (Pass.bs n c.threads) ((Pass.bs n c.threads).length - 1) 0 s'
      (gs.take j) = some w ∧
    Fits w.1 w.2.1 (gs.drop j) ∧
    ObjsHeld c σ tb st.data.dmem w (c.es0 ++ es') bl ∧
    (∀ i (g : SegOut), gs[i]? = some g →
      let g' : SegOut := if i < j then (g.1, mergedSeg ((mergeMems c.plan p (Pass.bs n c.threads)
        ((Pass.bs n c.threads).length - 1) 0 s' gs).getD i s'.1) g
        (Nat.beq (i + 1) gs.length), g.2.2) else g
      (∃ x : OutHdrs, OutAt st.data.dmem (slot ob i) x g' ∧ x.seg.seedCtrl.toNat % 16 = 0 ∧
        x.seg.overCtrl.toNat % 16 = 0 ∧ (j ≤ i → x.seg.linkCtrl.toNat % 16 = 0)) ∧
      c.KS.Heap st.data.dmem (slot ob i) (slot ob i + 288#64) (slot ob i + 560#64) g'.1 g'.2.1
        g'.2.2 (obl i) ∧
      ∃ fx fp ctrl tt cp nch addr, SegFixupsAt st.data.dmem (slot ob i) g'.2.1 fp ctrl tt cp nch addr fx ∧
        ∀ q, SegFixupsReads (slot ob i) fp ctrl g'.2.1.fixups.size tt.mask cp nch q →
          InRange (slot ob i) outBytes q ∨ InRegions (obl i) q) ∧
    (ob, outBytes * gs.length) ∈ own ∧ OutsRan c yp p n own ob obl gs.length st.data.dmem ∧
    WordAt st.data.dmem (c.R + 24#64) 8 ob.toNat ∧
    WordAt st.data.dmem (c.R + 104#64) 8 (ob + BitVec.ofNat 64 (outBytes * gs.length)).toNat ∧
    WordAt st.data.dmem (c.R + 16#64) 8 gs.length ∧
    WordAt st.data.dmem (c.R + 240#64) 8 j ∧
    WordAt st.data.dmem (c.R + 176#64) 8 (slot ob j).toNat
  ownLive : ∀ b ∈ own, b ∈ σ.live ∧ 0 < b.2
  disj : Disjoint (bl ++ own)
  /-- The frame (with the return address) and the caller's objects, apart from each other and
  from every block of `bl` and `own`, mapped. -/
  objs : Disjoint ([(c.R - 8#64, 2456), (c.res, walkResBytes), (c.ma, memBytes), (c.ra, runBytes),
      (c.la, 24)] ++ bl ++ own) ∧ Mapped st.data.dmem (c.R - 8#64) 2456 ∧
    Mapped st.data.dmem c.ma memBytes ∧ Mapped st.data.dmem c.ra runBytes
  /-- Output `j`'s streams' block is not the outputs' block: produced by part (d) (`Ran` to
  `MergeHead 0`) and part (e) (`MergeHead (j+1)`). -/
  strOff : StreamsOff c j st.data.dmem

/-- **`AtFin` (3625, `.LBB485_567`)**: every output merged (`MergeHead`'s facts at `j = L`):
`mergeAll` of all of `gs` to `some w`, each output `mergedSeg` with its heap and fixups
(`SegRun.AtCut`, `finish`'s cut facts, beside); the function's blocks by name, the g-power table taken
among them, and the outputs' rows (`OutsRan`); the outputs'
`Vec` (base at `24`, end at `104`, length at `16`, capacity at
`192`); `finish` next. -/
structure AtFin [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (σ : RtState)
    (tb : Option GPowHdr) (st : MachineState) : Prop where
  base : Base c 3625 σ (bl ++ own) tb st
  pass : ∃ v, Pass c s t p n v ∧ yp = (execDriver c.plan).prepare v (reach p n)
  passE : PassE c p n yp es'
  slots : ∃ it, HeadSlots c it st.data.dmem
  env : RunEnv c σ tb st.data.dmem ∧ ArgsEnv c σ st.data.dmem
  /-- `finish`'s cut facts; the bytes `segBytes` the fixups read are the function's. -/
  cut : ∃ it base L fx segBytes, SegRun.AtCut c.plan yp p (Pass.bs n c.threads) c.R it base c.ma
    c.ra L c.threads fx segBytes st.data.dmem ∧ ∀ q, segBytes q → InRegions own q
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
    WordAt st.data.dmem (c.R + 192#64) 8 gs.length
  ownLive : ∀ b ∈ own, b ∈ σ.live ∧ 0 < b.2
  disj : Disjoint (bl ++ own)
  objs : Disjoint ([(c.R - 8#64, 2456), (c.res, walkResBytes), (c.ma, memBytes), (c.ra, runBytes),
      (c.la, 24)] ++ bl ++ own) ∧ Mapped st.data.dmem (c.R - 8#64) 2456 ∧
    Mapped st.data.dmem c.ma memBytes ∧ Mapped st.data.dmem c.ra runBytes

/-- **The dispatch failed** (`Dispatch … none`): a segment's walk did not stop where it should
(`RunSegs` to `none`), or a merge's check failed (`mergeAll` to `none`). -/
def Failed [Kraken.Labels] (c : Ctx) (p : Prediction Arg) (n : Nat) (yp : WalkState GPow) : Prop :=
  RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp none ∨
    ∃ s' gs, RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)) ∧
      mergeAll (segMachine c.plan) p (Pass.bs n c.threads) ((Pass.bs n c.threads).length - 1) 0 s' gs = none

/-- **`Fail` (4355, `.LBB485_696`)**: the dispatch failed (`Failed`); the objects hold some state, which
the caller drops; the outputs are dropped, their blocks no longer in `own`, which is the blocks the tail
puts back or frees (`OwnHeld`), the outputs' `Vec` (`192`, `24`) among them. -/
structure Fail [Host] (c : Ctx) (s t yp : WalkState GPow)
    (p : Prediction Arg) (n : Nat) (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region)
    (σ : RtState) (tb : Option GPowHdr) (st : MachineState) : Prop where
  base : Base c 4355 σ (bl ++ own) tb st
  pass : ∃ v, Pass c s t p n v ∧ yp = (execDriver c.plan).prepare v (reach p n)
  passE : PassE c p n yp es'
  slots : ∃ it, HeadSlots c it st.data.dmem
  failed : Failed c p n yp
  env : RunEnv c σ tb st.data.dmem
  objs : ∃ w es'', ObjsHeld c σ tb st.data.dmem w (c.es0 ++ es'') bl
  ownLive : ∀ b ∈ own, b ∈ σ.live ∧ 0 < b.2
  disj : Disjoint (bl ++ own)
  held : ∃ h buf, OwnHeld c yp own (fun _ ↦ False) h buf st.data.dmem ∧
    WordAt st.data.dmem (c.R + 24#64) 8 h.ob.toNat ∧
    WordAt st.data.dmem (c.R + 192#64) 8 h.cap ∧ h.cap = segmentCount n c.threads

/-- **`Tail` (4693, `.LBB485_756`)**: the dispatch is over, merged (EBP `1`, the objects holding
the merged and finished state `w` with the placeholder table (`ObjsHeld`), the real one at
`R + 1744` (`table`), with the segments' steps `es''` appended, `Again` next) or not
(EBP `0`, `Ret` with `Ok(false)` next). -/
structure Tail [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg)
    (n : Nat) (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (σ : RtState)
    (tb : Option GPowHdr) (st : MachineState) : Prop where
  base : Base c 4693 σ (bl ++ own) tb st
  pass : ∃ v, Pass c s t p n v ∧ yp = (execDriver c.plan).prepare v (reach p n)
  passE : PassE c p n yp es'
  slots : ∃ it, HeadSlots c it st.data.dmem
  out : (reg st.data .rbp = 0 ∧ Failed c p n yp) ∨
    (reg st.data .rbp = 1 ∧ ∃ w es'', ProverAsm.Model.Segments.Dispatch (segMachine c.plan) p
      (Pass.bs n c.threads) yp (some w) ∧ ObjsHeld c σ tb st.data.dmem w
        (c.es0 ++ es' ++ es'') bl ∧
      ∃ s' gs rows, RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)) ∧
        SegsCountRows c.plan c.prog p (Pass.bs n c.threads) (segmentCount n c.threads) 0 yp s'
          (fun _ ↦ 0) rows ∧ es'' = rows.map (·.emit))
  table : ∃ hg, GPowAt st.data.dmem (c.R + 1744#64) hg yp.1.g
  /-- The outputs' `Vec`'s capacity (at `192`) and buffer (at `24`), which the tail frees. -/
  outs : ∃ (cap : Nat) (ob : BitVec 64), WordAt st.data.dmem (c.R + 192#64) 8 cap ∧
    WordAt st.data.dmem (c.R + 24#64) 8 ob.toNat ∧ (cap ≠ 0 → (ob, outBytes * cap) ∈ own)
  ownLive : ∀ b ∈ own, b ∈ σ.live ∧ 0 < b.2

/-- **`Ret` (4843, `.LBB485_786`)**: the epilogue next; the result written for the model's end `r`
from the entry, as `ExecOnce.SegRunPost`'s cases say; no block of the function's own live; the blocks
returned pairwise apart (`apart`, from the cuts' `ownApart` and, for an error's, `Ends.ErrAt.nodup`
with `Ends.disjoint_of_live`). -/
structure Ret [Host] (c : Ctx) (σ : RtState) (bl eb : List Region)
    (tb : Option GPowHdr) (st : MachineState) : Prop where
  base : Base c 4843 σ (bl ++ eb) tb st
  apart : Disjoint (bl ++ eb)
  run : ∃ r, c.Run' c.x0 r ∧
    match r with
    | .ok (some y) => eb = [] ∧ (∃ rows, LoopsRows c.plan c.prog c.threads c.x0 y rows ∧
        WalkMem.ObjsAt c.K st.data.dmem c.ma c.ra c.la y (c.es0 ++ rows.map (·.emit)) bl) ∧
        WordAt st.data.dmem c.res 8 (2 ^ 64 - 1) ∧ WordAt st.data.dmem (c.res + 8#64) 1 1 ∧
        WordAt st.data.dmem (c.ra + 40#64) 8 c.plan.prog.size
    | .ok none => eb = [] ∧ (∃ y es', WalkMem.ObjsAt c.K st.data.dmem c.ma c.ra c.la y (c.es0 ++ es') bl) ∧
        WordAt st.data.dmem c.res 8 (2 ^ 64 - 1) ∧ WordAt st.data.dmem (c.res + 8#64) 1 0
    | .error e => ErrAt st.data.dmem c.res eb ∧ ErrIs st.data.dmem c.res e ∧
        WalkMem.RunTaken st.data.dmem c.ra ∧
        ∃ (hm : MemHdrs) (y : Mem GPow) (hk : VecHdr) (n : Nat),
          WalkMem.MemFullAt st.data.dmem c.ma hm y ∧ VecHdrAt st.data.dmem c.la hk n ∧
          bl = hm.blocks y ++ hk.block lanesBytes

end

public section

/-- **`SegRunPost`'s `Disjoint` at the return** (`Ret`): the objects' blocks, the error's and those
of the `TABLE` built since the entry are pairwise apart. `ht` is `SegRunPre.table`'s first half. -/
theorem Ret.disjoint [Host] {c : Ctx} {σ : RtState} {bl eb : List Region} {tb : Option GPowHdr}
    {st : MachineState} (h : Ret c σ bl eb tb st) (ht : DlogTableAt c.σ0 c.m0.dmem c.tb0) :
    ProverAsm.Statement.TranscriptTier.Disjoint (bl ++ eb ++ tableNew c.tb0 tb) := by
  have hT := (h.base.sofar.table _ ht).1
  have hf := h.base.sofar.fresh
  have hnew : ProverAsm.Statement.TranscriptTier.Disjoint (tableNew c.tb0 tb) := by
    rcases h0 : c.tb0 with _ | y <;> rcases tb with _ | x
    · exact ⟨fun _ hr ↦ absurd hr List.not_mem_nil, List.Pairwise.nil⟩
    · have hd := hT.2.2.2.2.2.2.2.2.1
      exact ⟨fun r hr ↦ hd.1 r (List.mem_cons_of_mem _ hr), (List.pairwise_cons.mp hd.2).2⟩
    · exact ⟨fun _ hr ↦ absurd hr List.not_mem_nil, List.Pairwise.nil⟩
    · exact ⟨fun _ hr ↦ absurd hr List.not_mem_nil, List.Pairwise.nil⟩
  refine ⟨fun r hr ↦ (List.mem_append.1 hr).elim (h.apart.1 r) (hnew.1 r),
    List.pairwise_append.2 ⟨h.apart.2, hnew.2, fun a ha b hb ↦ ?_⟩⟩
  obtain ⟨-, x, hx, hbx⟩ := ProverX64V3Clmul.Execute.SegWalk.mem_tableNew hb
  exact (hf a ha a (List.mem_singleton_self _)).2 x hx b hbx

end

end ProverX64V3Clmul.Execute.SegRun.Top

namespace ProverX64V3Clmul.Execute.SegRun.Top

open ProverAsm.Model.Segments (LoopsRows SegsCountRows RunSegs segMachine bounds segmentCount
  Prediction Arg SegOut)
open ProverAsm.Model.Trace (CountRow)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)

public section

variable [Kraken.Labels] {c : Ctx}

/-- At the entry, no row pushed. -/
theorem ContE.entry (c : Ctx) : ContE c c.x0 [] := ⟨[], rfl, fun _ _ h ↦ h⟩

/-- **After a merged dispatch**, whose segments' rows made serial are `rows`: the rows'
continuation from the merged state. -/
theorem PassE.contE {p : Prediction Arg} {n : Nat} {yp w s' : WalkState GPow} {gs : List SegOut}
    {es' : List ProverAsm.Model.Trace.Emit} {rows : List CountRow} (h : PassE c p n yp es')
    (hd : ProverAsm.Model.Segments.Dispatch (segMachine c.plan) p
      (bounds n (segmentCount n c.threads)) yp (some w))
    (hs : RunSegs (segMachine c.plan) p (bounds n (segmentCount n c.threads)) 0 yp (some (s', gs)))
    (hr : SegsCountRows c.plan c.prog p (bounds n (segmentCount n c.threads))
      (segmentCount n c.threads) 0 yp s' (fun _ ↦ 0) rows) :
    ContE c w (es' ++ rows.map (·.emit)) := by
  obtain ⟨-, rs, he, hk⟩ := h
  exact ⟨rs ++ rows, by rw [he, List.map_append], fun y rs'' h' ↦ hk w y s' gs rows rs'' hd hs hr h'⟩

/-- **The run's rows** at its end `y`, from the rows' continuation at `s` and a run with segments
from `s`. -/
theorem ContE.run {s y : WalkState GPow} {es' : List ProverAsm.Model.Trace.Emit}
    {rs'' : List CountRow} (h : ContE c s es') (he : LoopsRows c.plan c.prog c.threads s y rs'') :
    ∃ rows, LoopsRows c.plan c.prog c.threads c.x0 y rows ∧
      es' ++ rs''.map (·.emit) = rows.map (·.emit) := by
  obtain ⟨rs, hes, hk⟩ := h
  exact ⟨rs ++ rs'', hk y rs'' he, by rw [hes, List.map_append]⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top
