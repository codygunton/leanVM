module

public import ProverX64V3Clmul.Execute.SegWalk.OnStep
public import ProverX64V3Clmul.Execute.SegRun.Worker.Contract
public import ProverX64V3Clmul.Execute.PopFail.Contract

/-!
# What the witness hints read beside `HandlerPre` (x86-64)

`RHint::WitnessStack` and `RHint::WitnessHeap` (`walk::<Segment>`'s directives 886-1038 and
582-759) pop their values from the run's streams (`Stream::pop`, `Execute/Pop.lean`) and report
`OutOfMemory` through `ExecError::new` with the program and the pc from two other slots of the
loop's frame than the other hints. Until a second consumer lifts them into `Handler.lean`:

- `HintLocals2`: the program at `88(%rsp)` and the pc (`u32`) at `12(%rsp)`;
- `StreamsAt`: the run's streams in memory at `sp`, their `Vec`'s pointer at `824(%rsp)` and length
  at `480(%rsp)`, each stream's 40 bytes (`StreamAt`, `SegRun/Repr.lean`);
- `nextBytes`: a stream's cursor, the 8 bytes a pop writes beside the handler's own;
- `WitnessPre`, `WitnessNext`: a witness hint's precondition, its entries' `Vec<F192>`s and its
  streams' names on the shared reads `rd` (`EntryVecAt`, the walk's kit's form; `StreamNameIn`),
  and its end at the next hint, the machine stepped writing also the popped stream's cursor;

The pop's failing call is `PopFail.Contract`'s.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Execute (Stream Run Fault)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (SegMem)

@[expose] public section

/-- **The loop's other copies of the program and the pc** at RSP `R`, which the witness hints and
the allocations pass to `ExecError::new`: the program at `88`, the pc (`u32`) at `12`. -/
structure HintLocals2 (d : DataMem) (R : BitVec 64) (prog pc : Nat) : Prop where
  progW : WordAt d (R + 88#64) 8 prog
  pcW : WordAt d (R + 12#64) 4 pc

/-- **Stream `sid`'s cursor**, the streams at `sp`: the 8 bytes at `32` of its 40. -/
def nextBytes (sp : BitVec 64) (sid : Nat) : BitVec 64 → Prop :=
  InRange (sp + BitVec.ofNat 64 (40 * sid) + 32#64) 8

/-- **The run's streams at `sp`**, at RSP `R`: the streams' pointer `sp` at `824(%rsp)`, their
count at `480(%rsp)`, stream `i`'s 40 bytes at `sp + 40 i` (`StreamAt`, its entries' slice
`es i`). -/
structure StreamsAt (c : HCtx) (d : DataMem) (sp : BitVec 64) (streams : Array Stream)
    (es : Nat → BitVec 64 × Nat) : Prop where
  ptr : WordAt d (c.R + 824#64) 8 sp.toNat
  count : WordAt d (c.R + 480#64) 8 streams.size
  stream : ∀ i (hi : i < streams.size), StreamAt d (sp + BitVec.ofNat 64 (40 * i)) (es i) streams[i]

/-- **The popped stream's 40 bytes at `a`**, which `Stream::pop` reads and whose cursor it
writes: data memory that does not wrap, none of the runtime's, no GOT slot nor read-only data, apart
from the frame, the callees' stack, the hint, the machine's regions and static groups, `TABLE`,
and none of the shared reads `rd`. -/
structure StreamBlockOk [Kraken.Labels] (c : HCtx) (rd : BitVec 64 → Prop) (a : BitVec 64) :
    Prop where
  mapped : Mapped c.m0.dmem a streamBytes
  noWrap : NoWrap a streamBytes
  notOwned : NotOwned c.σ [(a, streamBytes)]
  got : GotApart a streamBytes
  ro : ∀ i < streamBytes, ¬ RoByte (a + BitVec.ofNat 64 i)
  frame : Apart a streamBytes (frameReg c.R).1 (frameReg c.R).2
  stack : Apart a streamBytes (c.R - 8#64 - BitVec.ofNat 64 c.S) (c.S + 16)
  hint : Apart a streamBytes c.q hintBytes
  seg : ∀ x ∈ c.regs, Apart a streamBytes x.1 x.2
  empty : ∀ e ∈ emptyCtrls c.h, Apart a streamBytes e 16
  table : OffTable c.tb [(a, streamBytes)]
  rd : ∀ i < streamBytes, ¬ rd (a + BitVec.ofNat 64 i)

/-- **A witness hint's precondition**: the handler's; R14 the hint's stream, all 64 bits (the code
indexes the streams with it); the other copies of the program and the pc; the run's streams at
`sp`; each entry of each stream a `Vec<F192>` on the shared reads `rd` (`EntryVecAt`); the popped
stream's 40 bytes (`StreamBlockOk`) if its id is within the count, each other stream's too, the streams' buffer not wrapping;
each byte of `rd` data memory, none of the runtime's, of the segment's writes, of `TABLE`'s, of the
handler's. -/
structure WitnessPre [Kraken.Labels] (c : HCtx) (rd : BitVec 64 → Prop) (r : Run)
    (sp : BitVec 64) (es : Nat → BitVec 64 × Nat) : Prop extends HandlerPre c where
  r14 : reg c.m0 .r14 = BitVec.ofNat 64 c.sid
  locals2 : HintLocals2 c.m0.dmem c.R c.prog c.pc
  streams : StreamsAt c c.m0.dmem sp r.streams es
  entries : ∀ i (hi : i < r.streams.size) ents, r.streams[i].entries = some ents →
    ∀ j (hj : j < ents.size),
      EntryVecAt rd c.m0.dmem ((es i).1 + BitVec.ofNat 64 (24 * j)) ents[j]
  /-- Each stream's name on the shared reads (`StreamNameIn`), which the pop's failing paths
  format. -/
  names : ∀ i < r.streams.size, StreamNameIn rd c.m0.dmem (sp + BitVec.ofNat 64 (40 * i))
  /-- The popped stream's 40 bytes, if its id is within the streams' count (else the hint's
  bounds check panics before the pop). -/
  block : c.sid < r.streams.size → StreamBlockOk c rd (sp + BitVec.ofNat 64 (40 * c.sid))
  /-- Each other stream's 40 bytes, which the handler keeps. -/
  others : ∀ i < r.streams.size, i ≠ c.sid → StreamBlockOk c rd (sp + BitVec.ofNat 64 (40 * i))
  /-- The streams' `Vec` buffer does not wrap, so that their 40 bytes each are apart. -/
  spNoWrap : NoWrap sp (40 * r.streams.size)
  rdOk : ∀ p, rd p → ¬ c.σ.own p ∧ (c.m0.dmem.get? p).isSome ∧
    ¬ SegW c.sa c.h c.s.seg c.pg c.n p ∧ ¬ TableMem c.tb p ∧ ¬ c.W p

/-- **A witness hint at the next hint**: the handler's end; the machine stepped to `s'` writing
also the popped stream's cursor; the streams `streams'` at `sp`. -/
structure WitnessNext [Kraken.Labels] (c : HCtx) (fw : BitVec 64 → Prop) (kept : List Reg64)
    (s' : SegMem GPow) (sp : BitVec 64) (streams' : Array Stream) (es : Nat → BitVec 64 × Nat)
    (m : MachineData) : Prop extends HandlerEnd c fw kept m where
  step : ∃ σ' h' tb', SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb
    (fun p ↦ c.W p ∨ nextBytes sp c.sid p) σ' h' s' tb' c.m0 m
  streams : ∀ i (hi : i < streams'.size),
    StreamAt m.dmem (sp + BitVec.ofNat 64 (40 * i)) (es i) streams'[i]

end

end ProverX64V3Clmul.Execute.SegWalk
