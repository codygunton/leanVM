module

public import ProverX64V3Clmul.Execute.SegWalk.Handler

/-!
# What the witness hints read beside `HandlerPre` (x86-64)

`RHint::WitnessStack` and `RHint::WitnessHeap` (`walk::<Segment>`'s directives 886-1038 and
582-759) pop their values from the run's streams (`Stream::pop`, `Execute/Pop.lean`) and report
`OutOfMemory` through `ExecError::new` with the program and the pc from two other slots of the
loop's frame than the other hints. Until a second consumer lifts them into `Handler.lean`:

- `HintLocals2`: the program at `88(%rsp)` and the pc (`u32`) at `12(%rsp)`;
- `EntryAt`, `StreamsAt`: the run's streams in memory, their `Vec`'s pointer at `824(%rsp)` and
  length at `480(%rsp)`, each stream's 40 bytes (`StreamAt`, `SegRun/Repr.lean`) and its entries'
  `Vec<F192>`s with their values, apart from the frame, the machine's regions, the hint and
  `TABLE`;
- `WitnessPre`, `WitnessNext`: a witness hint's precondition and its end at the next hint.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Execute (Stream Run)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (SegMem)

@[expose] public section

/-- **The loop's other copies of the program and the pc** at RSP `R`, which the witness hints and
the allocations pass to `ExecError::new`: the program at `88`, the pc (`u32`) at `12`. -/
structure HintLocals2 (d : DataMem) (R : BitVec 64) (prog pc : Nat) : Prop where
  progW : WordAt d (R + 88#64) 8 prog
  pcW : WordAt d (R + 12#64) 4 pc

/-- A `Stream`'s bytes. -/
abbrev streamBytes : Nat := 40

/-- **A stream entry's `Vec<F192>` at `a` holds `vs`**: its header, its values (24 bytes each). -/
def EntryAt (d : DataMem) (a : BitVec 64) (vs : List LeanVM.Parameters.E) : Prop :=
  ∃ hv : VecHdr, VecHdrAt d a hv vs.length ∧ Mapped d hv.ptr (24 * vs.length) ∧
    NoWrap hv.ptr (24 * vs.length) ∧
    ∀ k (hk : k < vs.length), WordE d (hv.ptr + BitVec.ofNat 64 (24 * k)) vs[k]

/-- The regions a stream occupies: its 40 bytes, its entries' slice (`24` bytes an entry). -/
def streamRegions (a : BitVec 64) (e : BitVec 64 × Nat) : List Region :=
  [(a, streamBytes), (e.1, 24 * e.2)]

/-- **The run's streams at RSP `R`**: the streams' pointer at `824(%rsp)` and count at
`480(%rsp)`; stream `i`'s 40 bytes at `ptr + 40 i` (`StreamAt`, entries `es i`), each entry's
`Vec` and values (`EntryAt`); the streams' bytes and their entries' slices data memory that does not
wrap, none the runtime's, apart from the frame, the machine's regions, the hint, `TABLE` and the
callees' stack. -/
structure StreamsAt [Kraken.Labels] (c : HCtx) (d : DataMem) (streams : Array Stream)
    (es : Nat → BitVec 64 × Nat) : Prop where
  ptr : ∃ p : BitVec 64, WordAt d (c.R + 824#64) 8 p.toNat ∧
    ∀ i (hi : i < streams.size),
      StreamAt d (p + BitVec.ofNat 64 (40 * i)) (es i) streams[i] ∧
      (∀ ents, streams[i].entries = some ents → ∀ j (hj : j < ents.size),
        EntryAt d ((es i).1 + BitVec.ofNat 64 (24 * j)) ents[j]) ∧
      ∀ r ∈ streamRegions (p + BitVec.ofNat 64 (40 * i)) (es i),
        Mapped d r.1 r.2 ∧ NoWrap r.1 r.2 ∧ NotOwned c.σ [r] ∧
        Apart r.1 r.2 (frameReg c.R).1 (frameReg c.R).2 ∧ (∀ x ∈ c.regs, Apart r.1 r.2 x.1 x.2) ∧
        Apart r.1 r.2 c.q hintBytes ∧ OffTable c.tb [r] ∧
        Apart r.1 r.2 (c.R - 8#64 - BitVec.ofNat 64 c.S) (c.S + 16)
  count : WordAt d (c.R + 480#64) 8 streams.size

/-- **A witness hint's precondition**: the handler's, the other copies of the program and the pc,
the run's streams. -/
structure WitnessPre [Kraken.Labels] (c : HCtx) (r : Run) (es : Nat → BitVec 64 × Nat) : Prop
    extends HandlerPre c where
  locals2 : HintLocals2 c.m0.dmem c.R c.prog c.pc
  streams : StreamsAt c c.m0.dmem r.streams es

/-- **A witness hint at the next hint**: the handler's end, the run's streams `r'.streams`. -/
structure WitnessNext [Kraken.Labels] (c : HCtx) (fw : BitVec 64 → Prop) (kept : List Reg64)
    (s' : SegMem GPow) (r' : Run) (es : Nat → BitVec 64 × Nat) (m : MachineData) : Prop
    extends HandlerNext c fw kept s' m where
  streams : StreamsAt c m.dmem r'.streams es

end

end ProverX64V3Clmul.Execute.SegWalk
