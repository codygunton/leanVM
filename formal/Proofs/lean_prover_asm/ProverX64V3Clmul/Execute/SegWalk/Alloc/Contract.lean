module

public import ProverX64V3Clmul.Execute.SegWalk.Handler
public import ProverX64V3Clmul.Execute.SegWalk.Alloc.Model
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment

/-!
# `walk::<Segment>`'s allocation path (x86-64): its contract

The four `Alloc*` hints share the allocation from `.LBB520_579` (directive 4242), entered with
the pointer's offset `ptr` at `48(%rsp)` and the size in R12D. `PathSpec` is its contract, stated
at 4242 over the context `c` there (`c.m0` the machine at 4242, `c.s` the segment's machine,
which a handler may already have stepped: `AllocFrames`, `AllocDyn` and `AllocArm` insert into
the cache when `GPow::find` resolves their size), under `PathPre`:

- `fp + ptr < MAX_CELLS` and `next_free + size ≤ MAX_CELLS`: at the hint loop's next hint (250),
  the machine stepped to `allocTail` (`Alloc/Model.lean`, the model's `allocateS`), `next_free`
  at `524(%rsp)` moved past the region (`HandlerNext`, `NextFreeAt`);
- `fp + ptr ≥ MAX_CELLS`: at the error exit `.LBB520_1550` (9593) with `OutOfMemory`;
- else at `.LBB520_1586` (9580), the error written, with `OutOfMemory`;
- or a stop entry, in a callee or past the pages.

`Spec` is `Alloc`'s, from its entry `.LBB520_76` (507) under `HandlerPre`: the hint's `ptr` and
`size` (`HintAt`), then the path.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Alloc

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Execute (maxCells)

@[expose] public section

/-- **The hint at `q` is `Alloc { ptr, size }`**: `ptr`'s `u32` at `4`, `size`'s at `8`. -/
def HintAt (d : DataMem) (q : BitVec 64) (ptr size : Nat) : Prop :=
  WordAt d (q + 4#64) 4 ptr ∧ WordAt d (q + 8#64) 4 size

/-- **The allocation's locals** at RSP `R`: the pc (`12`, `u32`), the offset `ptr` (`48`, `u32`),
the program (`88`), `next_free` (`524`, `u32`). -/
structure AllocLocals (d : DataMem) (R : BitVec 64) (prog pc ptr nf : Nat) : Prop where
  pc : WordAt d (R + 12#64) 4 pc
  ptr : WordAt d (R + 48#64) 4 ptr
  prog : WordAt d (R + 88#64) 8 prog
  nf : WordAt d (R + 524#64) 4 nf

/-- **The path's precondition** at 4242: `HandlerPre`'s, without the hint (RDI is the hint only
at a handler's entry): RSP `R`, R12D the size, the machine on the segment, the loop's locals and
frame, the allocation's locals; the lookups apart from `TABLE`; the program's sites. -/
structure PathPre [Kraken.Labels] (c : HCtx) (ptr size nf : Nat) : Prop where
  rsp : rspOf c.m0 = c.R
  r12 : ((reg c.m0 .r12).setWidth 32).toNat = size
  on : SegOn c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.m0
  align : c.R.toNat % 16 = 0
  locals : HintLocals c.m0.dmem c.R c.sa c.fp c.prog c.pc
  alloc : AllocLocals c.m0.dmem c.R c.prog c.pc ptr nf
  frame : FrameOk c.σ c.m0.dmem c.R c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb
  lookupsOff : ∀ l ∈ lookupLabels, OffTable c.tb [(addrOf l, 16)]
  sites : ∀ d : DataMem, Kept c.m0.dmem d →
    (∀ p, ¬ InRange (frameReg c.R).1 (frameReg c.R).2 p → d.get? p = c.m0.dmem.get? p) →
    SitesAt d (BitVec.ofNat 64 c.prog)

/-- What the path and the `Alloc*` handlers write in their frame: a callee's return slot
(`R - 8`), `24` to `52`, the error at `192`, `524` to `576`, `848` to `864`, `1092`, `1536` to
`1584`. -/
def fw (c : HCtx) (p : BitVec 64) : Prop :=
  InRange (c.R - 8#64) 8 p ∨ InRange (c.R + 24#64) 28 p ∨ InRange (c.R + 192#64) errBytes p ∨
    InRange (c.R + 524#64) 52 p ∨ InRange (c.R + 848#64) 16 p ∨ InRange (c.R + 1092#64) 4 p ∨
    InRange (c.R + 1536#64) 48 p

/-- The registers the hint loop needs kept at 250: R15 (`free`'s address). -/
def kept : List Reg64 := [.r15]

/-- `Fault::OutOfMemory`'s tag. -/
abbrev outOfMemoryTag : Nat := 6

/-- `next_free` at `524(%rsp)`. -/
def NextFreeAt (c : HCtx) (nf : Nat) (m : MachineData) : Prop := WordAt m.dmem (c.R + 524#64) 4 nf

/-- **The allocation path's contract**, its code placed at `k`: from 4242, the next hint with
`allocTail`, either error exit with `OutOfMemory`, or a stop entry. -/
def PathSpec [Host] (k : Nat) (c : HCtx) (ptr size nf : Nat) : Prop :=
  Eventually (step1 Host.exe)
    (fun st ↦ (st.pc = Host.addrOf (k + 250) ∧ c.fp + ptr < maxCells ∧ nf + size ≤ maxCells ∧
        HandlerNext c (fw c) kept (allocTail c.s nf (nf + size) (c.fp + ptr)) st.data ∧
        NextFreeAt c (nf + size) st.data) ∨
      (st.pc = Host.addrOf (k + 9593) ∧ maxCells ≤ c.fp + ptr ∧
        ErrOut c (fw c) kept c.s (ErrStored c outOfMemoryTag) st.data) ∨
      (st.pc = Host.addrOf (k + 9580) ∧ c.fp + ptr < maxCells ∧ maxCells < nf + size ∧
        ErrOut c (fw c) kept c.s (ErrStored c outOfMemoryTag) st.data) ∨
      AtStop st)
    ⟨c.m0, Host.addrOf (k + 4242)⟩

/-- **`Alloc`'s contract**, its code placed at `k`: from its entry (507), the hint `Alloc { ptr,
size }` and `next_free` `nf`, as the path. -/
def Spec [Host] (k : Nat) (c : HCtx) (ptr size nf : Nat) : Prop :=
  Eventually (step1 Host.exe)
    (fun st ↦ (st.pc = Host.addrOf (k + 250) ∧ c.fp + ptr < maxCells ∧ nf + size ≤ maxCells ∧
        HandlerNext c (fw c) kept (allocTail c.s nf (nf + size) (c.fp + ptr)) st.data ∧
        NextFreeAt c (nf + size) st.data) ∨
      (st.pc = Host.addrOf (k + 9593) ∧ maxCells ≤ c.fp + ptr ∧
        ErrOut c (fw c) kept c.s (ErrStored c outOfMemoryTag) st.data) ∨
      (st.pc = Host.addrOf (k + 9580) ∧ c.fp + ptr < maxCells ∧ maxCells < nf + size ∧
        ErrOut c (fw c) kept c.s (ErrStored c outOfMemoryTag) st.data) ∨
      AtStop st)
    ⟨c.m0, Host.addrOf (k + 507)⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Alloc
