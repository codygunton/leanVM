module

public import ProverX64V3Clmul.Execute.SegWalk.HintCert
public import ProverX64V3Clmul.Execute.SegWalk.Streams
public import ProverX64V3Clmul.Execute.SegWalk.ErrStep
public import ProverX64V3Clmul.Execute.SegWalk.CellAddress.Contract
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
- `fp + ptr ≥ MAX_CELLS`: at the error exit `.LBB520_1550` (9593) with `OutOfMemory`, the
  error's first 12 bytes in RAX and EBX (`CellAddress.ErrIn`);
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

/-- **The allocation's locals** at RSP `R`: the offset `ptr` (`48`, `u32`), `next_free` (`524`,
`u32`). -/
structure AllocLocals (d : DataMem) (R : BitVec 64) (ptr nf : Nat) : Prop where
  ptr : WordAt d (R + 48#64) 4 ptr
  nf : WordAt d (R + 524#64) 4 nf

/-- **The path's precondition** at 4242: a piece's core (`PieceCore`: RSP `R`, the machine on the
segment, the loop's locals and frame, the lookups apart from `TABLE`, the program's sites, the
strings `ExecError::new` reads; R10 not the segment after `GPow::find`); R12D the size, the
program and the pc's other copies (`HintLocals2`), the allocation's locals. -/
structure PathPre [Kraken.Labels] (c : HCtx) (ptr size nf : Nat) : Prop extends PieceCore c where
  r12 : ((reg c.m0 .r12).setWidth 32).toNat = size
  locals2 : HintLocals2 c.m0.dmem c.R c.prog c.pc
  alloc : AllocLocals c.m0.dmem c.R ptr nf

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
def PathSpec [Host] (ρ : RunCfg) (k : Nat) (c : HCtx) (ptr size nf : Nat) : Prop :=
  Eventually ρ.tr
    (fun st ↦ (st.pc = Host.addrOf (k + 250) ∧ c.fp + ptr < maxCells ∧ nf + size ≤ maxCells ∧
        HandlerNext c (fw c) kept (allocTail c.s nf (nf + size) (c.fp + ptr)) st.data ∧
        NextFreeAt c (nf + size) st.data) ∨
      (st.pc = Host.addrOf (k + 9593) ∧ maxCells ≤ c.fp + ptr ∧
        ErrOut c (fw c) kept c.s (CellAddress.ErrIn c .rax .rbx outOfMemoryTag) st.data) ∨
      (st.pc = Host.addrOf (k + 9580) ∧ c.fp + ptr < maxCells ∧ maxCells < nf + size ∧
        ErrOut c (fw c) kept c.s (ErrStored c outOfMemoryTag) st.data) ∨
      ρ.Stp st)
    ⟨c.m0, Host.addrOf (k + 4242)⟩

/-- **`Alloc`'s contract**, its code placed at `k`: from its entry (507), the hint `Alloc { ptr,
size }` and `next_free` `nf`, as the path. -/
def Spec [Host] (ρ : RunCfg) (k : Nat) (c : HCtx) (ptr size nf : Nat) : Prop :=
  Eventually ρ.tr
    (fun st ↦ (st.pc = Host.addrOf (k + 250) ∧ c.fp + ptr < maxCells ∧ nf + size ≤ maxCells ∧
        HandlerNext c (fw c) kept (allocTail c.s nf (nf + size) (c.fp + ptr)) st.data ∧
        NextFreeAt c (nf + size) st.data) ∨
      (st.pc = Host.addrOf (k + 9593) ∧ maxCells ≤ c.fp + ptr ∧
        ErrOut c (fw c) kept c.s (CellAddress.ErrIn c .rax .rbx outOfMemoryTag) st.data) ∨
      (st.pc = Host.addrOf (k + 9580) ∧ c.fp + ptr < maxCells ∧ maxCells < nf + size ∧
        ErrOut c (fw c) kept c.s (ErrStored c outOfMemoryTag) st.data) ∨
      ρ.Stp st)
    ⟨c.m0, Host.addrOf (k + 507)⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Alloc
