module

public import ProverX64V3Clmul.Execute.WalkMem.RowPush
public import ProverX64V3Clmul.Execute.WalkMem.KeccakData
public import Bridge.ProverAsm.Statement.RawVec
public import Bridge.ProverAsm.Statement.Runtime.Alloc

/-!
# `Rows::push` into a new chunk (x86-64): the statement

An op handler pushes its step's row onto table `j` of the `RowSet` in the loop's frame
(`c.rows + 32 j`, `RowsAt`: the chunks' `Vec` (cap, ptr, len) at `0`, the row count `n` at `24`).
When `n` fills the chunks (`n % CHUNK = 0`), the inlined `Rows::push` (for `Set`, directives
3955–3994 of `ExecuteMem.code`) does:

1. `malloc(CHUNK · size)` (3956–3959: `movl $262144, %edi` for `Srow`'s 16 bytes); a null result
   goes to `handle_error`, a stop (3960–3961);
2. if the chunks' `Vec` is full (`len = cap`, 3963–3965), `RawVec<Vec<_>>::grow_one(&table.0)`
   (3966–3967, RDI the table's `RawVecInner`, 24-byte elements aligned to 8);
3. the new chunk's header `(CHUNK, ptr, 0)` at `ptr_outer + 24 len` and `len + 1` (3968–3975),
   then (shared with the push into a chunk) the chunk's length one more, the row's fields and the
   row count `n + 1` (3976–3994).

The handler's walks prove each step's code; what they cannot prove alone is the loop's state
after it, because the `RowSet`'s blocks change (a new chunk, perhaps a moved chunks' `Vec`), and
`MemWalkKit.Held` changes its blocks only through `held_rows` (and `held_lanes`).
`NewChunkPushOk` states that, as a hypothesis the handlers take until it is proved (WalkMem's
RowChunk agent): from the loop at `s`
before the `malloc` call's leaf, through the calls' contracts' postconditions, to the push's last
write:

- `malloc`'s precondition at its call;
- with its result `cp ≠ 0` (`Allocated`), `grow_one`'s precondition at its call, if the `Vec` is
  full;
- at the end, the loop at `s` with the runtime's new state, the step appended, table `j`'s shape
  with the new chunk (`RowsHdr.withChunk`), a `Step` from the start, the locals kept.

The writes between the calls are the handler's spills (`OpScratch`: frame bytes off what `Held`
reads and off the locals), and at the end the table's 32 bytes, the new chunk's header and the
chunk's bytes.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open ProverAsm.Model.Trace (esCnt esBc cntBump readCountsN rowCounts countsOf rowCounts_one
  rowCounts_three esCnt_append esBc_append)

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.RawVec (GrowOnePreFor GrowOnePostFor)

@[expose] public section

/-- **An op handler's spill byte**: a frame byte off what `Held` reads at `s` and off the locals
(the fixed ones and the iteration's). -/
def OpScratch [Host] (c : Ctx) (s : LS) (p : BitVec 64) : Prop :=
  InRange (c.R - 8#64) frameBytes p ∧ ¬ HeldReads c s p ∧ ¬ (slotBytes c p ∨ iterBytes c p)

/-- **A leaf of the handler's walk between two machine states**: memory kept mapped and changed
only in spills. -/
def SpillLeaf [Host] (c : Ctx) (s : LS) (m m' : MachineData) : Prop :=
  Kept m.dmem m'.dmem ∧ ∃ W : BitVec 64 → Prop, SameOutside m.dmem m'.dmem W ∧ ∀ p, W p → OpScratch c s p

/-- **A call's entry from the loop**: RSP `R - 8` (the return address the only new frame word
below `R`), the direction flag clear. -/
def CallEntry [Host] (c : Ctx) (m : MachineData) : Prop :=
  rspOf m = c.R - 8#64 ∧ m.df = false

/-- Table `j`'s 32 bytes in the `RowSet`. -/
def tableAddr (c : Ctx) (j : Nat) : BitVec 64 := c.rows + BitVec.ofNat 64 (32 * j)

/-- The loop's state after a push into a new chunk at `cp`: the runtime at `σ'`, the step `e`
appended, table `j`'s chunks' `Vec` `o'` with the new chunk. -/
def LS.withChunk (s : LS) (σ' : RtState) (e : ProverAsm.Model.Trace.Emit) (j : Nat) (o' : VecHdr)
    (cp : BitVec 64) : LS :=
  { s with σ := σ', es := s.es ++ [e], rh := s.rh.set j ((tableHdr s.rh j).withChunk o' cp) }

/-- **The push into a new chunk, from the loop's state** (see the module's docstring), for the
loop's runtime `rt` and callees' stack `S` and the step `e` (its row's fields from the steps'
counts, `rowCounts` of `esCnt`, and `esBc`):

from `On c s L m`, table `j < 6` (`tableOf e.ins = j`) with `n` rows, `n % CHUNK = 0`, and
`malloc`'s call at `m1` (a spill leaf from `m`, RDI `size · CHUNK`):
- `malloc`'s precondition holds at `m1`;
- for every return `m2` of it (`Allocated` into `σ1`, the result `cp` in RAX not `0`, RSP `R`):
  - at a `grow_one` call `m3` (a spill leaf from `m2`, RDI the table's address) with the `Vec`
    full, `grow_one`'s precondition holds (24-byte elements, the table's chunks' `Vec`);
  - for every `m5` the code reaches next, `m2` itself or a return of that `grow_one`
    (`GrowOnePostFor`, RSP `R`), and every `m'` that changed from `m5` only in spills, the
    table's 32 bytes, the new chunk's header (at `o'.ptr + 24 len`) and the chunk, holding the
    table's chunks' `Vec` `o'` of `len + 1` chunks (its capacity and pointer as at `m5`), the new
    header `(CHUNK, cp, 1)`, the row count `n + 1` and the row's fields at `cp`, with RSP `R` and
    the direction flag clear:
    the loop holds `s` with the runtime at some `σ'`, the step appended and table `j` of the shape
    `withChunk o' cp`, a `Step` from `m` handing nothing out, the locals kept. -/
def NewChunkPushOk [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ (c : Ctx) (s : LS) (L : Nat) (m m1 : MachineData) (j n : Nat) (e : ProverAsm.Model.Trace.Emit),
    c.rt = rt → c.S = S → On c s L m → j < 6 → tableOf e.ins = j →
    RowsAt m.dmem (tableAddr c j) (tableHdr s.rh j) n → n % chunkRows = 0 →
    SpillLeaf c s m m1 → CallEntry c m1 →
    reg m1 .rdi = BitVec.ofNat 64 (rowBytes.getD j 0 * chunkRows) →
    (RtPre rt S s.σ m1 ∧ m1.df = false) ∧
    ∀ (σ1 : RtState) (m2 : MachineData),
      Allocated rt S s.σ σ1 m1 m2 (reg m2 .rax) (rowBytes.getD j 0 * chunkRows)
        (MallocAligned (rowBytes.getD j 0 * chunkRows)) Host.refuses →
      reg m2 .rax ≠ 0 → rspOf m2 = c.R → m2.df = false →
      (∀ m3 : MachineData, SpillLeaf c s m2 m3 → CallEntry c m3 →
        reg m3 .rdi = tableAddr c j →
        (tableHdr s.rh j).outer.cap.toNat = (tableHdr s.rh j).chunks.length →
        GrowOnePreFor 24 rt S σ1 (tableHdr s.rh j).outer m3) ∧
      ∀ (m5 m' : MachineData),
        (m5 = m2 ∨ ∃ m3 : MachineData, SpillLeaf c s m2 m3 ∧ CallEntry c m3 ∧
          reg m3 .rdi = tableAddr c j ∧
          (tableHdr s.rh j).outer.cap.toNat = (tableHdr s.rh j).chunks.length ∧
          GrowOnePostFor 24 8 rt S σ1 (tableHdr s.rh j).outer m3 m5 ∧ rspOf m5 = c.R) →
        rspOf m' = c.R → m'.df = false → Kept m5.dmem m'.dmem →
        ∀ o' : VecHdr,
          VecHdrAt m'.dmem (tableAddr c j) o' ((tableHdr s.rh j).chunks.length + 1) →
          (∀ i < 16, m'.dmem.get? (tableAddr c j + BitVec.ofNat 64 i) =
            m5.dmem.get? (tableAddr c j + BitVec.ofNat 64 i)) →
          VecHdrAt m'.dmem (o'.ptr + BitVec.ofNat 64 (24 * (tableHdr s.rh j).chunks.length))
            ⟨BitVec.ofNat 64 chunkRows, reg m2 .rax⟩ 1 →
          WordAt m'.dmem (tableAddr c j + 24#64) 8 (n + 1) →
          (∀ f ∈ rowFields e (rowCounts e (esCnt s.es)) (esBc s.es e.pc.toNat),
            WordAt m'.dmem (reg m2 .rax + BitVec.ofNat 64 f.1) f.2.1 f.2.2) →
          (∀ p, m'.dmem.get? p ≠ m5.dmem.get? p → OpScratch c s p ∨ InRange (tableAddr c j) 32 p ∨
            InRange (o'.ptr + BitVec.ofNat 64 (24 * (tableHdr s.rh j).chunks.length)) 24 p ∨
            InRange (reg m2 .rax) (rowBytes.getD j 0 * chunkRows) p) →
          ∃ σ' : RtState,
            On c (s.withChunk σ' e j o' (reg m2 .rax)) L m' ∧
            Step c s (s.withChunk σ' e j o' (reg m2 .rax)) [] m m' ∧ KeepsLocals c false m m'

end

end ProverX64V3Clmul.Execute.WalkMem
