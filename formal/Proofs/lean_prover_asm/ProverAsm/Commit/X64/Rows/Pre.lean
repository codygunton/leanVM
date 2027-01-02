module

public import Bridge.ProverAsm.Statement.Commit.X64

/-!
# `rows`: what its code needs and `RowsPre` does not say

`RowsMore` is a premise of the proof beside the trusted `RowsPre`. It is in `ProverAsm.Commit.X64.Rows`, and no trusted
text has it. Each caller gives it.
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

section
variable [Kraken.Labels]

/-- **The byte `q` is data memory at the entry `m`, and off all that a dispatch may write**: the runtime's memory, its
GOT slots, the stack, the workers' scratches, the pool and what its threads write, and off the result. The dispatcher's
`WORKER_ID` is at its `@DTPOFF` in its block of thread-local storage. -/
structure RowsByte (S : Nat) (σ : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (m : MachineData)
    (q : BitVec 64) : Prop where
  mapped : (m.dmem.get? q).isSome
  own : ¬ σ.own q
  got : GotApart q 1
  stack : ¬ scratchRet m S q
  scr : ¬ InRegions (sc.regions T) q
  pool : ¬ (DispatchReads pool wp T (sc.tbs 0 + addrOf workerIdDtpoffLabel) m.dmem q ∨
    WorkerMem σ wp T sc.tbs m.dmem q)
  res : ¬ InRange (reg m .rdi) 24 q

/-- **The read-only data that `rows` reads after a call or a dispatch**: the `tls_index`es of `IN_TASK` and of
`SCRATCH`, and the `call` slots of its vtables. -/
def rowsRo : List (BitVec 64 × Nat) :=
  [(addrOf inTaskTlsIndexLabel, 16), (addrOf scratchTlsIndexLabel, 16)] ++
    rowsVtables.map fun v => (addrOf v.1 + BitVec.ofNat 64 vtableCall, 8)

end

/-- **What `rows` needs and `RowsPre` does not say**:

- `dispatch`: the call dispatches in its own code. It reads the `tls_index` of `IN_TASK`, and it panics if the
  dispatcher's `IN_TASK` is not 0;
- `arg`: the number of positions is a word of the caller's stack, above the return address. `RowsPre` says that it is
  mapped. It is not the runtime's, and the result is apart from it. The arm that rebuilds sub-blocks reads it again
  after its allocations;
- `argByte`, `inTask`, `itArg`, `itArgs`, `itRo`, `ro`: the bytes that the code reads around a dispatch are off all that
  the dispatch may write: the stack argument, the dispatcher's `IN_TASK`, which is in none of the arguments' regions and
  none of the words that a worker's start only reads, and `rowsRo`;
- `record`: the codeword's record is data memory, with the bytes that its kind does not use;
- `inTaskIndex`, `scratchIndex`, `dtpoff`, `cxa`: the two `tls_index`es, `SCRATCH`'s linked offset, and
  `__cxa_thread_atexit_impl` is linked;
- `size`: the result's bytes are at most `isize::MAX`. The code multiplies the positions by `num_ntts` with no test of
  the product, so a product that wraps gives a small buffer;
- `few`: the positions are so few that the list of their sub-blocks grows with no overflow of its layout, which would be
  a panic;
- `dim`: the domain has more than one row. `run_layers` asks it;
- `fits`: the whole codeword is fewer than `2^60` words, so no product of a row's number and `num_ntts` wraps, and the
  bytes of the sub-blocks that the code builds again are at most `isize::MAX`;
- `subBlocks`: the words of a codeword kept before its deep layers (tag 1) are `2^e` rows, and no fewer than the
  `2^(N - deep)` rows of a sub-block. A claim takes one sub-block of them, and it panics if the words end inside it. The sub-block is
  small, so that the growth of a worker's scratch for it does not overflow. -/
structure RowsMore [Kraken.Labels] (S : Nat) (σ : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches)
    (N numNtts : Nat) (positions : List Nat) (m : MachineData) : Prop where
  dispatch : InlineDispatchPre S σ T pool wp sc rowsVtables m
  arg : OffStack m S (off (rspOf m) 8) 8 ∧ (∀ i < 8, ¬ σ.own (off (off (rspOf m) 8) i)) ∧
    Apart (off (rspOf m) 8) 8 (reg m .rdi) 24
  argByte : ∀ q, InRange (off (rspOf m) 8) 8 q → RowsByte S σ T pool wp sc m q
  inTask : RowsByte S σ T pool wp sc m (sc.tbs 0 + addrOf inTaskDtpoffLabel)
  itArg : ¬ InRange (off (rspOf m) 8) 8 (sc.tbs 0 + addrOf inTaskDtpoffLabel)
  itArgs : ∀ ev tb, NttAt m.dmem (reg m .rsi) ev tb N →
    ¬ InRegions (rowsRegions m (reg m .r8).toNat positions.length ev tb N ++
      ProverAsm.Statement.tableRegions runLayersTables) (sc.tbs 0 + addrOf inTaskDtpoffLabel)
  itRo : 2 ≤ T → ¬ ThreadRo (sc.tbs 0 + addrOf inTaskDtpoffLabel)
  ro : ∀ r ∈ rowsRo, ∀ q, InRange r.1 r.2 q →
    RowsByte S σ T pool wp sc m q ∧ q ≠ sc.tbs 0 + addrOf inTaskDtpoffLabel
  record : Mapped m.dmem (reg m .rdx) codewordBytes
  inTaskIndex : ProverAsm.Statement.TlsIndexAt m.dmem (addrOf inTaskTlsIndexLabel)
  scratchIndex : ProverAsm.Statement.TlsIndexAt m.dmem (addrOf scratchTlsIndexLabel)
  dtpoff : ScratchDtpoff sc.off
  cxa : CxaThreadAtexitLinked
  size : 8 * (positions.length * numNtts) < 2 ^ 63
  few : positions.length < 2 ^ 51
  dim : 0 < N
  fits : numNtts * 2 ^ N < 2 ^ 60
  subBlocks : UsizeAt m.dmem (reg m .rdx) 1 → ∀ deep, UsizeAt m.dmem (off (reg m .rdx) 32) deep →
    numNtts * 2 ^ (N - deep) ≤ 2 ^ 55 ∧
      ∃ e, N - deep ≤ e ∧ wordOf m.dmem (off (reg m .rdx) 64) 8 = numNtts * 2 ^ e

end

end ProverAsm.Commit.X64.Rows
