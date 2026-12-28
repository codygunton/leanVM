module

public import Elf.X64.Sym.Basic
public import ProverAsm.Runtime.FinishSite
public import ProverAsm.Runtime.FinishSiteTail
public import ProverAsm.Runtime.FixupsTable
public import ProverAsm.Runtime.TraceAppendSite
public import ProverX64V3Clmul.Pool.FinishCall.Cut

/-!
# `finish`'s cut in `segments::run` (x86-64)

`segments::run` (`Execute.SegmentsRun.code`) inlines `segments::finish`: after the segments'
dispatch (`map_collect` over the segment workers) and the merge, it publishes the fixups' job and
then the count pass's. The proofs of those two dispatches start from a cut at `finish`'s first block
(`.LBB485_567`), where the outputs are a `Vec` of `L` outputs of 584 bytes at `base`, its pointer
and length in `run`'s frame.

This module states what the cut assumes of the outputs, the one hypothesis the segments' dispatch
discharges later (its postcondition over the segment workers):

- `FixOuts fx base L segBytes d`: output `k` holds its segment's fixups and overlay, `fx k` the
  fixups' counts' addresses and deltas (`SegFixupsAt`, whose `rep` field is the overlay's table
  holding the overlay, `RawTable.Rep`, which hashbrown's inserts establish); the bytes those
  fixups read are `segBytes`; the counts are mapped and apart from those bytes and the outputs; the
  outputs are mapped and end below `2 ^ 64`; none of it is the last address `2 ^ 64 - 1`.
-/

namespace ProverX64V3Clmul.Pool.FinishCall
open NativeRustcX64
open ProverAsm.Runtime (SegFixupsAt SegFixupsReads segReg)
@[expose] public section
end
public section
/-- The outputs at the cut survive a change of memory that keeps the bytes the fixups read
(`segBytes`) and keeps mapped memory mapped. -/
theorem FixOuts.of_agree {fx : Nat → List (BitVec 64 × Nat)} {base : BitVec 64} {L : Nat}
    {segBytes : BitVec 64 → Prop} {d d' : DataMem} (h : FixOuts fx base L segBytes d)
    (hk : Kept d d') (hag : ∀ p, segBytes p → d'.get? p = d.get? p) : FixOuts fx base L segBytes d' where
  segs k hk' := by
    obtain ⟨s, fp, ctrl, t, cp, nch, addr, hs, hr⟩ := h.segs k hk'
    exact ⟨s, fp, ctrl, t, cp, nch, addr, hs.of_agree fun p hp ↦ hag p (hr p hp), hr⟩
  mapped k hk' x hx i hi := hk _ (h.mapped k hk' x hx i hi)
  apart := h.apart
  outs i hi := hk _ (h.outs i hi)
  outLow := h.outLow
  low := h.low
open ProverAsm.Runtime (FixupsLayout FixupsInv FinishFixupsEnvAt JTEntryAt fixupsJT addrOf)
end
end ProverX64V3Clmul.Pool.FinishCall
