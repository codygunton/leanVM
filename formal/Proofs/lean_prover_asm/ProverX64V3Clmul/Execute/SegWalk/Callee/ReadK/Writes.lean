module

public import ProverAsm.Model.Hints.Equiv
public import ProverAsm.Model.Segments.SegMachine
public import ProverX64V3Clmul.Execute.SegWalk.Held
public import ProverX64V3Clmul.Execute.SegWalk.HeldAgree
public import ProverX64V3Clmul.Execute.SegWalk.Op
public import ProverX64V3Clmul.Execute.SegWalk.Step
public import ProverX64V3Clmul.KeccakGkr.PolyEval.Rt

/-!
# A segment's machine after a write to a cell's slot (x86-64)

`Segment::slot`'s cell is either an own cell, in place in memory's pages, or an overlay cell, in
its bucket of the overlay table (`Segment::over`'s result, `RAX`: the bucket's `8`). The code writes
it in place: `read` and `bump` its count, `store` its word and state. `SegMem.setSlot` is that write
in the model.

- `SegFullAt.of_over`: the segment in full with a new overlay, where memory agrees on the segment,
  its other blocks and the empty tables' static groups; `SegFullAt.agree`, with the old;
- `SegHeld.of_full`: the machine from its segment in full in tables of the same blocks;
- `cell_apart`: two cells of the pages are apart;
- `SegHeld.of_pages`: the machine where memory agrees but in the pages, the pages holding the new
  cells;
- `SegHeld.setOwn`: an own cell's 32 bytes rewritten, the machine `s.setSlot c x`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec

open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints

open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' toNat_add_of_lt)

open ProverAsm.Model.Segments (Segment SegMem Over)

open ProverX64V3Clmul.Execute.SegRun.Args (cellTableBlock)

open ProverAsm.Model.Hints (GPow)

@[expose] public section

section

variable [Kraken.Labels] {σ : RtState} {d d' : DataMem} {sa : BitVec 64} {h : SegHdrs}
  {s s' : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr}
  {tb : Option GPowHdr}

omit [Kraken.Labels] in
/-- The segment's blocks before the overlay's. -/
def overBefore (h : SegHdrs) : List Region :=
  h.x.events.block 32 ++ h.x.fixups.block 12 ++ h.x.pending.block 8 ++ seedBlock h.x

omit [Kraken.Labels] in
/-- The overlay's block (none for the empty table). -/
abbrev overBlock (h : SegHdrs) : List Region := HashTable.block 48 h.x.overCtrl h.x.over.mask

omit [Kraken.Labels] in
/-- The segment's blocks after the overlay's. -/
def overAfter (h : SegHdrs) : List Region :=
  HashTable.block 32 h.x.linkCtrl h.x.links.mask ++ HashTable.block 16 h.cx.ctrl h.cx.t.mask ++ h.lv

omit [Kraken.Labels] in
theorem blocks_over (h : SegHdrs) : h.blocks = overBefore h ++ overBlock h ++ overAfter h := by
  simp [SegHdrs.blocks, overBefore, overAfter, List.append_assoc]

omit [Kraken.Labels] in
/-- An allocated table's block, of buckets a multiple of 16 bytes. -/
theorem block_of_dvd {size : Nat} {ctrl : BitVec 64} {mask : Nat} (h16 : size % 16 = 0)
    (hm : mask ≠ 0) : HashTable.block size ctrl mask =
      [(ctrl - BitVec.ofNat 64 (size * (mask + 1)), size * (mask + 1) + mask + 1 + 16)] := by
  simp [HashTable.block, hm, ctrlOff_of_dvd h16]

end

end

end ProverX64V3Clmul.Execute.SegWalk
