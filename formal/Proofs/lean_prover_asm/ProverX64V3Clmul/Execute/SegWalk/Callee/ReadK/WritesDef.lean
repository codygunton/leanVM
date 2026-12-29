module

public import ProverX64V3Clmul.KeccakGkr.PolyEval.Rt
public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Execute.SegWalk.HeldAgreeDef

/-!
# Part of `Writes` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegWalk.Callee.ReadK.Writes`:
`blocks_over`, `overBlock`, `overBefore`, `overAfter`, `block_of_dvd`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Segments (SegMem)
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
