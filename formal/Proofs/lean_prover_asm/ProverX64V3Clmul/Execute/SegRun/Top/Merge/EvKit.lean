module

public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Frees
public import ProverX64V3Clmul.Runtime.FailStop
public import ProverAsm.Runtime.X64.GrowOneU32
public import ProverX64V3Clmul.Execute.SegWalk.ErrCallees
public import ProverAsm.Model.Segments.SizesBy
public import ProverX64V3Clmul.KeccakGkr.Blocks

/-!
# The merge's events in `segments::run` (x86-64): small facts on the `Mem`'s bytes

- `inRange_shift`: a byte of a range by its offset;
- `memHeld_out_off`: a range apart from the `Mem` and `TABLE` misses what they read.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')

public section

/-- An address of a range, as its base plus an offset. -/
theorem inRange_shift {a p : BitVec 64} {o n : Nat} (h : InRange (a + BitVec.ofNat 64 o) n p) :
    ∃ i < n, p = a + BitVec.ofNat 64 (o + i) := by
  refine ⟨(p - (a + BitVec.ofNat 64 o)).toNat, h, ?_⟩
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  symm
  rw [BitVec.add_comm]
  exact BitVec.sub_add_cancel _ _

variable {hm : MemHdrs} {x : Mem GPow}

/-- **A result apart from the `Mem` and `TABLE`**: the `n` bytes at `out`, apart from the `Mem`'s
regions, its links' static empty group and `TABLE` and its blocks, miss the `Mem`'s footprint and
`TABLE`'s memory. -/
theorem memHeld_out_off [Kraken.Labels] {ma : BitVec 64} {σ : RtState} {tb : Option GPowHdr} {d : DataMem}
    (H : MemHeld σ d ma hm x tb) {out : BitVec 64} {n : Nat}
    (hnw : NoWrap out n) (hreg : ∀ r ∈ memRegions ma hm x, Apart out n r.1 r.2)
    (hemp : hm.t.mask = 0 → Apart hm.ctrl 16 out n) (hoff : OffTable tb [(out, n)]) :
    ∀ p, InRange out n p → ¬ memFoot ma hm x p ∧ ¬ TableMem tb p := by
  intro p hp
  refine ⟨?_, ?_⟩
  · rintro (⟨r, hr, hpr⟩ | ⟨h0, hpr⟩)
    · exact not_inRange_of_apart' hnw (H.disj.1 r hr) (hreg r hr) hp hpr
    · obtain ⟨hw1, hw2⟩ := links_words H.full
      obtain ⟨hnwc, -⟩ := H.empty.1 hm.ctrl hw1 (by rw [← h0]; exact hw2)
      exact not_inRange_of_apart' hnwc hnw (hemp h0) hpr hp
  · have ht := H.table
    rcases hoff _ List.mem_cons_self with ⟨hT, hB⟩
    rintro (hpr | ⟨g, rfl, b, hb, hpb⟩)
    · exact not_inRange_of_apart' hnw ht.2.1 hT hp hpr
    · exact not_inRange_of_apart' hnw (ht.2.2.2.2.2.2.2.1 b hb).2.2 (hB g rfl b hb) hp hpb

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
