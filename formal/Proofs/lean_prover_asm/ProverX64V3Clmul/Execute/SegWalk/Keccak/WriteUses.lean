module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Uses
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced.Loop
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Prior.Model
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Put.Model

/-!
# `walk::<Segment>`'s `KECCAK` handler: what its reads and its writes add to the segment's lists

`reads_uses`: the reads of the cells, one count each. `write_uses`: the writes of the output, at most three events (the looks at the prior words) and
13 counts.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak

open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute
open ProverAsm.Model.Segments
open ProverAsm.Model.Hints (GPow)

public section

/-- **The reads.** -/
theorem keccakReadsS_uses : ∀ {cells : List Nat} {s t : SegMem GPow} {reads}, (∀ c ∈ cells, c < maxCells) →
    keccakReadsS cells s = .ok (reads, t) → Uses 0 cells.length s t
  | [], s, t, _, _, h => by cases h; exact .refl s
  | a :: l, s, t, _, hc, h => by
    rw [keccakReadsS_cons] at h
    split at h
    · cases h
    · rcases hq : keccakReadsS l (s.read a).2.2 with e | p
      · rw [hq] at h; cases h
      · rw [hq] at h; cases h
        rw [List.length_cons, Nat.add_comm]
        exact (Uses.read s (hc _ List.mem_cons_self)).trans (keccakReadsS_uses (fun c h ↦ hc c (List.mem_cons_of_mem _ h)) hq)

/-- **The step's reads**, 17 cells. -/
theorem reads_uses {fp : Nat} {offs cells : List Nat} {s t : SegMem GPow} {reads} (hce : cellsE fp offs = .ok cells)
    (h : keccakReadsS cells s = .ok (reads, t)) (hl : cells.length = 17 := by exact (Reads.cells_facts hce).1) : Uses 0 17 s t :=
  hl ▸ keccakReadsS_uses (Reads.cells_facts hce).2.1 h

/-- **The step's writes.** -/
theorem write_uses {base : Nat} (hb : base < maxCells) {flags : KeccakFlags} {o : KeccakState} {s t : SegMem GPow}
    (h : keccakWriteS base flags o s = .ok ((), t)) : Uses 3 13 s t := by
  cases hpl : flags.place with
  | none =>
    rw [Unplaced.unplaced_run _ hpl hb.le] at h
    split at h
    · cases h
      exact (wrun_uses _ _ ‹_›).mono (by decide) (Unplaced.written_le hpl).2
    · cases h
  | some cc =>
    rw [Placed.placed_run hb o hpl s] at h
    split at h
    · have hn := Placed.placedCells_le cc
      cases h
      have hl : ((List.range (placedCells cc)).map (base + ·)).length = placedCells cc := by rw [List.length_map, List.length_range]
      have hw : (placeValue (Placed.priorOf (Placed.getRun ((List.range (placedCells cc)).map (base + ·)) s).1) o cc).length = placedCells cc := by
        rw [Placed.placeValue_length, Placed.Prior.priorOf_length, Placed.getRun_length, hl]
      rw [Placed.Put.putRun_all hw]
      exact ((getRun_uses _ s).trans (wrun_uses _ _ ‹_›)).mono (by omega) (by omega)
    · cases h

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Keccak.reads_uses
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Keccak.write_uses
