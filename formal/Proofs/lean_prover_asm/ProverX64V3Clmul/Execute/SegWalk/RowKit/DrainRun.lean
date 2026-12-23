module

public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Body

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `row`: the drain

`drain_run`: from the table's drain start (`tagCut`, `bump(ac)` done) the machine reaches the
drain's end (`drainedCut`, `qDrained`: every pending count moved into the fixups) or a stop entry
in `grow_one<Fixup>`. The loop is an induction on the pending counts left, `P0.size - i`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.RowKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Row (fixupGrowOneSym)

public section

variable [Host] {k : Nat} {r : DC}

namespace DC

/-- **The drain**: from `tagCut` to `drainedCut`, or a stop entry. -/
theorem drain_run {T : DT} (P : r.Pre) (hTr : r.T = T)
    (hrl : r.s.seg.rows r.t < 2 ^ 32) (W : DW T) (hp : Placed code k)
    (hG : GrowOneSpecFor fixupGrowOneSym 12 4 r.c.rt r.c.S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At k (tagCut T) (r.qTag k) g st) :
    Eventually (step1 Host.exe)
      (fun st' ↦ (∃ g', r.At k (drainedCut T) r.qDrained g' st') ∨ AtStop st') st := by
  have loop : ∀ n i ph g st, r.P0.size - i = n → r.At k (loopCut T) (r.qLoop ph i) g st →
      Eventually (step1 Host.exe)
        (fun st' ↦ (∃ g', r.At k (drainedCut T) r.qDrained g' st') ∨ AtStop st') st := by
    intro n
    induction n with
    | zero => intro i ph g st hn hA; exact absurd hA.p.2.2.1 (by omega)
    | succ n ih =>
      intro i ph g st hn hA
      -- a fixup's store: the end, or pass `i + 1`
      have body : ∀ g1 st1, r.At k (bodyCut T) (r.qBody ph i) g1 st1 →
          Eventually (step1 Host.exe)
            (fun st' ↦ (∃ g', r.At k (drainedCut T) r.qDrained g' st') ∨ AtStop st') st1 := by
        intro g1 st1 hB
        refine hB.walk hp W.wBody ⟨trivial, trivial, trivial⟩
          ⟨fun st2 hl ↦ ?_, fun st2 hl ↦ ?_, trivial⟩
        · obtain ⟨hm, hc, hpc⟩ := hl
          exact .done _ (.inl ⟨_, body_done P hTr hrl W hB hm hc hpc⟩)
        · obtain ⟨hm, hc, hpc⟩ := hl
          exact ih (i + 1) ph _ st2 (by omega) (body_loop P hTr hrl W hB hm hc hpc)
      refine hA.walk hp W.wLoop ⟨trivial, rfl, trivial⟩ ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
      · obtain ⟨hm, hc, hpc⟩ := hl
        exact body _ _ (loop_body P W hA hm hc hpc)
      · obtain ⟨hm, -, hpc⟩ := hl
        refine (loop_grow P W hG hA hm hpc).bind fun st2 h2 ↦ ?_
        rcases h2 with hG2 | hs
        · refine hG2.walk hp W.wGrown ⟨trivial, trivial⟩ ⟨fun st3 hl ↦ ?_, trivial⟩
          obtain ⟨hm, -, hpc⟩ := hl
          exact body _ _ (grown_body P W hG2 hm hpc)
        · exact .done _ (.inr hs)
  refine hA.walk hp W.wTag ⟨trivial, trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  · obtain ⟨hm, hc, hpc⟩ := hl
    exact .done _ (.inl ⟨_, tag_done P hTr W hA hm hc hpc⟩)
  · obtain ⟨hm, hc, hpc⟩ := hl
    obtain ⟨ph, hL⟩ := tag_loop P hTr W hA hm hc hpc
    exact loop _ 0 ph _ st1 rfl hL

end DC

end

end ProverX64V3Clmul.Execute.SegWalk.RowKit
