module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Row.End
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Row.Run
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Pieces

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `row`: the piece's contract

`push_run`: from the drain's end (`drainedCut`) through the chunk and the row's push to the back
edge (9534), the handler's `OpNext` (`end_next`), or a stop entry. `row_spec`: `RowSpec`, `bump(ac)`
and the drain (`to_drained`), then `push_run`.

The row's push is proved over the segment's machine (`Push`, `PreRow`, `postRow`) rather than
through `WalkMem/RowPush.lean`'s `RowPushed.of_inChunk`/`of_newChunk`: those are stated over
`walk::<Mem>`'s `RowSetAt`/`RowsHdr` (a `RowSet` at a frame word, a row count per table, no
chunks' lengths) and conclude `RowPushed`, which says nothing on the live blocks, the runtime or
`RowTableAt`'s counts and caps that `OpNext` needs; a bridge would restate both shapes and still
leave the runtime's part (`LiveSwap`, `Handed`) to prove here.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Row

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Host] {k : Nat} {r : RC}

namespace RC

/-- **The chunk and the row's push**: from the drain's end to the back edge, or a stop entry. -/
theorem push_run {T : Tbl} (P : r.Pre) (hp : Placed code k) (hT : T = mulT ∨ T = xorT)
    (hTr : r.T = T) (W : TblW T) (hM : MallocSpec r.c.rt r.c.S)
    (hG : GrowOneSpecFor chunksGrowOneSym 24 8 r.c.rt r.c.S) (hrl : r.nR < 2 ^ 32)
    (hpc1 : r.c.pc + 1 < 2 ^ 32) {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At k (drainedCut T) r.qDrained g st) : Eventually (step1 Host.exe) (r.Goal k) st := by
  have fin : ∀ g st, r.At k endCut r.qEnd g st → Eventually (step1 Host.exe) (r.Goal k) st :=
    fun _ _ hE ↦ .done _ (.inl ⟨hE.pc, end_next P hpc1 hE⟩)
  have row : ∀ g st, r.At k (rowCut T) r.qRow g st →
      Eventually (step1 Host.exe) (r.Goal k) st := by
    intro g st hR
    refine hR.walk hp W.wRow ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
    obtain ⟨hm, -, hpc⟩ := hl
    exact fin _ _ (row_end P hT hTr W hrl hR hm hpc)
  have hdr : ∀ g st, r.At k (hdrCut T) r.qHdr g st →
      Eventually (step1 Host.exe) (r.Goal k) st := by
    intro g st hH
    refine hH.walk hp W.wHdr ⟨trivial, rfl, trivial⟩ ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
    · obtain ⟨hm, -, hpc⟩ := hl
      exact row _ _ (hdr_row P hT W hH hm hpc)
    · obtain ⟨-, hc, -⟩ := hl
      exact (hdr_full hH hc).elim
  have hdrS : ∀ g st, r.At k (hdrStore T) r.qHdrS g st →
      Eventually (step1 Host.exe) (r.Goal k) st := by
    intro g st hS
    refine hS.walk hp W.wHdrS ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
    obtain ⟨hm, -, hpc⟩ := hl
    exact hdr _ _ (hdrS_hdr P hT hTr W hS hm hpc)
  have pushed : ∀ g st, r.At k (pushedCut T) r.qPushed g st →
      Eventually (step1 Host.exe) (r.Goal k) st := by
    intro g st hS
    refine hS.walk hp W.wPushed ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
    obtain ⟨hm, -, hpc⟩ := hl
    exact hdrS _ _ (pushed_hdrS P hT hTr W hS hm hpc)
  have mret : ∀ g st, r.At k (mretCut T) r.qMret g st →
      Eventually (step1 Host.exe) (r.Goal k) st := by
    intro g st hS
    refine hS.walk hp W.wMret ⟨trivial, trivial, rfl, trivial⟩
      ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
    · obtain ⟨hm, -, hpc⟩ := hl
      exact (mret_stop hp W hT hS hm hpc).mono fun _ h ↦ .inr h
    · obtain ⟨hm, hc, hpc⟩ := hl
      exact pushed _ _ (mret_pushed P hT hTr W hS hm hc hpc)
    · obtain ⟨hm, hc, hpc⟩ := hl
      refine (mret_grow P hT hTr W hG hS hm hc hpc).bind fun st2 h2 ↦ ?_
      rcases h2 with h2 | h2
      · exact pushed _ _ h2
      · exact .done _ (.inr h2)
  refine hA.walk hp W.wDrained ⟨rfl, trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  · obtain ⟨hm, hc, hpc⟩ := hl
    refine (drained_mret P hT hTr W hM hA hm hc hpc).bind fun st2 h2 ↦ ?_
    rcases h2 with h2 | h2
    · exact mret _ _ h2
    · exact .done _ (.inr h2)
  · obtain ⟨hm, hc, hpc⟩ := hl
    exact hdr _ _ (drained_hdr P hT hTr W hA hm hc hpc)

end RC

end

public section

variable [Host] {k : Nat}

/-- **`row`'s contract** (9257 → 9534). -/
theorem row_spec (hp : Placed code k) {c : OpCtx} {isXor : Bool} (hC : Callees c.rt c.S) :
    Arith.RowSpec k c isXor := by
  intro hop hpc1 hrl ac s m hpre
  obtain ⟨σ, h, tb, P⟩ := RC.Pre.of hop hpre
  let r : RC := ⟨c, isXor, ac, s, m, σ, h, tb⟩
  have P' : r.Pre := P
  have hrl' : r.s.seg.rows r.t < 2 ^ 32 := by
    have e1 := P'.rows.counts r.t r.t_lt
    have e2 := P'.op.rows.counts r.t r.t_lt
    rw [← e1, e2]
    exact hrl
  refine (RC.to_drained (r := r) P' hp hC.over hC.pend hC.fixup hrl').bind fun st h ↦ ?_
  rcases h with ⟨g, hA⟩ | h
  · rcases hT : r.isXor
    · have hTr : r.T = mulT := by rw [RC.T, hT]; rfl
      rw [hTr] at hA
      exact RC.push_run P' hp (.inl rfl) hTr tblWM hC.malloc hC.chunks hrl' hpc1 hA
    · have hTr : r.T = xorT := by rw [RC.T, hT]; rfl
      rw [hTr] at hA
      exact RC.push_run P' hp (.inr rfl) hTr tblWX hC.malloc hC.chunks hrl' hpc1 hA
  · exact .done _ (.inr h)

end

#guard_axioms row_spec

/-! ## Satisfiability: `RowSpec`'s bounds and both ways of the push hold for some row counts -/

/-- The bounds `row_spec` assumes hold (pc `0`, no rows), and the two ways of the push occur: row `0`
opens a chunk (`n % 2^14 = 0`), row `1` goes to the last one. -/
theorem row_bounds_sat : (0 + 1 < 2 ^ 32 ∧ (0 : Nat) < 2 ^ 32) ∧ 0 % chunkRows = 0 ∧
    1 % chunkRows ≠ 0 := by decide

end ProverX64V3Clmul.Execute.SegWalk.Arith.Row
