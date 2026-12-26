module

public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Words
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.DrainRun
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Stop

/-!
# An opcode handler's row (x86-64): the drain and the push, composed

- `hdr_run`: from the last chunk's header (`hdrCut`) through the row's push to the row's end;
- `push_run`: from the drain's end (`drainedCut`) through the chunk and the row's push to the
  row's end (`endCut`, `qEnd`: the table after the push), or a stop entry;
- `row_run`: from the drain's start (`tagCut`, `qTag`) to the row's end, or a stop entry: the
  kit's contract, which a handler's row piece composes with its own entry and end;
- `row_runG`: `row_run` for a table whose new chunk goes its own way from the drain's end to the
  last chunk's header (`KECCAK`'s `push_mut`), with the drain's and the row's walks alone;
- `Callees`: the callees the drain and the push call.

At the row's end `Push.finish` gives the rows' tables in place for `sR` (`sD.row t`) and the
handler's `OpStep` from its entry.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.RowKit

open ProverAsm.Runtime.X64.GrowOneCopies (fixupGrowOneSym)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Model.Segments (SegMem)
open ProverX64V3Clmul.Execute.SegWalk.Arith (RowsOff)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **The row's callees' contracts** for table `T`, with `S` bytes of stack: `grow_one` of the
fixups and of the table's chunks' `Vec`, `malloc`. -/
structure Callees [Host] (T : DT) (rt : Runtime) (S : Nat) : Prop where
  fixup : GrowOneSpecFor fixupGrowOneSym 12 4 rt S
  chunks : GrowOneSpecFor T.chunksSym 24 8 rt S
  malloc : MallocSpec rt S

end

public section

variable [Host] {k : Nat} {r : DC}

namespace DC

/-- **The row's push from the last chunk's header**: to the row's end. -/
theorem hdr_run {T : DT} (P : r.Loc) (hp : Placed code k) (hTr : r.T = T) (W : DWR T)
    (hrl : r.nR < 2 ^ 32) {g : Nat → BitVec 64} {st : MachineState}
    (hH : r.At k (hdrCut T) r.qHdr g st) :
    Eventually (step1 Host.exe)
      (fun st' ↦ (∃ g', r.At k (endCut T) r.qEnd g' st') ∨ AtStop st') st := by
  refine hH.walk hp W.wHdr ⟨trivial, rfl, trivial⟩ ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  · obtain ⟨hm, -, hpc⟩ := hl
    have hR := hdr_row P hTr W hH hm hpc
    refine hR.walk hp W.wRow ⟨trivial, trivial⟩ ⟨fun st2 hl ↦ ?_, trivial⟩
    obtain ⟨hm, -, hpc⟩ := hl
    exact .done _ (.inl ⟨_, row_end P hTr W hrl hR hm hpc⟩)
  · obtain ⟨-, hc, -⟩ := hl
    exact (hdr_full hH hc).elim

/-- **The chunk and the row's push**: from the drain's end to the row's end, or a stop entry. -/
theorem push_run {T : DT} (P : r.Loc) (hp : Placed code k) (hTr : r.T = T) (W : DW T)
    (hM : MallocSpec r.c.rt r.c.S) (hG : GrowOneSpecFor T.chunksSym 24 8 r.c.rt r.c.S)
    (hrl : r.nR < 2 ^ 32) {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At k (drainedCut T) r.qDrained g st) :
    Eventually (step1 Host.exe)
      (fun st' ↦ (∃ g', r.At k (endCut T) r.qEnd g' st') ∨ AtStop st') st := by
  have hdr : ∀ g st, r.At k (hdrCut T) r.qHdr g st → Eventually (step1 Host.exe)
      (fun st' ↦ (∃ g', r.At k (endCut T) r.qEnd g' st') ∨ AtStop st') st :=
    fun _ _ hH ↦ hdr_run P hp hTr W.toR hrl hH
  have hdrS : ∀ g st, r.At k (hdrStore T) r.qHdrS g st → Eventually (step1 Host.exe)
      (fun st' ↦ (∃ g', r.At k (endCut T) r.qEnd g' st') ∨ AtStop st') st := by
    intro g st hS
    refine hS.walk hp W.wHdrS ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
    obtain ⟨hm, -, hpc⟩ := hl
    exact hdr _ _ (hdrS_hdr P hTr W hS hm hpc)
  have pushed : ∀ g st, r.At k (pushedCut T) r.qPushed g st → Eventually (step1 Host.exe)
      (fun st' ↦ (∃ g', r.At k (endCut T) r.qEnd g' st') ∨ AtStop st') st := by
    intro g st hS
    refine hS.walk hp W.wPushed ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
    obtain ⟨hm, -, hpc⟩ := hl
    exact hdrS _ _ (pushed_hdrS P hTr W hS hm hpc)
  have mret : ∀ g st, r.At k (mretCut T) r.qMret g st → Eventually (step1 Host.exe)
      (fun st' ↦ (∃ g', r.At k (endCut T) r.qEnd g' st') ∨ AtStop st') st := by
    intro g st hS
    refine hS.walk hp W.wMret ⟨trivial, trivial, rfl, trivial⟩
      ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
    · obtain ⟨hm, -, hpc⟩ := hl
      exact (mret_stop hp W hS hm hpc).mono fun _ h ↦ .inr h
    · obtain ⟨hm, hc, hpc⟩ := hl
      exact pushed _ _ (mret_pushed P hTr W hS hm hc hpc)
    · obtain ⟨hm, hc, hpc⟩ := hl
      refine (mret_grow P hTr W hG hS hm hc hpc).bind fun st2 h2 ↦ ?_
      rcases h2 with h2 | h2
      · exact pushed _ _ h2
      · exact .done _ (.inr h2)
  refine hA.walk hp W.wDrained ⟨rfl, trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  · obtain ⟨hm, hc, hpc⟩ := hl
    refine (drained_mret P hTr W hM hA hm hc hpc).bind fun st2 h2 ↦ ?_
    rcases h2 with h2 | h2
    · exact mret _ _ h2
    · exact .done _ (.inr h2)
  · obtain ⟨hm, hc, hpc⟩ := hl
    exact hdr _ _ (drained_hdr P hTr W hA hm hc hpc)

/-- **The row**: from the drain's start, the pending counts drained into the fixups, then the
row pushed to table `t`: the row's end with the table after the push (`qEnd`), or a stop entry. -/
theorem row_run {T : DT} (P : r.Loc) (hp : Placed code k) (hTr : r.T = T) (W : DW T)
    (hC : Callees T r.c.rt r.c.S) (hrl : r.nR < 2 ^ 32) {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At k (tagCut T) (r.qTag k) g st) :
    Eventually (step1 Host.exe)
      (fun st' ↦ (∃ g', r.At k (endCut T) r.qEnd g' st') ∨ AtStop st') st := by
  refine (drain_run P hTr hrl W.toD hp hC.fixup hA).bind fun st1 h1 ↦ ?_
  rcases h1 with ⟨g1, h1⟩ | h1
  · exact push_run P hp hTr W hC.malloc hC.chunks hrl h1
  · exact .done _ (.inr h1)

/-- **The row, its new chunk another way**: the drain (`DWD`), from the drain's end to the last
chunk's header or a stop entry by the table's own way (`mid`), then the row's push (`DWR`). -/
theorem row_runG {T : DT} (P : r.Loc) (hp : Placed code k) (hTr : r.T = T) (D : DWD T)
    (R : DWR T) (hF : GrowOneSpecFor fixupGrowOneSym 12 4 r.c.rt r.c.S) (hrl : r.nR < 2 ^ 32)
    (mid : ∀ g st, r.At k (drainedCut T) r.qDrained g st → Eventually (step1 Host.exe)
      (fun st' ↦ (∃ g', r.At k (hdrCut T) r.qHdr g' st') ∨ AtStop st') st)
    {g : Nat → BitVec 64} {st : MachineState} (hA : r.At k (tagCut T) (r.qTag k) g st) :
    Eventually (step1 Host.exe)
      (fun st' ↦ (∃ g', r.At k (endCut T) r.qEnd g' st') ∨ AtStop st') st := by
  refine (drain_run P hTr hrl D hp hF hA).bind fun st1 h1 ↦ ?_
  rcases h1 with ⟨g1, h1⟩ | h1
  · refine (mid _ _ h1).bind fun st2 h2 ↦ ?_
    rcases h2 with ⟨g2, h2⟩ | h2
    · exact hdr_run P hp hTr R hrl h2
    · exact .done _ (.inr h2)
  · exact .done _ (.inr h1)

/-- **The row's end**: the rows' tables in place for `sR`, table `t` replaced by the pushed one,
the handler's `OpStep` from its entry, one row pushed, its fields `fs` from the piece's entry
(`Src`). -/
theorem end_facts {T : DT} (P : r.Pre) {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At k (endCut T) r.qEnd g st) :
    ∃ b σc x, r.BaseOk b ∧ RowsAt σc st.data.dmem r.c.R r.sR.seg (Function.update r.c.rs r.t x) ∧
      OpStep r.c.rt (r.c.S + 8) r.c.σ r.c.sa r.c.h r.c.s r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh
        r.c.tb r.c.W (rowBlocks r.c.rs) σc b.h1 r.sR b.tb1
        (rowBlocks (Function.update r.c.rs r.t x)) r.c.m0 st.data ∧
      ∀ fs, r.Src fs → RowNew r.c.m0.dmem st.data.dmem r.c.rs (Function.update r.c.rs r.t x) r.t fs := by
  obtain ⟨-, -, b, σc, x, hb, H, hT, hcnt, hpost⟩ := hA.p
  obtain ⟨RA, OS⟩ := H.finish P hb hT hcnt
  exact ⟨b, σc, x, hb, RA, OS, fun _ hfs ↦
    (H.rowNew P hb hcnt hpost hfs).from_entry P.op.rows.tables P.rowByte⟩

/-- **The row's end from the piece's entry**: the rows' tables in place for `sR`, table `t`
replaced by the pushed one, the `OpStep` from the piece's entry (`Push.finishL`), and the new rows'
blocks apart from `TABLE`'s blocks there (`Push.tableApart`); one row pushed, its fields `fs` from the
piece's entry (`Src`). -/
theorem end_factsL {T : DT} (P : r.Loc) {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At k (endCut T) r.qEnd g st) :
    ∃ b σc x, r.BaseOk b ∧ RowsAt σc st.data.dmem r.c.R r.sR.seg (Function.update r.c.rs r.t x) ∧
      OpStep r.c.rt (r.c.S + 8) r.σ r.c.sa r.h r.s r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh r.tb
        (fun p ↦ scratchRet r.m (r.c.S + 8) p ∨ InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p)
        (rowBlocks r.c.rs) σc b.h1 r.sR b.tb1 (rowBlocks (Function.update r.c.rs r.t x)) r.m
        st.data ∧
      (∀ tb0, ∀ y ∈ rowBlocks (Function.update r.c.rs r.t x), ∀ z ∈ tableNew tb0 r.tb,
        Apart y.1 y.2 z.1 z.2) ∧
      ∀ fs, r.Src fs → RowNew r.m.dmem st.data.dmem r.c.rs (Function.update r.c.rs r.t x) r.t fs := by
  obtain ⟨-, -, b, σc, x, hb, H, hT, hcnt, hpost⟩ := hA.p
  obtain ⟨RA, OS⟩ := H.finishL P hb hT hcnt
  exact ⟨b, σc, x, hb, RA, OS, H.tableApart P hb, fun _ hfs ↦ H.rowNew P hb hcnt hpost hfs⟩

end DC

end

end ProverX64V3Clmul.Execute.SegWalk.RowKit
