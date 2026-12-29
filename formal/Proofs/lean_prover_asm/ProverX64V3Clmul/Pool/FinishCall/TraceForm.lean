module

public import ProverX64V3Clmul.Pool.FinishCall.FinishRows
public import ProverX64V3Clmul.Trace.Append.Body.TraceForm
import ProverAsm.Heavy

/-!
# The run's tables after `finish` are the build's (x86-64)

`LeftOff.tables`: once `finish` has appended the outputs' rows, the six tables of the run's `RowSet` are `Contract.Layout`'s
(`RowsAt`), their blocks are the first of `traceBlocks`, and their chunks have the form (`RowSetForm`) that the next `finish`
asks for.

It is CONDITIONAL on `RowSetForm` at `L567`. The run's `RowSet` starts empty (`RowSet::new`, `ChunksForm.empty`); then `finish`
appends to it (`LeftOff.tables`), and the serial steps push rows (`Rows::push`: `Vec::with_capacity(1 << 14)` at each full chunk).
NOTHING ON THIS BASE SAYS WHAT A SERIAL PUSH LEAVES IN MEMORY; its producer is the proof of `execute_once`'s arms.
-/

namespace ProverX64V3Clmul.Pool.FinishCall.FinG

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.Commit (off)
open ProverAsm.Contract.Layout (XrowAt SrowAt DrowAt JrowAt KrowAt RowsAt ownedBlock traceBlocks)
open ProverX64V3Clmul.Trace.Append (Tbl chunksOf AppendCallPre)
open ProverX64V3Clmul.Trace.Append.Body (ChunksForm rowsE outBlk tablesAt_of_out traceBlocks_of_out)

@[expose] public section

/-- **The chunks of the run's `RowSet`** have the form that the build reads, in memory `d`. -/
def RowSetForm (F : FinG) (d : DataMem) : Prop :=
  ∀ tb : Tbl, ChunksForm d (F.A.hc0 tb) (F.A.cp0 tb) (F.A.c0 tb) (F.A.start tb)

end

public section

variable [Kraken.Labels] {F : FinG} {rt : Runtime} {σ2 σ' σ : RtState} {l2 l : Nat → BitVec 64 × Nat}
  {m2 d1 dS d : DataMem} {hh : VecHdr} {pp : BitVec 64} {m : MachineData} {D : List (BitVec 64 × Nat)}
  {W : BitVec 64 → Prop} {sb : BitVec 64 → Prop} {rs : BitVec 64}

/-- **The form at `RowSet::append`'s call is `L567`'s**: no pass writes the `RowSet`'s blocks. -/
theorem Here.form (H : F.Here rt σ2 l2 m2 d1 dS σ' hh pp m) (e : F.FinEntry) (hx : F.FixPre sb) (hc : F.CntPre rs)
    (f : F.RowSetForm F.d) : F.RowSetForm m.dmem := fun tb ↦ by
  have hp := H.pre
  refine (f tb).of_agree (hp.rows.c0cap tb) (hp.rows.cap63 tb) fun q hq ↦ ?_
  have h0 : (F.A.hc0 tb).cap ≠ 0 := fun h0 ↦ by
    rw [h0] at hq
    unfold InRange at hq
    simp at hq
  exact H.sf_same e hx hc (b := ((F.A.hc0 tb).ptr, 24 * (F.A.hc0 tb).cap.toNat))
    (List.mem_flatMap.mpr ⟨tb, Tbl.mem_all tb, List.mem_append_left _ (by
      simp only [VecHdr.block, h0, ↓reduceIte, List.mem_singleton])⟩) hq

/-- **The six tables that `finish` leaves**, holding the rows `t` in the readers' terms (`RowSetIn`, which `LeftOff.rows` gives):
`TraceAt`'s six tables; the trace's blocks, each table's `outBlk` in order and then the bytecode counts'; and each
table's chunks
in the form again, for the rows that it now has. -/
theorem LeftOff.tables {S Sw Sd : Nat} (hS : AppendCallPre rt S Sw Sd (F.callG m2 l2 σ' pp) m)
    (w : F.LeftOff rt l2 m2 σ' pp m D W σ l d) (f : F.RowSetForm m.dmem) {t : ProverAsm.Model.Witness.Tables.Trace}
    (hR : RowSetIn d F.rows t) :
    (RowsAt 24 XrowAt d F.rows t.xor ∧ RowsAt 24 XrowAt d (off F.rows 32) t.mul ∧
      RowsAt 16 SrowAt d (off F.rows 64) t.set ∧ RowsAt 24 DrowAt d (off F.rows 96) t.deref ∧
      RowsAt 24 JrowAt d (off F.rows 128) t.jump ∧ RowsAt 176 KrowAt d (off F.rows 160) t.keccak) ∧
    ∃ (hc : Tbl → VecHdr) (cp : Tbl → Nat → BitVec 64),
      traceBlocks d F.rows = Tbl.all.flatMap (fun tb ↦ outBlk tb (F.callG m2 l2 σ' pp) (hc tb) (cp tb)) ++
        ownedBlock d (off F.rows 192) 4 ∧
      ∀ tb, ChunksForm d (hc tb) (cp tb) (chunksOf (rowsE (F.callG m2 l2 σ' pp) tb)) (rowsE (F.callG m2 l2 σ' pp) tb) := by
  obtain ⟨hc, cp, hf, -⟩ := w.fin
  exact ⟨tablesAt_of_out (C := F.callG m2 l2 σ' pp) (fun tb ↦ (hf tb).out) f hS.sfNw hR.xor hR.mul hR.set hR.deref hR.jump
      hR.keccak, hc, cp, traceBlocks_of_out (C := F.callG m2 l2 σ' pp) (fun tb ↦ (hf tb).out) f,
    fun tb ↦ (hf tb).out.form (f tb)⟩

end

end ProverX64V3Clmul.Pool.FinishCall.FinG

#guard_axioms ProverX64V3Clmul.Pool.FinishCall.FinG.Here.form
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.FinG.LeftOff.tables
