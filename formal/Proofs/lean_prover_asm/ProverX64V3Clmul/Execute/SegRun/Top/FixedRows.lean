module

public import ProverX64V3Clmul.Execute.SegRun.Top.AppendedRows
public import ProverX64V3Clmul.Execute.SegRun.Top.SrcPcs
public import ProverX64V3Clmul.Execute.WalkMem.StepRows
public import ProverX64V3Clmul.Execute.SegRun.Worker.OutRows
public import ProverAsm.Model.Segments.SegCounts
import ProverAsm.Heavy

/-!
# The outputs' rows appended, from their fields at the call (x86-64)

`fixedRows`: a segment's rows on a table with the fixups' deltas and the counts' offsets. `rows_call`: at
`RowSet::append`'s call the outputs' rows are in place with their deltas but no offset, output `p`'s offsets
at `G.op p`, so the call's end is the steps' rows appended (`RowsAppended`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.WalkMem (RowsHdr RowsAt RowSetAt RowsAppended stepRows cntFields rowFields tableOf)
open ProverX64V3Clmul.Trace.Append (Tbl CallG AppendCallPre)
open ProverX64V3Clmul.Trace.Append.Body (TabOut rowsE)
open ProverX64V3Clmul.Execute.SegRun (passRows)
open ProverAsm.Model.Execute (PassRow)
open ProverAsm.Model.Trace (Emit countsOf)
open ProverAsm.Model.Segments (fixRow)

@[expose] public section

/-- **The rows `rs` on table `j`, made serial**: the fields of each, its reads increased by the deltas `D` of
their cells and its bytecode count by its pc's offset. -/
def fixedRows (j : Nat) (D off : Nat → Nat) (rs : List PassRow) : List (List (Nat × Nat × Nat)) :=
  ((rs.map (fixRow D off)).filter fun r ↦ tableOf r.emit.ins = j).map cntFields

end

public section

theorem fixedRows_eq (j : Nat) (D off : Nat → Nat) (rs : List PassRow) :
    fixedRows j D off rs = (rs.filter fun r ↦ tableOf r.emit.ins = j).map fun r ↦ cntFields (fixRow D off r) := by
  unfold fixedRows
  rw [List.filter_map, List.map_map]
  rfl

theorem fixedRows_length (j : Nat) (D off : Nat → Nat) (rs : List PassRow) :
    (fixedRows j D off rs).length = (passRows j rs).length := by
  rw [fixedRows_eq]
  unfold passRows
  rw [List.length_map, List.length_map]

/-- **A row's fields but its bytecode count do not depend on it**, and lie beside it in the row. -/
theorem rowFields_br {e : Emit} {tb : Tbl} (h : tableOf e.ins = tb.idx) {cs : List Nat}
    (hc : cs.length = countsOf e.ins) (b : Nat) :
    (tb.kind.brOff, 4, b) ∈ rowFields e cs b ∧ ∀ f ∈ rowFields e cs b, f = (tb.kind.brOff, 4, b) ∨
      (f.1 + f.2.1 ≤ tb.kind.size ∧ (f.1 + f.2.1 ≤ tb.kind.brOff ∨ tb.kind.brOff + 4 ≤ f.1) ∧
        ∀ b', f ∈ rowFields e cs b') := by
  unfold rowFields
  cases hi : e.ins <;> rw [hi] at h hc <;> cases tb <;> try exact absurd h (Nat.ne_of_beq_eq_false rfl)
  case keccak.kec =>
    have hc : cs.length = 30 := hc
    refine ⟨List.mem_append_right _ (by simp [Tbl.kind, RowKind.brOff]), fun f hf ↦ ?_⟩
    rcases List.mem_append.1 hf with h1 | h1
    · refine .inr ⟨?_, ?_, fun b' ↦ List.mem_append_left _ h1⟩ <;>
      · rcases List.mem_append.1 h1 with h1 | h1 <;>
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h1
          have := List.mem_range.1 hi
          simp only [Tbl.kind, RowKind.size, RowKind.brOff]
          omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl | rfl
      · exact .inr ⟨(by decide : 152 + 8 ≤ 176), .inl (by decide : 152 + 8 ≤ 168),
          fun b' ↦ List.mem_append_right _ (by simp)⟩
      · exact .inr ⟨(by decide : 160 + 4 ≤ 176), .inl (by decide : 160 + 4 ≤ 168),
          fun b' ↦ List.mem_append_right _ (by simp)⟩
      · exact .inr ⟨(by decide : 164 + 4 ≤ 176), .inl (by decide : 164 + 4 ≤ 168),
          fun b' ↦ List.mem_append_right _ (by simp)⟩
      · exact .inl rfl
  all_goals
    simp only [countsOf] at hc
    refine ⟨List.mem_append_right _ (by simp [hc, Tbl.kind, RowKind.brOff]), fun f hf ↦ ?_⟩
    rcases List.mem_append.1 hf with h1 | h1
    · refine .inr ⟨?_, ?_, fun b' ↦ List.mem_append_left _ h1⟩ <;>
      · rcases List.mem_append.1 h1 with h1 | h1
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl | rfl <;> simp only [Tbl.kind, RowKind.size, RowKind.brOff] <;> omega
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h1
          have := List.mem_range.1 hi
          simp only [Tbl.kind, RowKind.size, RowKind.brOff]
          omega
    · refine .inl ?_
      rw [List.mem_singleton.1 h1, hc]
      rfl

/-- **`RowSet::append`'s end is the steps' rows appended**, from the outputs' rows at the call (`hW`: their
deltas done, no offset) and their offsets (`hO`), where the steps' rows are the outputs', one after the other
(`hE`). -/
theorem rows_call [Kraken.Labels] {rt : Runtime} {S Sw Sd : Nat} {G : CallG} {m : MachineData}
    (h : AppendCallPre rt S Sw Sd G m) {rh : List RowsHdr} (hrs : RowSetAt m.dmem G.sf rh)
    {R : Nat → List PassRow} {D off : Nat → Nat → Nat} {hr : Tbl → Nat → RowsHdr}
    (hR : ∀ (tb : Tbl), ∀ p < G.P, RowsAt m.dmem (G.rs p + BitVec.ofNat 64 tb.H) (hr tb p)
      (passRows tb.idx (R p)).length)
    (hW : ∀ (tb : Tbl), ∀ p < G.P, ∀ (i : Nat) (fs : List (Nat × Nat × Nat)),
      (fixedRows tb.idx (D p) (fun _ ↦ 0) (R p))[i]? = some fs → ∀ f ∈ fs,
        WordAt m.dmem (WalkMem.rowAddr (hr tb p) tb.kind.size i + BitVec.ofNat 64 f.1) f.2.1 f.2.2)
    (hO : ∀ p < G.P, ∀ r ∈ R p, r.bc r.emit.pc.toNat + off p r.emit.pc.toNat < 2 ^ 32 ∧
      WordAt m.dmem (G.op p + BitVec.ofNat 64 (4 * r.emit.pc.toNat)) 4 (off p r.emit.pc.toNat))
    {es es' : List Emit}
    (hE : ∀ tb : Tbl, stepRows tb.idx es es' =
      (List.range G.P).flatMap fun p ↦ fixedRows tb.idx (D p) (off p) (R p))
    {hc : Tbl → VecHdr} {cp : Tbl → Nat → BitVec 64} {d' : DataMem}
    (hA : ∀ tb : Tbl, TabOut tb G m (hc tb) (cp tb) d') :
    RowsAppended m.dmem d' G.sf rh (appHdrs hc cp fun tb ↦ rowsE G tb) es es' := by
  refine rowsAppended_of h hrs (Fp := fun tb p ↦ fixedRows tb.idx (D p) (off p) (R p))
    (fun tb p hp ↦ by rw [fixedRows_length]; exact hR tb p hp) (fun tb p hp i fs hfs f hf ↦ ?_) hE hA
  rw [fixedRows_eq, List.getElem?_map] at hfs
  obtain ⟨r, hr', rfl⟩ := Option.map_eq_some_iff.1 hfs
  have hmem := List.mem_filter.1 (List.mem_of_getElem? hr')
  have ht : tableOf (fixRow (D p) (off p) r).emit.ins = tb.idx := of_decide_eq_true hmem.2
  have hW0 := hW tb p hp i (cntFields (fixRow (D p) (fun _ ↦ 0) r))
    (by rw [fixedRows_eq, List.getElem?_map, hr']; rfl)
  -- the two rows' fields differ in the bytecode count alone
  have hl : ((List.range (countsOf r.emit.ins)).map fun j ↦ (fixRow (D p) (off p) r).reads.getD j 0).length =
      countsOf r.emit.ins := by rw [List.length_map, List.length_range]
  have hB : (tb.kind.brOff, 4, r.bc r.emit.pc.toNat + 0) ∈ cntFields (fixRow (D p) (fun _ ↦ 0) r) :=
    (rowFields_br (e := r.emit) ht hl (r.bc r.emit.pc.toNat + 0)).1
  have hP : (tb.kind.pcOff, 4, r.emit.pc.toNat) ∈ cntFields (fixRow (D p) (fun _ ↦ 0) r) :=
    pc_mem_rowFields tb (e := r.emit) ht _ _
  rcases (rowFields_br (e := r.emit) ht hl (r.bc r.emit.pc.toNat + off p r.emit.pc.toNat)).2 f hf with
    rfl | ⟨h1, h2, h3⟩
  · refine .inr ⟨r.emit.pc.toNat, r.bc r.emit.pc.toNat, off p r.emit.pc.toNat, ?_, hW0 _ hP, hW0 _ hB,
      (hO p hp r hmem.1).2⟩
    rw [Nat.mod_eq_of_lt (hO p hp r hmem.1).1]
  · exact .inl ⟨h1, h2, hW0 f (h3 _)⟩

end

#guard_axioms rows_call

end ProverX64V3Clmul.Execute.SegRun.Top
