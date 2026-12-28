module

import ProverAsm.Heavy
public import ProverAsm.Model.Trace.Counts
public import ProverX64V3Clmul.Execute.SegRun.Worker.OutRows
public import ProverX64V3Clmul.Execute.WalkMem.RowChunkProof
public import ProverX64V3Clmul.Execute.WalkMem.RowsAppend

/-!
# A `RowSet`'s rows moved in memory (x86-64)

`RowSetHolds d rw rh F`: the `RowSet` at `rw`, of shape `rh`, holds the rows `F j` on each table `j` and no
other. `RowsHold` (the serial walk's steps) and `SegRun.OutRows` (a segment's passes) are its cases.
`RowSetHolds.move`: it moves with the `RowSet`'s 192 bytes, its blocks kept. `rowsAt_unique`: the bytes
fix a table's shape and its rows' number.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverX64V3Clmul.Hints (inRange_off)

open ProverAsm.Model.Trace (Emit rowCounts rowCounts_length countsOf)

@[expose] public section

/-- **The `RowSet` at `rw`, of shape `rh`, holds the rows `F j`** on each table `j`, and no other. -/
def RowSetHolds (d : DataMem) (rw : BitVec 64) (rh : List RowsHdr)
    (F : Nat → List (List (Nat × Nat × Nat))) : Prop :=
  rh.length = 6 ∧ ∀ j < 6,
    RowsAt d (rw + BitVec.ofNat 64 (32 * j)) (tableHdr rh j) (F j).length ∧
      ∀ i fs, (F j)[i]? = some fs → ∀ f ∈ fs,
        WordAt d (rowAddr (tableHdr rh j) (rowBytes.getD j 0) i + BitVec.ofNat 64 f.1) f.2.1 f.2.2

/-- A row's fields lie in the row. -/
theorem rowFields_le (e : Emit) (mc : Nat → Nat) (br : Nat) :
    ∀ f ∈ rowFields e (rowCounts e mc) br, f.1 + f.2.1 ≤ rowBytes.getD (tableOf e.ins) 0 := by
  intro f hf
  have hlen := rowCounts_length e mc
  have h30 : LeanVM.Protocol.Verifier.keccakCounts = 30 := rfl
  unfold rowFields at hf
  rw [hlen] at hf
  generalize rowCounts e mc = cs at hf
  cases hi : e.ins <;> rw [hi] at hf <;>
    simp only [countsOf, h30, List.mem_append, List.mem_map, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false] at hf <;>
    simp only [tableOf, rowBytes, List.getD_cons_zero, List.getD_cons_succ] <;>
    (repeat' refine Or.elim hf (fun hf ↦ ?_) fun hf ↦ ?_) <;>
    first
      | (subst hf; dsimp only; omega)
      | (refine Exists.elim hf fun i h ↦ ?_
         have hi := h.1
         rw [← h.2]
         dsimp only
         omega)

/-! ## One shape, from the bytes -/

theorem vecHdrAt_unique {d : DataMem} {a : BitVec 64} {h h' : VecHdr} {n n' : Nat} (H : VecHdrAt d a h n)
    (H' : VecHdrAt d a h' n') : h = h' ∧ n = n' := by
  obtain ⟨c, p⟩ := h
  obtain ⟨c', p'⟩ := h'
  have e1 := BitVec.eq_of_toNat_eq (H.1.2.symm.trans H'.1.2)
  have e2 := BitVec.eq_of_toNat_eq (H.2.1.2.symm.trans H'.2.1.2)
  dsimp only at e1 e2
  exact ⟨by rw [e1, e2], H.2.2.1.2.symm.trans H'.2.2.1.2⟩

theorem rowsAt_unique {d : DataMem} {a : BitVec 64} {h h' : RowsHdr} {n n' : Nat} (H : RowsAt d a h n)
    (H' : RowsAt d a h' n') : h = h' ∧ n = n' := by
  obtain ⟨o, cs⟩ := h
  obtain ⟨o', cs'⟩ := h'
  obtain ⟨eo, el⟩ := vecHdrAt_unique H.1 H'.1
  dsimp only at eo el
  subst eo
  refine ⟨?_, H.2.1.2.symm.trans H'.2.1.2⟩
  rw [List.ext_getElem el fun i h1 h2 ↦ (vecHdrAt_unique (H.2.2.2 i h1).2 (H'.2.2.2 i h2).2).1]

/-- A row's field's bytes are the row's. -/
theorem field_in {a : BitVec 64} {size o n k : Nat} (h : o + n ≤ size) (hk : k < n) :
    InRange a size (a + BitVec.ofNat 64 o + BitVec.ofNat 64 k) := inRange_off (by omega)

/-- **`RowSetHolds` moves** with the `RowSet`'s 192 bytes, its blocks kept; the fields lie in their rows. -/
theorem RowSetHolds.move {d d' : DataMem} {rw rw' : BitVec 64} {rh : List RowsHdr}
    {F : Nat → List (List (Nat × Nat × Nat))} (H : RowSetHolds d rw rh F)
    (hF : ∀ (j i : Nat) (fs : List (Nat × Nat × Nat)), (F j)[i]? = some fs → ∀ f ∈ fs, f.1 + f.2.1 ≤ rowBytes.getD j 0)
    (hrw : ∀ i < 192, d'.get? (rw' + BitVec.ofNat 64 i) = d.get? (rw + BitVec.ofNat 64 i))
    (hb : ∀ p, InRegions (rowSetBlocks rh) p → d'.get? p = d.get? p) : RowSetHolds d' rw' rh F := by
  obtain ⟨hl, H⟩ := H
  refine ⟨hl, fun j hj ↦ ?_⟩
  obtain ⟨hR, hV⟩ := H j hj
  have hR0 := hR
  obtain ⟨ho, hn, hlen, hch⟩ := hR
  have hout : ∀ p, InRegions ((tableHdr rh j).outer.block 24) p → d'.get? p = d.get? p := by
    rintro p ⟨b, hbm, hp⟩
    rw [tableHdr_eq hl hj] at hbm
    exact hb p ⟨b, mem_rowSetBlocks hl hj (List.mem_append_left _ hbm), hp⟩
  have hhd : ∀ o k, o + k < 32 → d'.get? (rw' + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 (o + k)) =
      d.get? (rw + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 (o + k)) := fun o k hk ↦ by
    rw [add_ofNat_ofNat, add_ofNat_ofNat]
    exact hrw _ (by omega)
  refine ⟨⟨VecHdrAt.of_shift ho fun i hi ↦ ?_, WordAt.of_shift hn fun i hi ↦ ?_, hlen, fun i hi ↦
    ⟨(hch i hi).1, VecHdrAt.of_shift (hch i hi).2 fun k hk ↦ ?_⟩⟩, fun i fs hi f hf ↦ ?_⟩
  · have := hhd 0 i (by omega)
    rwa [Nat.zero_add] at this
  · have := hhd 24 i (by omega)
    rwa [← add_ofNat_ofNat, ← add_ofNat_ofNat] at this
  · exact hout _ (VecHdr.inBlock (Nat.lt_of_lt_of_le hi ho.2.2.2) hk)
  · have hil : i < (F j).length := (List.getElem?_eq_some_iff.mp hi).1
    refine WordAt.of_shift (hV i fs hi f hf) fun k hk ↦ hb _ ?_
    obtain ⟨b, hbm, hp⟩ := row_block hR0 hil (field_in (hF j i fs hi f hf) hk)
    rw [tableHdr_eq hl hj] at hbm
    exact ⟨b, mem_rowSetBlocks hl hj (List.mem_append_right _ hbm), hp⟩

/-- A segment's rows' fields lie in their rows. -/
theorem passRows_le {j i : Nat} {rs : List ProverAsm.Model.Execute.PassRow} {fs : List (Nat × Nat × Nat)}
    (h : (SegRun.passRows j rs)[i]? = some fs) : ∀ f ∈ fs, f.1 + f.2.1 ≤ rowBytes.getD j 0 := by
  have hm := List.mem_of_getElem? h
  unfold SegRun.passRows at hm
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
  have ht : tableOf r.emit.ins = j := by simpa using (List.mem_filter.mp hr).2
  rw [← ht]
  exact rowFields_le _ _ _

/-- **A segment's rows move** with the `RowSet`'s 192 bytes, its blocks kept. -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.RowsRan.move {T : Type} [ProverAsm.Model.Execute.GPowTable T]
    [ProverAsm.Model.Segments.SharedGPowTable T] {plan : ProverAsm.Model.Execute.Plan}
    {stop : ProverAsm.Model.Segments.Stop}
    {x : ProverAsm.Model.Execute.WalkState T × ProverAsm.Model.Segments.SegOut} {rw rw' : BitVec 64}
    {bl : List Region} {d d' : DataMem} (H : SegRun.RowsRan plan stop x rw bl d)
    (hrw : ∀ i < 192, d'.get? (rw' + BitVec.ofNat 64 i) = d.get? (rw + BitVec.ofNat 64 i))
    (hb : ∀ p, InRegions bl p → d'.get? p = d.get? p) : SegRun.RowsRan plan stop x rw' bl d' :=
  fun prog hp ↦
    let ⟨rs, rh, h1, h2, h3⟩ := H prog hp
    ⟨rs, rh, h1, RowSetHolds.move (F := fun j ↦ SegRun.passRows j rs) h2 (fun _ _ _ hi ↦ passRows_le hi) hrw
      fun p ⟨b, hbm, hin⟩ ↦ hb p ⟨b, h3.1.subset hbm, hin⟩, h3⟩

end

end ProverX64V3Clmul.Execute.WalkMem
