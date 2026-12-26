module

public import ProverX64V3Clmul.Execute.SegWalk.Op
public import ProverX64V3Clmul.Execute.SegRun.Worker.OutRows

/-!
# What `walk::<Segment>`'s rows' tables hold (x86-64)

`RowsHold d rs l`: the tables `rs` hold the walk's rows `l` (`PassRow`) and no other, each table's in
order (`passRows`), the fields in place. It moves with the rows' bytes (`RowsHold.keep`, over
`RowsOld`) and takes a pushed row (`RowsHold.push`, over `RowNew`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun (passRows passRows_append)
open ProverX64V3Clmul.Execute.WalkMem (tableOf rowFields)
open ProverAsm.Model.Execute (PassRow)
open ProverAsm.Model.Trace (rowCounts)

@[expose] public section

/-- **The rows' tables `rs` hold the rows `l`** and no other: each table as many rows as `l` has on
it, each row's fields in place. -/
def RowsHold (d : DataMem) (rs : Nat → RowTable) (l : List PassRow) : Prop :=
  ∀ t < 6, (rs t).count = (passRows t l).length ∧
    ∀ i fs, (passRows t l)[i]? = some fs → ∀ f ∈ fs, f.1 + f.2.1 ≤ rowBytes t ∧
      WordAt d (rowAt (rs t) t i + BitVec.ofNat 64 f.1) f.2.1 f.2.2

/-- The fields a pass's row has. -/
def passFields (r : PassRow) : List (Nat × Nat × Nat) :=
  rowFields r.emit (rowCounts r.emit r.mc) (r.bc r.emit.pc.toNat)

end

public section

/-- A field of an old row, kept. -/
theorem RowsOld.field {d d' : DataMem} {rs rs' : Nat → RowTable} (h : RowsOld d d' rs rs') {t n : Nat}
    (ht : t < 6) (hn : n < (rs t).count) {o k v : Nat} (hle : o + k ≤ rowBytes t)
    (hw : WordAt d (rowAt (rs t) t n + BitVec.ofNat 64 o) k v) :
    WordAt d' (rowAt (rs' t) t n + BitVec.ofNat 64 o) k v := by
  obtain ⟨he, hb⟩ := h t ht n hn
  rw [he]
  refine hw.of_agree fun i hi ↦ ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hb _ (by omega)

/-- **The rows held where the rows' bytes are kept**, the counts the same. -/
theorem RowsHold.keep {d d' : DataMem} {rs rs' : Nat → RowTable} {l : List PassRow}
    (h : RowsHold d rs l) (hO : RowsOld d d' rs rs') (hc : ∀ t < 6, (rs' t).count = (rs t).count) :
    RowsHold d' rs' l := fun t ht ↦ by
  obtain ⟨h1, h2⟩ := h t ht
  refine ⟨(hc t ht).trans h1, fun i fs hi f hf ↦ ?_⟩
  obtain ⟨hle, hw⟩ := h2 i fs hi f hf
  exact ⟨hle, hO.field ht (by rw [h1]; exact (List.getElem?_eq_some_iff.1 hi).1) hle hw⟩

/-- **The rows held with one more**, pushed on its table. -/
theorem RowsHold.push {d d' : DataMem} {rs rs' : Nat → RowTable} {l : List PassRow} {r : PassRow}
    (h : RowsHold d rs l) (hN : RowNew d d' rs rs' (tableOf r.emit.ins) (passFields r)) :
    RowsHold d' rs' (l ++ [r]) := fun t ht ↦ by
  obtain ⟨h1, h2⟩ := h t ht
  have hc := hN.count t ht
  rw [passRows_append]
  have old : ∀ i fs, (passRows t l)[i]? = some fs → ∀ f ∈ fs, f.1 + f.2.1 ≤ rowBytes t ∧
      WordAt d' (rowAt (rs' t) t i + BitVec.ofNat 64 f.1) f.2.1 f.2.2 := fun i fs hi f hf ↦ by
    obtain ⟨hle, hw⟩ := h2 i fs hi f hf
    exact ⟨hle, hN.old.field ht (by rw [h1]; exact (List.getElem?_eq_some_iff.1 hi).1) hle hw⟩
  by_cases e : tableOf r.emit.ins = t
  · have hr : passRows t [r] = [passFields r] := by simp [passRows, passFields, e]
    rw [hr, hc, ite_eq_left e.symm, h1]
    refine ⟨by simp, fun i fs hi f hf ↦ ?_⟩
    rcases Nat.lt_trichotomy i (passRows t l).length with hlt | heq | hgt
    · rw [List.getElem?_append_left hlt] at hi
      exact old i fs hi f hf
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hi
      cases hi
      have hn := hN.new f hf
      rw [e, h1] at hn
      exact hn
    · rw [List.getElem?_eq_none (by simp; omega)] at hi
      cases hi
  · have hr : passRows t [r] = [] := by simp [passRows, e]
    rw [hr, hc, ite_eq_right (Ne.symm e), List.append_nil, h1]
    exact ⟨by simp, old⟩

/-- **No rows held** by empty tables. -/
theorem RowsHold.nil {d : DataMem} {rs : Nat → RowTable} (h : ∀ t < 6, (rs t).count = 0) :
    RowsHold d rs [] := fun t ht ↦
  ⟨by rw [h t ht]; rfl, fun i fs hi ↦ by simp [passRows] at hi⟩

end

end ProverX64V3Clmul.Execute.SegWalk
