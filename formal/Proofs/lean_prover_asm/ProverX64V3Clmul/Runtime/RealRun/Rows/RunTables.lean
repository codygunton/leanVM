module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.Cb
public import ProverX64V3Clmul.Hints.Contract

/-!
# `FROBENIUS` and `TABLE` in a record, compared with the model's tables

- `frobB` (`frobenius_of`): `FrobeniusAt`, the three tables of 256 words.
- `gpowAtB` (`gpowAt_of`): `GPowAt`, a g-power table with the header that the memory has (`gpowHdr`); `builtB` (`built_of`): what `TableBuilt` says of values, at `TABLE`.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints
open ProverAsm.Model.Hints (GPow Index babyTable giantStep)

@[expose] public section

def readB64 (s : Stop) (a : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (wordVal s a 8)

/-- `f i` for each `i < n`. -/
def allUpTo (f : Nat → Bool) (n : Nat) : Bool := (List.range n).all f

/-- `VecHdrAt` of capacity `cap` and length `len`, at the pointer that the memory has. -/
def hdrAtB (s : Stop) (a cap : BitVec 64) (len : Nat) : Bool :=
  wordAtB s a 8 cap.toNat && wordAtB s (a + 8#64) 8 (readB64 s (a + 8#64)).toNat && wordAtB s (a + 16#64) 8 len && decide (len ≤ cap.toNat)

def indexHdr (s : Stop) (a : BitVec 64) : IndexHdr := ⟨readB64 s (a + 8#64), readB64 s (a + 24#64 + 8#64)⟩

def gpowHdr (s : Stop) (a : BitVec 64) : GPowHdr :=
  ⟨readB64 s a, readB64 s (a + 8#64), indexHdr s (a + BitVec.ofNat 64 indexOff), indexHdr s (a + BitVec.ofNat 64 coarseOff)⟩

/-- `IndexAt`. -/
def indexAtB (s : Stop) (a : BitVec 64) (t : Index) : Bool :=
  let n := t.slots.size; let h := indexHdr s a
  hdrAtB s a (BitVec.ofNat 64 n) n && hdrAtB s (a + 24#64) (BitVec.ofNat 64 n) n && wordAtB s (a + 48#64) 8 t.len &&
    allUpTo (fun i ↦ t.slots[i]?.all fun e ↦ wordAtB s (h.slots + BitVec.ofNat 64 (16 * i)) 8 e.1.lane.toNat && wordAtB s (h.slots + BitVec.ofNat 64 (16 * i) + 8#64) 4 e.2) n &&
    decide (t.tags.size = n) && bytesB s h.tags t.tags.toList

/-- `GPowAt`, at the header that the memory has. -/
def gpowAtB (s : Stop) (a : BitVec 64) (t : GPow) : Bool :=
  let h := gpowHdr s a
  hdrAtB s a h.cap t.strides.size && decide (h.cap ≠ 0) &&
    allUpTo (fun j ↦ t.strides[j]?.all fun x ↦ wordAtB s (h.strides + BitVec.ofNat 64 (8 * j)) 8 x.lane.toNat) t.strides.size &&
    indexAtB s (a + BitVec.ofNat 64 indexOff) t.index && indexAtB s (a + BitVec.ofNat 64 coarseOff) t.coarse && decide (t.first.size = 64) &&
    allUpTo (fun i ↦ t.first[i]?.all fun x ↦ wordAtB s (a + BitVec.ofNat 64 (firstOff + 8 * i)) 8 x.lane.toNat) t.first.size

section
variable [Kraken.Labels]

/-- `FROBENIUS`'s three tables. -/
def frobB (s : Stop) : Bool :=
  let a := addrOf Field.Inv.frobLabel
  allUpTo (fun j ↦ let v := Field.Frobenius.tableVec (ProverAsm.FieldE.frobeniusTable (Field.Inv.sqCount j))
    allUpTo (fun i ↦ v[i]?.all fun x ↦ wordAtG s (a + BitVec.ofNat 64 (2048 * j) + BitVec.ofNat 64 (8 * i)) x.toBitVec) 256) 3

/-- The values of a built `TABLE`. -/
def builtB (s : Stop) : Bool :=
  let a := addrOf tableLabel
  wordAtB s (a + BitVec.ofNat 64 onceOff) 4 0 && gpowAtB s a babyTable && wordAtB s (a + BitVec.ofNat 64 giantOff) 8 giantStep.lane.toNat

/-- `TABLE` is not built (its `Once` word is `3`), or built with the model's values. -/
def builtOrNotB (s : Stop) : Bool := wordAtB s (addrOf tableLabel + BitVec.ofNat 64 onceOff) 4 3 || builtB s
end

end

public section

variable {s : Stop} {a : BitVec 64}

theorem allUpTo_of {f : Nat → Bool} {n : Nat} (h : allUpTo f n = true) : ∀ i < n, f i = true := fun i hi ↦ List.all_eq_true.1 h i (List.mem_range.2 hi)

theorem frobenius_of [Kraken.Labels] (h : frobB s = true) : Field.Inv.FrobeniusAt s.data.dmem (addrOf Field.Inv.frobLabel) := fun j hj i hi ↦ by
  have := allUpTo_of (allUpTo_of h j hj) i hi
  rw [Vector.getElem?_eq_getElem hi, Option.all_some] at this
  exact wordAtG_of this

theorem hdrAt_of {cap : BitVec 64} {len : Nat} (h : hdrAtB s a cap len = true) : VecHdrAt s.data.dmem a ⟨cap, readB64 s (a + 8#64)⟩ len := by
  simp only [hdrAtB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨wordAt_of h.1.1.1, wordAt_of h.1.1.2, wordAt_of h.1.2, h.2⟩

theorem indexAt_of {t : Index} (h : indexAtB s a t = true) : IndexAt s.data.dmem a (indexHdr s a) t := by
  simp only [indexAtB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨hdrAt_of h1, hdrAt_of h2, wordAt_of h3, fun i hi ↦ ?_, h5, bytes_of h6⟩
  have := allUpTo_of h4 i hi
  rw [Array.getElem?_eq_getElem hi, Option.all_some, Bool.and_eq_true] at this
  exact ⟨wordAt_of this.1, wordAt_of this.2⟩

theorem gpowAt_of {t : GPow} (h : gpowAtB s a t = true) : GPowAt s.data.dmem a (gpowHdr s a) t := by
  simp only [gpowAtB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ⟨hdrAt_of h1, h2, fun j hj ↦ ?_, indexAt_of h4, indexAt_of h5, h6, fun i hi ↦ ?_⟩
  · have := allUpTo_of h3 j hj
    rw [Array.getElem?_eq_getElem hj, Option.all_some] at this
    exact wordAt_of this
  · have := allUpTo_of h7 i hi
    rw [Array.getElem?_eq_getElem hi, Option.all_some] at this
    exact wordAt_of this

theorem built_of [Kraken.Labels] (h : builtB s = true) : WordAt s.data.dmem (addrOf tableLabel + BitVec.ofNat 64 onceOff) 4 0 ∧
    GPowAt s.data.dmem (addrOf tableLabel) (gpowHdr s (addrOf tableLabel)) babyTable ∧
      WordAt s.data.dmem (addrOf tableLabel + BitVec.ofNat 64 giantOff) 8 giantStep.lane.toNat := by
  simp only [builtB, Bool.and_eq_true] at h
  exact ⟨wordAt_of h.1.1, gpowAt_of h.1.2, wordAt_of h.2⟩

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
