module

public import ProverX64V3Clmul.Runtime.RealRun.BuildState
public import ProverX64V3Clmul.Runtime.RealRun.Input
public import ProverAsm.Contract.Prove.ArgsFoot

/-!
# The checks of the build's arguments give `BuildArgs.At`

`at_of`: the checks of the execution, the program, the steps' lanes and the layout give `BuildArgs.At` for `buildArgsOf`. The values are the stop's own words, so mapped bytes are enough
(`wordAt_val`, `usizeAt_val`, `kBytes_val`). `values_of` has the facts of the values: the counts below the span and the counters, the rows within the heights, the layout's sizes.
This module is not in the program `realrun`: its imports are proofs.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier
open ProverAsm.Statement.Commit (off UsizeAt VecAt)
open ProverAsm.Contract.Layout ProverAsm.Contract.Bus.Callees
open ProverAsm.Model.Layout (Coord Block LayoutRs)

public section

variable {s : Stop}

/-! ## Words and parts -/

theorem off_off (a : BitVec 64) (x y : Nat) : off (off a x) y = off a (x + y) := by
  rw [off, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem mapped_sub {d : DataMem} {a : BitVec 64} {n o k : Nat} (h : Mapped d a n) (hk : o + k ≤ n) : Mapped d (off a o) k := fun i hi ↦ by
  have := h (o + i) (by omega)
  rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this

theorem mapped_pre {d : DataMem} {a : BitVec 64} {n k : Nat} (h : Mapped d a n) (hk : k ≤ n) : Mapped d a k := fun i hi ↦ h i (by omega)

theorem noWrap_sub {a : BitVec 64} {n o k : Nat} (h : NoWrap a n) (hk : o + k ≤ n) : NoWrap (off a o) k := by
  unfold NoWrap at h ⊢
  rw [off, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := Nat.mod_le (a.toNat + o % 2 ^ 64) (2 ^ 64)
  have := Nat.mod_le o (2 ^ 64)
  omega

theorem wordAt_val (hf : fits s.dataRegions = true) {a : BitVec 64} {n : Nat} (h : Mapped s.data.dmem a n) : WordAt s.data.dmem a n (wordVal s a n) :=
  ⟨h, wordOf_data hf a n⟩

theorem wordVal_lt (hf : fits s.dataRegions = true) (a : BitVec 64) : wordVal s a 8 < 2 ^ 64 := by
  rw [← wordOf_data hf]
  exact ProverAsm.Commit.X64.LeafHash.wordOf_lt _ a le_rfl

theorem usizeAt_val (hf : fits s.dataRegions = true) {a : BitVec 64} (h : Mapped s.data.dmem a 8) : UsizeAt s.data.dmem a (usizeOf s a) :=
  ProverAsm.Bus.X64.usizeAt_of_wordAt (wordAt_val hf h) (wordVal_lt hf a)

theorem ptrAt_val (hf : fits s.dataRegions = true) {a : BitVec 64} (h : Mapped s.data.dmem a 8) : UsizeAt s.data.dmem a (BitVec.ofNat 64 (wordVal s a 8)).toNat := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (wordVal_lt hf a)]
  exact usizeAt_val hf h

theorem laneAt_val (hf : fits s.dataRegions = true) {a : BitVec 64} (h : Mapped s.data.dmem a 8) :
    WordAt s.data.dmem a 8 (UInt64.ofNat (wordVal s a 8)).toNat := by
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (wordVal_lt hf a)]
  exact wordAt_val hf h

theorem kBytes_val (hf : fits s.dataRegions = true) {a : BitVec 64} (h : Mapped s.data.dmem a 8) : BytesAt s.data.dmem a (kOf s a).toBytes := (usizeAt_val hf h).2

theorem bytesAt_app {d : DataMem} {a : BitVec 64} {xs ys : List UInt8} {n : Nat} (hx : BytesAt d a xs) (hl : xs.length = n) (hy : BytesAt d (off a n) ys) :
    BytesAt d a (xs ++ ys) := fun i hi ↦ by
  subst hl
  by_cases h : i < xs.length
  · rw [List.getElem_append_left h]; exact hx i h
  · rw [List.getElem_append_right (by omega)]
    have := hy (i - xs.length) (by simp at hi; omega)
    rwa [off, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' (by omega)] at this

theorem eBytes_val (hf : fits s.dataRegions = true) {a : BitVec 64} (h : Mapped s.data.dmem a 24) : BytesAt s.data.dmem a (eAt s a).toBytes := by
  have k : ∀ x : K, x.toBytes.length = 8 := fun x ↦ by simp [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]
  refine bytesAt_app (n := 16) (bytesAt_app (n := 8) (kBytes_val hf (mapped_pre h (by decide))) (k _) (kBytes_val hf (mapped_sub h (by decide)))) ?_
    (kBytes_val hf (mapped_sub h (by decide)))
  rw [List.length_append, k, k]

theorem allBelow_of {f : Nat → Bool} {n : Nat} (h : allBelow f n = true) {i : Nat} (hi : i < n) : f i = true := allBelow_iff.mp h i hi

/-- A `Vec` in a mapped header has its buffer and length there. -/
theorem vecPtr_of {d : DataMem} {a p q : BitVec 64} {n k : Nat} (h : VecAt d a p n) (hq : UsizeAt d (off a 8) q.toNat) (hk : UsizeAt d (off a 16) k) : p = q ∧ n = k := by
  obtain ⟨_, -, h1, h2, -⟩ := h
  exact ⟨BitVec.eq_of_toNat_eq ((wordOf_usizeAt h1).symm.trans (wordOf_usizeAt hq)), (wordOf_usizeAt h2).symm.trans (wordOf_usizeAt hk)⟩

/-! ## The execution -/

theorem page_size (q : BitVec 64) (n : Nat) : (pageOf s q n).size = n := Array.size_ofFn

theorem page_get {q : BitVec 64} {n i : Nat} (hi : i < n) (c : ProverAsm.Model.Witness.Columns.Cell) : (pageOf s q n).getD i c = cellOf s (off q (32 * i)) := by
  unfold pageOf
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hi, Option.getD_some]

theorem page_of {e : BitVec 64} {p : Nat} (hp : p < usizeOf s (off e 16)) : (memOf s e).pages[p]? = some (pageOf s (pagesOf s e p) (2 ^ 16)) := by
  unfold memOf
  rw [Array.getElem?_ofFn, dite_eq_left hp]

theorem cells_of {e : BitVec 64} (h : cellsB s e = true) (hm : Mapped s.data.dmem e 296) : CellsAt s.data.dmem e (memOf s e) (pagesOf s e) (vecPtr s e) := by
  simp only [cellsB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hf := fits_of_mapped h4
  have hs : (memOf s e).pages.size = usizeOf s (off e 16) := Array.size_ofFn
  refine ⟨noWrap_of h1, usizeAt_val hf (mapped_sub hm (by decide)), by rw [hs]; exact vecAt_of h2, by rw [hs]; exact noWrap_of h3, fun p hp ↦ ?_⟩
  rw [hs] at hp
  have hb := allBelow_of h5 hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨h0, hn⟩, hq⟩ := hb
  have hq := mappedAt_of hq
  have e1 : (memOf s e).pages[p]'(by rw [hs]; exact hp) = pageOf s (pagesOf s e p) (2 ^ 16) := Option.some.inj (by
    rw [← Array.getElem?_eq_getElem]; exact page_of hp)
  rw [e1]
  refine ⟨page_size _ _, ptrAt_val hf (mapped_sub (mappedAt_of h4) (by omega)), fun hx ↦ h0 (BitVec.eq_of_toNat_eq (by rw [hx]; rfl)), noWrap_of hn, fun i hi ↦ ?_⟩
  have hc : Mapped s.data.dmem (off (pagesOf s e p) (32 * i)) 32 := mapped_sub hq (by omega)
  rw [page_get hi]
  exact ⟨eBytes_val hf (mapped_pre hc (by decide)), wordAt_val hf (mapped_sub hc (by decide))⟩

/-- **The rows at `a`**, for a row that its `size` mapped bytes give. -/
theorem rowsOf_size {α : Type} (size : Nat) (row : BitVec 64 → α) (a : BitVec 64) : (rowsOf s size row a).size = usizeOf s (off a 24) := Array.size_ofFn

theorem rows_of {α : Type} {size : Nat} {rowAt : DataMem → BitVec 64 → α → Prop} {row : BitVec 64 → α}
    (hrow : ∀ a, Mapped s.data.dmem a size → rowAt s.data.dmem a (row a)) {a : BitVec 64} (h : rowsB s a size = true) :
    RowsAt size rowAt s.data.dmem a (rowsOf s size row a) := by
  simp only [rowsB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hf := fits_of_mapped h2
  have hz := rowsOf_size (s := s) size row a
  refine ⟨noWrap_of h1, by rw [hz]; exact usizeAt_val hf (mapped_sub (mappedAt_of h2) (by decide)), _, _, vecAt_of h3, fun i hi ↦ ?_⟩
  rw [hz] at hi
  have hb := allBelow_of h5 (i := i / 2 ^ 14) (by omega)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩ := hb
  have hl : i % 2 ^ 14 < usizeOf s (off (off (vecPtr s a) (24 * (i / 2 ^ 14))) 16) := by omega
  have hm : size * (i % 2 ^ 14) + size ≤ size * usizeOf s (off (off (vecPtr s a) (24 * (i / 2 ^ 14))) 16) := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hl
  refine ⟨by omega, noWrap_of b1, _, _, vecAt_of b2, hl, noWrap_sub (noWrap_of b4) hm, ?_⟩
  have e1 : (rowsOf s size row a)[i]'(by rw [hz]; exact hi) = row (rowPtr s a size i) := by unfold rowsOf; exact Array.getElem_ofFn _
  rw [e1]
  exact hrow _ (mapped_sub (mappedAt_of b5) hm)

theorem u32_val (hf : fits s.dataRegions = true) {a : BitVec 64} {n o : Nat} (h : Mapped s.data.dmem a n) (ho : o + 4 ≤ n) : U32At s.data.dmem (off a o) (u32Of s (off a o)) :=
  wordAt_val hf (mapped_sub h ho)

theorem u32_val0 (hf : fits s.dataRegions = true) {a : BitVec 64} {n : Nat} (h : Mapped s.data.dmem a n) (ho : 4 ≤ n) : U32At s.data.dmem a (u32Of s a) :=
  wordAt_val hf (mapped_pre h ho)

theorem xrow_val (hf : fits s.dataRegions = true) (a : BitVec 64) (h : Mapped s.data.dmem a 24) : XrowAt s.data.dmem a (xrowOf s a) :=
  ⟨u32_val0 hf h (by decide), u32_val hf h (by decide), u32_val hf h (by decide), u32_val hf h (by decide), u32_val hf h (by decide), u32_val hf h (by decide)⟩

theorem srow_val (hf : fits s.dataRegions = true) (a : BitVec 64) (h : Mapped s.data.dmem a 16) : SrowAt s.data.dmem a (srowOf s a) :=
  ⟨u32_val0 hf h (by decide), u32_val hf h (by decide), u32_val hf h (by decide), u32_val hf h (by decide)⟩

theorem drow_val (hf : fits s.dataRegions = true) (a : BitVec 64) (h : Mapped s.data.dmem a 24) : DrowAt s.data.dmem a (drowOf s a) :=
  ⟨u32_val0 hf h (by decide), u32_val hf h (by decide), u32_val hf h (by decide), u32_val hf h (by decide), u32_val hf h (by decide), u32_val hf h (by decide)⟩

theorem jrow_val (hf : fits s.dataRegions = true) (a : BitVec 64) (h : Mapped s.data.dmem a 24) : JrowAt s.data.dmem a (jrowOf s a) :=
  ⟨u32_val0 hf h (by decide), u32_val hf h (by decide), u32_val hf h (by decide), u32_val hf h (by decide), u32_val hf h (by decide), u32_val hf h (by decide)⟩

theorem krow_val (hf : fits s.dataRegions = true) (a : BitVec 64) (h : Mapped s.data.dmem a 176) : KrowAt s.data.dmem a (krowOf s a) := by
  refine ⟨Array.size_ofFn, fun j hj ↦ ?_, Array.size_ofFn, fun j hj ↦ ?_, laneAt_val hf (mapped_sub h (by decide)), u32_val hf h (by decide), u32_val hf h (by decide), u32_val hf h (by decide)⟩
  · have e1 : (krowOf s a).placed.getD j 0 = UInt64.ofNat (wordVal s (off a (8 * j)) 8) := by
      show (Array.ofFn (n := 4) fun j ↦ UInt64.ofNat (wordVal s (off a (8 * j)) 8)).getD j 0 = _
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hj, Option.getD_some]
    rw [e1]
    exact laneAt_val hf (mapped_sub h (by omega))
  · have e1 : (krowOf s a).r.getD j 0 = u32Of s (off a (32 + 4 * j)) := by
      show (Array.ofFn (n := 30) fun j ↦ u32Of s (off a (32 + 4 * j))).getD j 0 = _
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hj, Option.getD_some]
    rw [e1]
    exact u32_val hf h (by omega)

theorem vec32_of {a : BitVec 64} (h : vec32B s a = true) : Vec32At s.data.dmem a (vecPtr s a) (usizeOf s (off a 16)) ∧ Mapped s.data.dmem (vecPtr s a) (4 * usizeOf s (off a 16)) := by
  simp only [vec32B, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have hf := fits_of_mapped h1
  have h1 := mappedAt_of h1
  exact ⟨⟨_, usizeAt_val hf (mapped_pre h1 (by decide)), ptrAt_val hf (mapped_sub h1 (by decide)), usizeAt_val hf (mapped_sub h1 (by decide)), h2, h3, h4, h5⟩, mappedAt_of h6⟩

theorem execAt_of {L : LayoutRs} {I : BitVec 64 → Prop} (h : execAtB s s.execPtr = true) : ExecAt s.data.dmem s.execPtr (buildArgsOf s L I) := by
  simp only [execAtB, tableRowsAt, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, r1, r2, r3, r4, r5, r6⟩, h5⟩ := h
  have hf := fits_of_mapped h1
  have hm := mappedAt_of h1
  have w : ∀ {o}, o + 8 ≤ 296 → UsizeAt s.data.dmem (off s.execPtr o) (usizeOf s (off s.execPtr o)) := fun ho ↦ usizeAt_val hf (mapped_sub hm ho)
  have hp : UsizeAt s.data.dmem (off s.execPtr 40) (vecPtr s (off s.execPtr 32)).toNat := by
    have := ptrAt_val hf (mapped_sub hm (o := 40) (k := 8) (by decide))
    rw [← off_off _ 32 8] at this ⊢
    exact this
  obtain ⟨v1, v2⟩ := vec32_of h5
  refine ⟨cells_of h2 hm, usizeAt_val hf (mapped_pre hm (by decide)), w (by decide), hp, usizeAt_of h3, ?_, w (by decide), w (by decide)⟩
  rw [off_off] at r2 r3 r4 r5 r6
  refine ⟨rows_of (xrow_val hf) r1, ?_, ?_, ?_, ?_, ?_, ⟨vecPtr s (off s.execPtr 248), ?_, fun i hi ↦ ?_⟩, ?_⟩
  · rw [off_off]
    show RowsAt _ _ _ _ (rowsOf s 24 (xrowOf s) (off (off s.execPtr 56) 32))
    rw [off_off]; exact rows_of (xrow_val hf) r2
  · show RowsAt _ _ _ _ (rowsOf s 16 (srowOf s) (off (off s.execPtr 56) 64))
    rw [off_off]; exact rows_of (srow_val hf) r3
  · show RowsAt _ _ _ _ (rowsOf s 24 (drowOf s) (off (off s.execPtr 56) 96))
    rw [off_off]; exact rows_of (drow_val hf) r4
  · show RowsAt _ _ _ _ (rowsOf s 24 (jrowOf s) (off (off s.execPtr 56) 128))
    rw [off_off]; exact rows_of (jrow_val hf) r5
  · show RowsAt _ _ _ _ (rowsOf s 176 (krowOf s) (off (off s.execPtr 56) 160))
    rw [off_off]; exact rows_of (krow_val hf) r6
  · have e1 : (buildArgsOf s L I).bytecodeCount.size = usizeOf s (off s.execPtr 264) := Array.size_ofFn
    rw [e1, off_off]
    rwa [off_off] at v1
  · have e1 : (buildArgsOf s L I).bytecodeCount.size = usizeOf s (off s.execPtr 264) := Array.size_ofFn
    have e2 : (buildArgsOf s L I).bytecodeCount[i] = u32Of s (off (vecPtr s (off s.execPtr 248)) (4 * i)) := by unfold buildArgsOf; exact Array.getElem_ofFn _
    rw [e1] at hi
    rw [e2]
    rw [off_off] at v2
    exact u32_val hf v2 (show 4 * i + 4 ≤ 4 * usizeOf s (off s.execPtr 264) by omega)
  · rw [off_off]
    exact w (by decide)

/-! ## The program and the lanes -/

theorem flags_of {a : BitVec 64} {f : KeccakFlags} (h : BytesAt s.data.dmem a (flagBytesOf f)) : KeccakFlagsAt s.data.dmem a f := by
  refine ⟨(bytesAt_append h).1, ?_⟩
  have h2 := (bytesAt_append h).2
  cases hp : f.place <;> rw [hp] at h2 <;> exact h2

theorem opAt_val (hf : fits s.dataRegions = true) {a : BitVec 64} (hm : Mapped s.data.dmem a 48) (hn : NoWrap a 48) {op : ProverAsm.Model.Witness.Tables.Op}
    (ho : opOf s a = op) (h : BytesAt s.data.dmem a (opHead op)) : OpAt s.data.dmem a op := by
  refine ⟨hm, hn, ?_⟩
  have u : ∀ {o}, o + 4 ≤ 48 → U32At s.data.dmem (off a o) (u32Of s (off a o)) := fun h ↦ u32_val hf hm h
  unfold opOf at ho
  simp only at ho
  split at ho <;> subst ho
  · exact ⟨h, u (by decide), u (by decide), u (by decide)⟩
  · exact ⟨h, u (by decide), u (by decide), u (by decide)⟩
  · exact ⟨h, u (by decide), eBytes_val hf (mapped_sub hm (by decide))⟩
  · exact ⟨h, u (by decide), u (by decide), u (by decide)⟩
  · exact ⟨h, u (by decide), u (by decide), u (by decide)⟩
  · have h' : BytesAt s.data.dmem a ([5] ++ flagBytesOf (flagsOf s (off a 1))) := h
    exact ⟨(bytesAt_append h').1, flags_of (bytesAt_append h').2, fun j ↦ u (by have := j.isLt; omega), u (by decide), u (by decide), u (by decide), u (by decide),
      fun j ↦ u (by have := j.isLt; omega)⟩

theorem progAt_of {a : BitVec 64} (h : progAtB s a = true) : ProgAt s.data.dmem a (progOf s a) := by
  simp only [progAtB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hf := fits_of_mapped h3
  have hz : (progOf s a).size = usizeOf s (off a 16) := Array.size_ofFn
  refine ⟨vecPtr s a, by rw [hz]; exact vecAt_of h1, fun i hi ↦ ?_⟩
  have e1 : (progOf s a)[i] = opOf s (off (vecPtr s a) (48 * i)) := by unfold progOf; exact Array.getElem_ofFn _
  rw [hz] at hi
  rw [e1]
  exact opAt_val hf (mapped_sub (mappedAt_of h3) (by omega)) (noWrap_sub (noWrap_of h2) (by omega)) rfl (bytes_of (allBelow_of h4 hi))

theorem blocksAt_of {a : BitVec 64} (h : blocksAtB s a = true) : BlocksAt s.data.dmem a (vecPtr s a) (blocksOf s a) := by
  simp only [blocksAtB, Bool.and_eq_true] at h
  have hf := fits_of_mapped h.2
  have hz : (blocksOf s a).size = usizeOf s (off a 16) := Array.size_ofFn
  refine ⟨by rw [hz]; exact vecAt_of h.1, fun x hx l hl ↦ ?_⟩
  have e1 : (blocksOf s a)[x][l] = UInt64.ofNat (wordVal s (off (vecPtr s a) (200 * x + 8 * l)) 8) := by
    simp only [blocksOf, Array.getElem_ofFn, Vector.getElem_ofFn]
  rw [hz] at hx
  rw [e1]
  exact laneAt_val hf (mapped_sub (mappedAt_of h.2) (by omega))

/-! ## The layout -/

mutual

theorem lcoord_of : ∀ {a : BitVec 64} {c : Coord}, lcoordB s a c = true → LCoordAt s.data.dmem a c
  | _, .const _, h => by
    simp only [lcoordB, Bool.and_eq_true] at h; rw [LCoordAt]; exact ⟨usizeAt_of h.1, bytes_of h.2⟩
  | _, .col _, h => by
    simp only [lcoordB, Bool.and_eq_true] at h; rw [LCoordAt]; exact ⟨usizeAt_of h.1, usizeAt_of h.2⟩
  | _, .scaled _ _, h => by
    simp only [lcoordB, Bool.and_eq_true] at h; rw [LCoordAt]; exact ⟨usizeAt_of h.1.1, usizeAt_of h.1.2, bytes_of h.2⟩
  | _, .prod _ _ _, h => by
    simp only [lcoordB, Bool.and_eq_true] at h; rw [LCoordAt]; exact ⟨usizeAt_of h.1.1.1, usizeAt_of h.1.1.2, usizeAt_of h.1.2, bytes_of h.2⟩
  | _, .index, h => by
    simp only [lcoordB] at h; rw [LCoordAt]; exact usizeAt_of h
  | _, .pub _, h => by
    simp only [lcoordB, Bool.and_eq_true] at h; rw [LCoordAt]; exact ⟨usizeAt_of h.1, usizeAt_of h.2⟩
  | _, .sum _, h => by
    simp only [lcoordB, Bool.and_eq_true] at h; rw [LCoordAt]; exact ⟨usizeAt_of h.1.1, _, vecAt_of h.1.2, lcoords_of h.2⟩

theorem lcoords_of : ∀ {p : BitVec 64} {cs : List Coord}, lcoordsB s p cs = true → LCoordsAt s.data.dmem p cs
  | _, [], _ => by rw [LCoordsAt]; trivial
  | _, _ :: _, h => by
    simp only [lcoordsB, Bool.and_eq_true] at h; rw [LCoordsAt]; exact ⟨lcoord_of h.1, lcoords_of h.2⟩

end

theorem lblocksFrom_of {p : BitVec 64} : ∀ {bs : List Block} {k : Nat}, lblocksFrom s p k bs = true → ∀ i (h : i < bs.length),
    (∃ q, VecAt s.data.dmem (off p (40 * (k + i))) q bs[i].coords.length ∧ LCoordsAt s.data.dmem q bs[i].coords) ∧
      UsizeAt s.data.dmem (off p (40 * (k + i) + 24)) bs[i].kappa ∧ UsizeAt s.data.dmem (off p (40 * (k + i) + 32)) bs[i].rows
  | [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | b :: bs, k, hb, i, hi => by
    simp only [lblocksFrom, Bool.and_eq_true] at hb
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hb
    match i, hi with
    | 0, _ => exact ⟨⟨_, vecAt_of h1, lcoords_of h2⟩, usizeAt_of h3, usizeAt_of h4⟩
    | i + 1, hi =>
      have := lblocksFrom_of h5 i (by simpa using hi)
      rw [show k + (i + 1) = k + 1 + i by omega]
      exact this

theorem lblocks_of {a : BitVec 64} {bs : List Block} (h : lblocksB s a bs = true) : LBlocksVecAt s.data.dmem a bs := by
  simp only [lblocksB, Bool.and_eq_true] at h
  refine ⟨_, vecAt_of h.1, fun i hi ↦ ?_⟩
  have := lblocksFrom_of h.2 i hi
  rwa [Nat.zero_add] at this

theorem placements_of {p : BitVec 64} : ∀ {xs : List (Option Placement)} {k : Nat}, placementsFrom s p k xs = true → ∀ i (h : i < xs.length),
    OptPlacementAt s.data.dmem (off p (24 * (k + i))) xs[i]
  | [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | x :: xs, k, hb, i, hi => by
    simp only [placementsFrom, Bool.and_eq_true] at hb
    match i, hi with
    | 0, _ =>
      cases x with
      | none => exact usizeAt_of hb.1
      | some x =>
        have h1 := hb.1
        simp only [placementB, Bool.and_eq_true] at h1
        exact ⟨usizeAt_of h1.1.1, usizeAt_of h1.1.2, usizeAt_of h1.2⟩
    | i + 1, hi =>
      have := placements_of hb.2 i (by simpa using hi)
      rw [show k + (i + 1) = k + 1 + i by omega]
      exact this

theorem words6_of {a : BitVec 64} {v : Vector Nat 6} (h : words6B s a v = true) : Words6At s.data.dmem a v := fun i hi ↦
  usizeAt_of (List.all_eq_true.mp h ⟨i, hi⟩ (List.mem_finRange _))

theorem layoutAt_of {a : BitVec 64} {L : LayoutRs} (h : layoutAtB s a L = true) : LayoutAt s.data.dmem a L := by
  simp only [layoutAtB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  refine ⟨lblocks_of h1, lblocks_of h2, lblocks_of h3, ⟨_, vecAt_of h4, fun i hi ↦ ?_⟩, usizeAt_of h6, usizeAt_of h7, words6_of h8, words6_of h9⟩
  have := placements_of h5 i hi
  rwa [Nat.zero_add] at this

/-! ## The arguments -/

theorem execPtr_eq (hf : fits s.dataRegions = true) : proveBuildLoc.exec s.data = s.execPtr := congrArg (BitVec.ofNat 64) (wordOf_data hf _ 8)

/-- The model's layout at 69, from the stop's words. -/
theorem layoutRs_eq (hf : fits s.dataRegions = true) : proveLayoutOfLoc.layoutRs s.data = layoutRsOf s := by
  have e : execAt s.data = s.execPtr := execPtr_eq hf
  simp only [LayoutOfLoc.layoutRs, proveLayoutOfLoc, layoutRsOf, rowCountAt, e, wordOf_data hf]
  rfl

/-- **The arguments are in memory.** -/
theorem at_of {L : LayoutRs} {I : BitVec 64 → Prop} (h1 : execAtB s s.execPtr = true) (h2 : progAtB s (s.reg .r12) = true) (h3 : blocksAtB s (s.reg .rbx) = true)
    (h4 : layoutAtB s s.layoutPtr L = true) : (buildArgsOf s L I).At proveBuildLoc s.data s.data.dmem := by
  have hf : fits s.dataRegions = true := by
    simp only [execAtB, Bool.and_eq_true] at h1
    exact fits_of_mapped h1.1.1.1.1
  have hb := blocksAt_of h3
  have hv : Mapped s.data.dmem (s.reg .rbx) 8 := by
    obtain ⟨⟨_, hc, -⟩, -⟩ := hb
    exact (ProverAsm.Bus.X64.wordAt_of_usizeAt hc).1
  refine ⟨?_, progAt_of h2, hb, usizeAt_val hf hv, layoutAt_of h4⟩
  rw [execPtr_eq hf]
  exact execAt_of h1

/-! ## The facts of the values -/

section
variable {L : LayoutRs} {I : BitVec 64 → Prop}

theorem span_eq : (buildArgsOf s L I).run.span = spanOf s := by
  have : (progOf s (s.reg .r12)).size = usizeOf s (off (s.reg .r12) 16) := Array.size_ofFn
  show max (max _ (progOf s (s.reg .r12)).size) _ = _
  rw [this]; rfl

theorem countsBelow_of (h : countsBelowB s = true) : CountsBelowSpan (buildArgsOf s L I) := fun i _ ↦ by
  rw [span_eq]
  simp only [countsBelowB, Bool.and_eq_true, decide_eq_true_eq] at h
  show (ProverAsm.Model.Witness.Columns.cellIn ((memOf s s.execPtr).pages[i >>> ProverAsm.Model.Witness.Columns.pageLog]?) i).count < _
  by_cases hp : i >>> ProverAsm.Model.Witness.Columns.pageLog < usizeOf s (off s.execPtr 16)
  · have hj : i &&& (2 ^ ProverAsm.Model.Witness.Columns.pageLog - 1) < 2 ^ 16 := by
      rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
    have := of_decide_eq_true (allBelow_of (allBelow_of h.2 hp) hj)
    rw [page_of hp]
    dsimp only [ProverAsm.Model.Witness.Columns.cellIn]
    rw [page_get hj]
    exact this
  · unfold memOf
    rw [Array.getElem?_ofFn, dite_eq_right hp]
    exact h.1

theorem bytecodeBelow_of (h : bytecodeBelowB s = true) : BytecodeCountsBelow (buildArgsOf s L I) := fun i hi ↦ by
  have e1 : (buildArgsOf s L I).bytecodeCount.size = usizeOf s (off s.execPtr 264) := Array.size_ofFn
  have e2 : (buildArgsOf s L I).bytecodeCount[i] = u32Of s (off (vecPtr s (off s.execPtr 248)) (4 * i)) := by unfold buildArgsOf; exact Array.getElem_ofFn _
  rw [e2]
  rw [e1] at hi
  exact of_decide_eq_true (allBelow_of h hi)

theorem windowFits_of (h : windowFitsB s L = true) : BytecodeWindowFits (buildArgsOf s L I) := fun p hp ↦ by
  have e1 : (buildArgsOf s L I).bytecodeCount.size = usizeOf s (off s.execPtr 264) := Array.size_ofFn
  have hp : L.placements.getD bytecodeFinalCounters none = some p := hp
  rw [windowFitsB, hp] at h
  rw [e1]
  exact of_decide_eq_true h

theorem shiftsFit_of (h : shiftsFitB L = true) : ShiftsFit L := by
  simp only [shiftsFitB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1.1.1, h.1.1.2, h.1.2, fun c p hp ↦ ?_⟩
  have hc : c < L.placements.length := by
    by_contra hc
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hp
    simp at hp
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some] at hp
  have := h.2 _ (List.getElem_mem hc)
  rw [hp] at this
  exact of_decide_eq_true this

theorem tableVars_of (h : tableVarsB L = true) : TableVars L := fun t ht i hi p hp ↦ by
  have := List.all_eq_true.mp (List.all_eq_true.mp h t (List.mem_range.mpr ht)) i (List.mem_range.mpr hi)
  rw [hp] at this
  exact of_decide_eq_true this

theorem carveOk_of (h : carveOkB L = true) : CarveOk L := by
  unfold carveOkB at h
  split at h
  · exact Bool.noConfusion h
  · rename_i n hn
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp h
    exact ⟨n, r, hn, hr⟩

theorem lanesNone_of (h : lanesNoneB L = true) : L.placements.length = ProverAsm.Model.Layout.Verifier.nColumnsRs ∧
    (∀ c, 91 ≤ c → c < 116 → L.placements.getD c none = none) ∧ keccakMinStepsLog ≤ L.taus.toList.getD opKeccak 0 := by
  simp only [lanesNoneB, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1, fun c h1 h2 ↦ ?_, h.2⟩
  have := List.all_eq_true.mp h.1.2 (c - 91) (List.mem_range.mpr (by omega))
  rw [show 91 + (c - 91) = c by omega] at this
  exact Option.isNone_iff_eq_none.mp this

/-- The tables' rows, for any trace: with the stop's trace in place of `tr`, the kernel would compute words. -/
theorem fillRows_eq (tr : ProverAsm.Model.Witness.Tables.Trace) : ∀ t < 6, fillRows (ProverAsm.Model.Witness.Tables.tables.getD t .set) tr =
    [tr.xor.size, tr.mul.size, tr.set.size, tr.deref.size, tr.jump.size, tr.keccak.size].getD t 0
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl

theorem traceRows_eq (a : BitVec 64) : [(traceOf s a).xor.size, (traceOf s a).mul.size, (traceOf s a).set.size, (traceOf s a).deref.size, (traceOf s a).jump.size,
    (traceOf s a).keccak.size] = (tableRowsAt a).map fun t ↦ usizeOf s (off t.1 24) := by
  simp only [traceOf, rowsOf_size, tableRowsAt, List.map_cons, List.map_nil]

theorem rowsFit_of (h : rowsFitB s L = true) : RowsFitTaus (buildArgsOf s L I) := fun t ht ↦ by
  have := of_decide_eq_true (List.all_eq_true.mp h t (List.mem_range.mpr ht))
  refine Nat.le_trans (Nat.le_of_eq ?_) this
  have e : (buildArgsOf s L I).trace = traceOf s (off s.execPtr 56) := rfl
  rw [e, fillRows_eq _ t ht, traceRows_eq, ← off_off]
  generalize off s.execPtr 56 = a
  have h0 : off a (32 * 0) = a := BitVec.add_zero a
  match t, ht with
  | 0, _ => rw [h0]; simp only [tableRowsAt, List.map_cons, List.getD_cons_zero]
  | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => simp only [tableRowsAt, List.map_cons, List.getD_cons_zero, List.getD_cons_succ]

end

end

end ProverX64V3Clmul.Runtime.RealRun
