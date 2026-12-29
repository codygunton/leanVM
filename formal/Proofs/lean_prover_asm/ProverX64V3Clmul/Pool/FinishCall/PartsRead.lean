module

public import ProverX64V3Clmul.Pool.FinishCall.FinishRows

/-!
# The outputs' rows as `finish` gives them to `RowSet::append` (x86-64)

`PartsRows` needs a model `RowSet` for each output, held by the output's chunks after both passes. Any row's bytes are some row's:
its fields are `u32`s and `u64`s without a constraint. `readParts` reads them, and the offsets, from memory; `Here.partsRows`
proves that they are the parts of the append's call. So the rows after the append are the old ones and these, with no fact of
the model asked for; what these are in terms of `L567`'s memory is `Here.row_same`, for the bytes that no pass writes.

The rows' pcs below the offsets' count are `hpcs` (`FinG.SrcPcs`).
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverAsm.Model.Trace (Row Rows RowSet Xrow Srow Drow Jrow Krow)
open ProverAsm.Contract.Layout (U32At XrowAt SrowAt DrowAt JrowAt KrowAt)
open ProverX64V3Clmul.Pool.Fixups (wordOfN_lt)
open ProverX64V3Clmul.Trace.Append (Tbl CallG RowMem SrcIn PartsModel xrow_mem srow_mem drow_mem jrow_mem krow_mem)

@[expose] public section

/-- The `u32` in memory at `a`. -/
noncomputable def u32In (d : DataMem) (a : BitVec 64) : UInt32 := UInt32.ofNat (wordOf d a 4)

/-- The `u64` in memory at `a`. -/
noncomputable def u64In (d : DataMem) (a : BitVec 64) : UInt64 := UInt64.ofNat (wordOf d a 8)

/-- The `Xrow` in memory at `a` (`XrowAt`). -/
noncomputable def xrowIn (d : DataMem) (a : BitVec 64) : Xrow :=
  ⟨u32In d a, u32In d (a + BitVec.ofNat 64 4), u32In d (a + BitVec.ofNat 64 8), u32In d (a + BitVec.ofNat 64 12),
    u32In d (a + BitVec.ofNat 64 16), u32In d (a + BitVec.ofNat 64 20)⟩

/-- The `Srow` in memory at `a` (`SrowAt`). -/
noncomputable def srowIn (d : DataMem) (a : BitVec 64) : Srow :=
  ⟨u32In d a, u32In d (a + BitVec.ofNat 64 4), u32In d (a + BitVec.ofNat 64 8), u32In d (a + BitVec.ofNat 64 12)⟩

/-- The `Drow` in memory at `a` (`DrowAt`). -/
noncomputable def drowIn (d : DataMem) (a : BitVec 64) : Drow :=
  ⟨u32In d a, u32In d (a + BitVec.ofNat 64 4), u32In d (a + BitVec.ofNat 64 8), u32In d (a + BitVec.ofNat 64 12),
    u32In d (a + BitVec.ofNat 64 16), u32In d (a + BitVec.ofNat 64 20)⟩

/-- The `Jrow` in memory at `a` (`JrowAt`). -/
noncomputable def jrowIn (d : DataMem) (a : BitVec 64) : Jrow :=
  ⟨u32In d a, u32In d (a + BitVec.ofNat 64 4), u32In d (a + BitVec.ofNat 64 8), u32In d (a + BitVec.ofNat 64 12),
    u32In d (a + BitVec.ofNat 64 16), u32In d (a + BitVec.ofNat 64 20)⟩

/-- The `Krow` in memory at `a` (`KrowAt`). -/
noncomputable def krowIn (d : DataMem) (a : BitVec 64) : Krow where
  pc := u32In d (a + BitVec.ofNat 64 160)
  fp := u32In d (a + BitVec.ofNat 64 164)
  r := Vector.ofFn fun j ↦ u32In d (a + BitVec.ofNat 64 (32 + 4 * j))
  bytecodeRead := u32In d (a + BitVec.ofNat 64 168)
  fill := u64In d (a + BitVec.ofNat 64 152)
  placed := Vector.ofFn fun j ↦ u64In d (a + BitVec.ofNat 64 (8 * j))

namespace FinG

/-- Table `tb`'s rows of output `j`, read in memory `M` (a row by `dec`). -/
noncomputable def readRows {α : Type} (F : FinG) (dec : DataMem → BitVec 64 → α) (M : DataMem) (tb : Tbl) (j : Nat) : Rows α where
  chunks := Array.ofFn fun c : Fin (F.A.nc tb j) ↦ Array.ofFn fun i : Fin (F.A.cl tb j c) ↦
    dec M (F.A.src tb j c + BitVec.ofNat 64 (tb.kind.size * i))
  len := ((List.range (F.A.nc tb j)).map (F.A.cl tb j)).sum

/-- Output `j`'s `RowSet`, read in memory `M`. -/
noncomputable def readSet (F : FinG) (M : DataMem) (j : Nat) : RowSet :=
  ⟨F.readRows xrowIn M .xor j, F.readRows xrowIn M .mul j, F.readRows srowIn M .set j, F.readRows drowIn M .deref j,
    F.readRows jrowIn M .jump j, F.readRows krowIn M .kec j⟩

open Classical in
/-- Output `j`'s offsets, read in memory `M`; none for an output without a chunk of rows, whose offsets nothing reads. -/
noncomputable def readOffs (F : FinG) (M : DataMem) (j : Nat) : Array UInt32 :=
  if ∃ tb : Tbl, 0 < F.A.nc tb j then Array.ofFn fun i : Fin (F.A.ol j) ↦ u32In M (F.A.op j + BitVec.ofNat 64 (4 * i)) else #[]

/-- **The parts of `finish`'s `RowSet::append`, read in memory `M`**: one per output. -/
noncomputable def readParts (F : FinG) (M : DataMem) : List (RowSet × Array UInt32) :=
  (List.range F.L).map fun j ↦ (F.readSet M j, F.readOffs M j)

end FinG

end

public section

theorem u32In_at {d : DataMem} {a : BitVec 64} (h : Mapped d a 4) : WordAt d a 4 (u32In d a).toNat := by
  have hlt : wordOf d a 4 < 2 ^ 32 := wordOfN_lt d a 4
  rw [u32In, UInt32.toNat_ofNat_of_lt' (by simpa [UInt32.size] using hlt)]
  exact wordAt_self h

theorem u64In_at {d : DataMem} {a : BitVec 64} (h : Mapped d a 8) : WordAt d a 8 (u64In d a).toNat := by
  have hlt : wordOf d a 8 < 2 ^ 64 := wordOfN_lt d a 8
  rw [u64In, UInt64.toNat_ofNat_of_lt' (by simpa [UInt64.size] using hlt)]
  exact wordAt_self h

/-- A word's bytes among a row's. -/
theorem mapped_at {d : DataMem} {a : BitVec 64} {N : Nat} (h : Mapped d a N) {o n : Nat} (ho : o + n ≤ N) :
    Mapped d (a + BitVec.ofNat 64 o) n := fun i hi ↦ by
  rw [add_ofNat_add_ofNat]; exact h _ (by omega)

theorem xrowIn_at {d : DataMem} {a : BitVec 64} (h : Mapped d a 24) : XrowAt d a (xrowIn d a).toTables :=
  have m {o : Nat} (ho : o + 4 ≤ 24) := u32In_at (mapped_at h ho)
  ⟨u32In_at fun i hi ↦ h i (by omega), m (by decide), m (by decide), m (by decide), m (by decide), m (by decide)⟩

theorem srowIn_at {d : DataMem} {a : BitVec 64} (h : Mapped d a 16) : SrowAt d a (srowIn d a).toTables :=
  have m {o : Nat} (ho : o + 4 ≤ 16) := u32In_at (mapped_at h ho)
  ⟨u32In_at fun i hi ↦ h i (by omega), m (by decide), m (by decide), m (by decide)⟩

theorem drowIn_at {d : DataMem} {a : BitVec 64} (h : Mapped d a 24) : DrowAt d a (drowIn d a).toTables :=
  have m {o : Nat} (ho : o + 4 ≤ 24) := u32In_at (mapped_at h ho)
  ⟨u32In_at fun i hi ↦ h i (by omega), m (by decide), m (by decide), m (by decide), m (by decide), m (by decide)⟩

theorem jrowIn_at {d : DataMem} {a : BitVec 64} (h : Mapped d a 24) : JrowAt d a (jrowIn d a).toTables :=
  have m {o : Nat} (ho : o + 4 ≤ 24) := u32In_at (mapped_at h ho)
  ⟨u32In_at fun i hi ↦ h i (by omega), m (by decide), m (by decide), m (by decide), m (by decide), m (by decide)⟩

/-- The `k`-th of a list of words read from memory. -/
theorem getD_ofFn {α : Type} {n : Nat} (g : Nat → α) (x : α) {k : Nat} (hk : k < n) :
    (Array.ofFn fun i : Fin n ↦ g i).getD k x = g k := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hk, Option.getD_some]

theorem krowIn_placed (d : DataMem) (a : BitVec 64) :
    (krowIn d a).toTables.placed = Array.ofFn fun j : Fin 4 ↦ u64In d (a + BitVec.ofNat 64 (8 * j)) :=
  Vector.toArray_ofFn

theorem krowIn_r (d : DataMem) (a : BitVec 64) :
    (krowIn d a).toTables.r = Array.ofFn fun j : Fin 30 ↦ (u32In d (a + BitVec.ofNat 64 (32 + 4 * j))).toNat := by
  show (Vector.ofFn _).toArray.map UInt32.toNat = _
  rw [Vector.toArray_ofFn, Array.map_ofFn]
  rfl

theorem krowIn_at {d : DataMem} {a : BitVec 64} (h : Mapped d a 176) : KrowAt d a (krowIn d a).toTables := by
  have m {o : Nat} (ho : o + 4 ≤ 176) := u32In_at (mapped_at h ho)
  have m8 {o : Nat} (ho : o + 8 ≤ 176) := u64In_at (mapped_at h ho)
  unfold KrowAt
  rw [krowIn_placed, krowIn_r]
  refine ⟨Array.size_ofFn, fun j hj ↦ ?_, Array.size_ofFn, fun j hj ↦ ?_, m8 (o := 152) (by decide), m (o := 160) (by decide),
    m (o := 164) (by decide), m (o := 168) (by decide)⟩
  · rw [getD_ofFn (fun j ↦ u64In d (a + BitVec.ofNat 64 (8 * j))) 0 hj]
    exact m8 (by omega)
  · rw [getD_ofFn (fun j ↦ (u32In d (a + BitVec.ofNat 64 (32 + 4 * j))).toNat) 0 hj]
    exact m (by omega)

namespace FinG

variable [Kraken.Labels] {F : FinG} {rt : Runtime} {σ2 σ' : RtState} {l2 : Nat → BitVec 64 × Nat} {m2 d1 dS : DataMem}
  {hh : VecHdr} {pp : BitVec 64} {m : MachineData}

omit [Kraken.Labels] in
theorem readParts_get (M : DataMem) {p : Nat} (hp : p < (F.readParts M).length) :
    p < F.L ∧ (F.readParts M)[p] = (F.readSet M p, F.readOffs M p) := by
  have h : p < F.L := by simpa [readParts] using hp
  exact ⟨h, by simp [readParts]⟩

/-- One table of `partsRows`. -/
theorem Here.tabParts {α γ : Type} [Row α] {toT : α → γ} {rowAt : DataMem → BitVec 64 → γ → Prop}
    {dec : DataMem → BitVec 64 → α} (H : F.Here rt σ2 l2 m2 d1 dS σ' hh pp m) (hpcs : F.SrcPcs) (tb : Tbl)
    (hk : RowMem tb.kind toT rowAt) (hd : ∀ {d a}, Mapped d a tb.kind.size → rowAt d a (toT (dec d a))) (rows : RowSet → Rows α)
    (hr : ∀ j, rows (F.readSet m2 j) = F.readRows dec m2 tb j) :
    TabParts (F.callG m2 l2 σ' pp) tb toT rowAt (F.readParts m2) rows m2 := by
  have h := H.pre
  have sz : tb.kind.pcOff + 4 ≤ tb.kind.size := by cases tb.kind <;> decide
  -- A row's bytes are data memory after the passes.
  have mp : ∀ {j c i}, j < F.L → c < F.A.nc tb j → i < F.A.cl tb j c →
      Mapped m2 (F.A.src tb j c + BitVec.ofNat 64 (tb.kind.size * i)) tb.kind.size := fun hj hc hi b hb ↦
    H.after.mapped (h.src_in hj hc hi hb).old.1
  have chunk : ∀ {j : Nat} {r : Rows α}, r = F.readRows dec m2 tb j → r.chunks.size = F.A.nc tb j ∧
      ∀ c (hc : c < r.chunks.size), r.chunks[c].size = F.A.cl tb j c ∧ ∀ i (hi : i < r.chunks[c].size),
        r.chunks[c][i] = dec m2 (F.A.src tb j c + BitVec.ofNat 64 (tb.kind.size * i)) := by
    rintro j _ rfl
    exact ⟨by simp [readRows], fun c hc ↦ ⟨by simp [readRows], fun i hi ↦ by simp [readRows]⟩⟩
  have part : ∀ p (hp : p < (F.readParts m2).length), p < F.L ∧ rows (F.readParts m2)[p].1 = F.readRows dec m2 tb p ∧
      (F.readParts m2)[p].2 = F.readOffs m2 p := fun p hp ↦ by
    obtain ⟨h1, h2⟩ := readParts_get m2 hp
    exact ⟨h1, by rw [h2]; exact hr p, by rw [h2]⟩
  refine ⟨⟨by simp [readParts, CallG.Q, callG], fun p hp ↦ ?_, fun p hp c hc ↦ ?_⟩,
    ⟨fun p hp c hc i hi ↦ ?_, fun p hp c hc i hi ↦ ?_,
    fun p hp i hi ↦ ?_⟩⟩
  · exact (chunk (part p hp).2.1).1.symm
  · exact ((chunk (part p hp).2.1).2 c hc).1.symm
  · obtain ⟨hL, e, -⟩ := part p hp
    obtain ⟨e1, e2⟩ := chunk e
    rw [(e2 c hc).2 i hi]
    exact hd (mp hL (e1 ▸ hc) ((e2 c hc).1 ▸ hi))
  · obtain ⟨hL, e, eo⟩ := part p hp
    obtain ⟨e1, e2⟩ := chunk e
    have hc' : c < F.A.nc tb p := e1 ▸ hc
    have hi' : i < F.A.cl tb p c := (e2 c hc).1 ▸ hi
    rw [(e2 c hc).2 i hi, eo]
    obtain ⟨pc, hlt, hpc⟩ := hpcs tb p hL c hc' i hi'
    have hw : WordAt m2 _ 4 pc := H.after.word (fun b hb ↦ ⟨by
      rw [add_ofNat_add_ofNat]
      exact (h.src_in hL hc' hi' (by omega)).toStill, h.bytes.pcKeep tb p hL c hc' i hi' b hb⟩) hpc
    rw [← Trace.Append.wordAt_eq hw (hk.pc (hd (mp hL hc' hi')))]
    have : (F.readOffs m2 p).size = F.A.ol p := by
      rw [readOffs, ite_eq_left ⟨tb, by omega⟩]
      simp
    rw [this]
    exact hlt
  · obtain ⟨hL, -, eo⟩ := part p hp
    have key : ∀ (A : Array UInt32), A = F.readOffs m2 p → ∀ (hi : i < A.size),
        WordAt m2 (F.A.op p + BitVec.ofNat 64 (4 * i)) 4 A[i].toNat := by
      rintro _ rfl hi
      by_cases hn : ∃ tb : Tbl, 0 < F.A.nc tb p
      · obtain ⟨t, ht⟩ := id hn
        have e : F.readOffs m2 p = Array.ofFn fun i : Fin (F.A.ol p) ↦ u32In m2 (F.A.op p + BitVec.ofNat 64 (4 * i)) := by
          rw [readOffs, ite_eq_left hn]
        have hlt : i < F.A.ol p := by rw [e] at hi; simpa using hi
        have ev : (F.readOffs m2 p)[i] = u32In m2 (F.A.op p + BitVec.ofNat 64 (4 * i)) := by simp [e]
        rw [ev]
        exact u32In_at fun b hb ↦ H.after.mapped (h.off_in hL ht hlt hb).old.1
      · rw [readOffs, ite_eq_right hn] at hi
        simp at hi
    exact key _ eo hi

/-- **The rows that `RowSet::append` is given**: what memory holds after both passes, read as the model's parts. -/
theorem Here.partsRows (H : F.Here rt σ2 l2 m2 d1 dS σ' hh pp m) (hpcs : F.SrcPcs) :
    PartsRows (F.callG m2 l2 σ' pp) m2 (F.readParts m2) where
  xor := H.tabParts hpcs .xor xrow_mem xrowIn_at (·.xor) fun _ ↦ rfl
  mul := H.tabParts hpcs .mul xrow_mem xrowIn_at (·.mul) fun _ ↦ rfl
  set := H.tabParts hpcs .set srow_mem srowIn_at (·.set) fun _ ↦ rfl
  deref := H.tabParts hpcs .deref drow_mem drowIn_at (·.deref) fun _ ↦ rfl
  jump := H.tabParts hpcs .jump jrow_mem jrowIn_at (·.jump) fun _ ↦ rfl
  keccak := H.tabParts hpcs .kec krow_mem krowIn_at (·.keccak) fun _ ↦ rfl

/-- **A row's bytes that no pass writes are `L567`'s** after both passes: all but its counts with a fixup. -/
theorem Here.row_same (H : F.Here rt σ2 l2 m2 d1 dS σ' hh pp m) {tb : Tbl} {j c i b : Nat} (hj : j < F.L) (hc : c < F.A.nc tb j)
    (hi : i < F.A.cl tb j c) (hb : b < tb.kind.size)
    (hp : ¬ F.PassW (F.A.src tb j c + BitVec.ofNat 64 (tb.kind.size * i) + BitVec.ofNat 64 b)) :
    m2.get? (F.A.src tb j c + BitVec.ofNat 64 (tb.kind.size * i) + BitVec.ofNat 64 b) =
      F.d.get? (F.A.src tb j c + BitVec.ofNat 64 (tb.kind.size * i) + BitVec.ofNat 64 b) :=
  H.after.same _ (H.pre.src_in hj hc hi hb).toStill hp

end FinG

end

end ProverX64V3Clmul.Pool.FinishCall

#guard_axioms ProverX64V3Clmul.Pool.FinishCall.krowIn_at
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.FinG.Here.partsRows
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.FinG.Here.row_same
