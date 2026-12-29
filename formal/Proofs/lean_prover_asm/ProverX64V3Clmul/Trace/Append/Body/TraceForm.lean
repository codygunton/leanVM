module

public import ProverX64V3Clmul.Trace.Append.Body.RowsModel
public import ProverAsm.Contract.Layout.Build
import ProverAsm.Heavy

/-!
# A table that `RowSet::append` has finished is `Contract.Layout`'s (x86-64)

`TabOut.rowsAt`: a finished table (`TabOut`) whose rows are `rows` (`RowsIn`, which `TabOut.rowsIn` gives) is
`Contract.Layout.RowsAt`, the form that the build reads. `TabOut.rowsBlocks`: its blocks, as `rowsBlocks` reads them from
memory, are `outBlk`, in the same order; `traceBlocks_of_out`: so are the six tables', as `traceBlocks` lists them.

`ChunksForm` is what the form needs of a table's chunks and `RowSet::append` keeps: the buffer and the chunks not at `0` and
8-byte aligned, each chunk's capacity `2 ^ 14`, its length no more. A table with no chunk has it as `Vec::new` leaves it
(`ChunksForm.empty`), and an append from a table that has it gives one that has it (`TabOut.form`).
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.Commit (off UsizeAt VecAt)
open ProverAsm.Contract.Layout (XrowAt SrowAt DrowAt JrowAt KrowAt RowsAt rowsBlocks ownedBlock traceBlocks)

@[expose] public section

/-- **The form of a table's chunks**, in memory `d`: `n` chunks at `cp`, their `Vec` `h`, holding `rows` rows. The buffer and the
chunks are not at `0` and 8-byte aligned; there is a chunk for each `2 ^ 14` rows that the table has; a chunk's capacity is
`2 ^ 14` rows, and its length no more. -/
structure ChunksForm (d : DataMem) (h : VecHdr) (cp : Nat → BitVec 64) (n rows : Nat) : Prop where
  buf : h.ptr ≠ 0 ∧ h.ptr.toNat % 8 = 0
  chunk : ∀ c < n, cp c ≠ 0 ∧ (cp c).toNat % 8 = 0
  full : rows / 16384 ≤ n
  cap : ∀ c < n, WordAt d (centry h.ptr c) 8 16384
  len : ∀ c < n, ∃ l ≤ 16384, WordAt d (centry h.ptr c + 16#64) 8 l

end

public section

/-- **An empty table has the form**, its buffer's address `Vec::new`'s. -/
theorem ChunksForm.empty {d : DataMem} {h : VecHdr} {cp : Nat → BitVec 64} (hb : h.ptr ≠ 0 ∧ h.ptr.toNat % 8 = 0) :
    ChunksForm d h cp 0 0 :=
  ⟨hb, fun _ h ↦ absurd h (Nat.not_lt_zero _), Nat.le_refl _, fun _ h ↦ absurd h (Nat.not_lt_zero _),
    fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩

/-- **The form reads the buffer only.** -/
theorem ChunksForm.of_agree {d d' : DataMem} {h : VecHdr} {cp : Nat → BitVec 64} {n rows : Nat}
    (f : ChunksForm d h cp n rows) (hn : n ≤ h.cap.toNat) (h63 : 24 * h.cap.toNat < 2 ^ 63)
    (he : ∀ q, InRange h.ptr (24 * h.cap.toNat) q → d'.get? q = d.get? q) : ChunksForm d' h cp n rows := by
  have w : ∀ {c o v : Nat}, c < n → o + 8 ≤ 24 → WordAt d (centry h.ptr c + BitVec.ofNat 64 o) 8 v →
      WordAt d' (centry h.ptr c + BitVec.ofNat 64 o) 8 v := fun hc ho hw ↦ hw.of_agree fun i hi ↦ by
    rw [ProverAsm.Runtime.add_ofNat_add_ofNat]
    exact he _ (entry_buf (Nat.lt_of_lt_of_le hc hn) h63 (by omega))
  exact ⟨f.buf, f.chunk, f.full, fun c hc ↦ zero_word (w (o := 0) hc (by decide) (word_zero (f.cap c hc))),
    fun c hc ↦ (f.len c hc).imp fun l hl ↦ ⟨hl.1, w (o := 16) hc (by decide) hl.2⟩⟩

variable [Kraken.Labels] {C : CallG} {m : MachineData} {tb : Tbl} {hc : VecHdr} {cp : Nat → BitVec 64} {d : DataMem}

/-- **An append keeps the form**: a table that had it at the entry `m` has it when the append has finished it. -/
theorem TabOut.form (h : TabOut tb C m hc cp d) (f : ChunksForm m.dmem (C.hc0 tb) (C.cp0 tb) (C.c0 tb) (C.start tb)) :
    ChunksForm d hc cp (chunksOf (rowsE C tb)) (rowsE C tb) where
  buf := h.bufAl.elim (fun e ↦ e ▸ f.buf) id
  chunk c hcE := by
    by_cases hc0 : c < C.c0 tb
    · rw [h.old c hc0]
      exact f.chunk c hc0
    · exact h.newAl c (by omega) hcE
  full := by unfold chunksOf; omega
  cap c hcE := by
    by_cases hc0 : c < C.c0 tb
    · exact wordAt_move (f.cap c hc0) fun i hi ↦ h.ents c hc0 i (by omega) (.inl (by omega))
    · exact h.caps c (by omega) hcE
  len c hcE := by
    by_cases hs : C.start tb / 16384 ≤ c
    · exact ⟨_, by unfold xLen; omega, h.lens c hs hcE⟩
    · have hc0 : c < C.c0 tb := by have := f.full; omega
      obtain ⟨l, hl, hw⟩ := f.len c hc0
      refine ⟨l, hl, wordAt_move hw fun i hi ↦ ?_⟩
      have := h.ents c hc0 (16 + i) (by omega) (.inr (by omega))
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ProverAsm.Runtime.add_ofNat_add_ofNat,
        ProverAsm.Runtime.add_ofNat_add_ofNat]
      exact this

/-- **A finished table is the build's `RowsAt`.** -/
theorem TabOut.rowsAt {γ : Type} {rowAt : DataMem → BitVec 64 → γ → Prop} {rows : Array γ}
    (h : TabOut tb C m hc cp d) (f : ChunksForm m.dmem (C.hc0 tb) (C.cp0 tb) (C.c0 tb) (C.start tb))
    (hnw : NoWrap (C.sf + BitVec.ofNat 64 tb.H) 32)
    (hR : RowsIn tb.kind.size rowAt d (C.sf + BitVec.ofNat 64 tb.H) rows) :
    RowsAt tb.kind.size rowAt d (C.sf + BitVec.ofNat 64 tb.H) rows := by
  have g := h.form f
  have us : ∀ {a : BitVec 64} {n : Nat}, WordAt d a 8 n → UsizeAt d a n := fun {a n} hw ↦
    ProverAsm.Bus.X64.usizeAt_of_wordAt hw (hw.2 ▸ ProverAsm.Runtime.wordOf_lt_pow d a 8)
  obtain ⟨hl, cp', nc, h1, h2, hr⟩ := hR
  obtain rfl : cp' = hc.ptr := BitVec.eq_of_toNat_eq (wordAt_eq h1 h.vec.2)
  obtain rfl : nc = chunksOf (rowsE C tb) := wordAt_eq h2 h.cnt
  have h63 := h.cap63
  refine ⟨hnw, us hl, hc.ptr, _, ⟨_, us h.vec.1, us h1, us h2, h.cap, by omega, g.buf⟩, fun i hi ↦ ?_⟩
  obtain ⟨hcE, hnwc, p, len, hp, hlen, hlt, hnwr, hrow⟩ := hr i hi
  obtain rfl : p = cp (i / 16384) := BitVec.eq_of_toNat_eq (wordAt_eq hp (h.ptrs _ hcE))
  obtain ⟨l, hl16, hw⟩ := g.len _ hcE
  obtain rfl : len = l := wordAt_eq hlen hw
  exact ⟨hcE, hnwc, _, len, ⟨16384, us (g.cap _ hcE), us hp, us hlen, hl16, by decide, g.chunk _ hcE⟩, hlt, hnwr, hrow⟩

/-- **A finished table's blocks are `outBlk`**, read from memory, in the same order. -/
theorem TabOut.rowsBlocks (h : TabOut tb C m hc cp d)
    (f : ChunksForm m.dmem (C.hc0 tb) (C.cp0 tb) (C.c0 tb) (C.start tb)) :
    rowsBlocks d (C.sf + BitVec.ofNat 64 tb.H) tb.kind.size = outBlk tb C hc cp := by
  have hp : BitVec.ofNat 64 hc.ptr.toNat = hc.ptr := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  unfold ProverAsm.Contract.Layout.rowsBlocks outBlk
  dsimp only
  rw [show wordOf d (off (C.sf + BitVec.ofNat 64 tb.H) 8) 8 = hc.ptr.toNat from h.vec.2.2,
    show wordOf d (off (C.sf + BitVec.ofNat 64 tb.H) 16) 8 = chunksOf (rowsE C tb) from h.cnt.2, hp]
  congr 1
  · unfold ownedBlock VecHdr.block
    dsimp only
    rw [h.vec.1.2, show wordOf d (off (C.sf + BitVec.ofNat 64 tb.H) 8) 8 = hc.ptr.toNat from h.vec.2.2, hp]
    by_cases h0 : hc.cap = 0
    · simp [h0]
    · rw [ite_eq_right h0, ite_eq_right (show ¬ hc.cap.toNat = 0 from fun e ↦ h0 (BitVec.eq_of_toNat_eq e))]
  · rw [List.map_eq_flatMap]
    refine List.flatMap_congr fun c hc' ↦ ?_
    have hcE := List.mem_range.mp hc'
    have e8 : wordOf d (off (off hc.ptr (24 * c)) 8) 8 = (cp c).toNat := (h.ptrs c hcE).2
    unfold ownedBlock
    dsimp only
    rw [show wordOf d (off hc.ptr (24 * c)) 8 = 16384 from ((h.form f).cap c hcE).2, e8, ite_eq_right (by decide),
      BitVec.ofNat_toNat, BitVec.setWidth_eq, Tbl.cb, Nat.mul_comm]

section
variable {hc : Tbl → VecHdr} {cp : Tbl → Nat → BitVec 64}

/-- **The six finished tables are the trace's**: `TraceAt32`'s six tables at `self`, from the rows as the trace's
readers take
them (`RowsIn`). -/
theorem tablesAt_of_out {t : ProverAsm.Model.Witness.Tables.Trace} (h : ∀ tb, TabOut tb C m (hc tb) (cp tb) d)
    (f : ∀ tb, ChunksForm m.dmem (C.hc0 tb) (C.cp0 tb) (C.c0 tb) (C.start tb)) (hnw : NoWrap C.sf 192)
    (h0 : RowsIn 24 XrowAt d (C.sf + BitVec.ofNat 64 Tbl.xor.H) t.xor)
    (h1 : RowsIn 24 XrowAt d (C.sf + BitVec.ofNat 64 Tbl.mul.H) t.mul)
    (h2 : RowsIn 16 SrowAt d (C.sf + BitVec.ofNat 64 Tbl.set.H) t.set)
    (h3 : RowsIn 24 DrowAt d (C.sf + BitVec.ofNat 64 Tbl.deref.H) t.deref)
    (h4 : RowsIn 24 JrowAt d (C.sf + BitVec.ofNat 64 Tbl.jump.H) t.jump)
    (h5 : RowsIn 176 KrowAt d (C.sf + BitVec.ofNat 64 Tbl.kec.H) t.keccak) :
    RowsAt 24 XrowAt d C.sf t.xor ∧ RowsAt 24 XrowAt d (off C.sf 32) t.mul ∧ RowsAt 16 SrowAt d (off C.sf 64) t.set ∧
      RowsAt 24 DrowAt d (off C.sf 96) t.deref ∧ RowsAt 24 JrowAt d (off C.sf 128) t.jump ∧
      RowsAt 176 KrowAt d (off C.sf 160) t.keccak := by
  have nw : ∀ tb : Tbl, NoWrap (C.sf + BitVec.ofNat 64 tb.H) 32 := fun tb ↦ by
    have hH : tb.H + 32 ≤ 192 := by cases tb <;> decide
    unfold NoWrap at hnw ⊢
    rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
    omega
  have r0 := (h .xor).rowsAt (f .xor) (nw _) h0
  rw [show C.sf + BitVec.ofNat 64 Tbl.xor.H = C.sf from BitVec.add_zero _] at r0
  exact ⟨r0, (h .mul).rowsAt (f .mul) (nw _) h1, (h .set).rowsAt (f .set) (nw _) h2,
    (h .deref).rowsAt (f .deref) (nw _) h3, (h .jump).rowsAt (f .jump) (nw _) h4, (h .kec).rowsAt (f .kec) (nw _) h5⟩

/-- **The trace's blocks are the six tables' `outBlk`**, in the tables' order, then the bytecode counts' buffer. -/
theorem traceBlocks_of_out (h : ∀ tb, TabOut tb C m (hc tb) (cp tb) d)
    (f : ∀ tb, ChunksForm m.dmem (C.hc0 tb) (C.cp0 tb) (C.c0 tb) (C.start tb)) :
    traceBlocks d C.sf = Tbl.all.flatMap (fun tb ↦ outBlk tb C (hc tb) (cp tb)) ++ ownedBlock d (off C.sf 192) 4 := by
  have e : ∀ tb, _ := fun tb ↦ (h tb).rowsBlocks (f tb)
  have e0 := e .xor
  rw [show C.sf + BitVec.ofNat 64 Tbl.xor.H = C.sf from BitVec.add_zero _] at e0
  unfold traceBlocks Tbl.all
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ← e0, ← e .mul, ← e .set, ← e .deref, ← e .jump,
    ← e .kec, List.append_assoc]
  rfl

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.ChunksForm.of_agree
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.TabOut.form
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.TabOut.rowsAt
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.TabOut.rowsBlocks
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.tablesAt_of_out
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.traceBlocks_of_out
