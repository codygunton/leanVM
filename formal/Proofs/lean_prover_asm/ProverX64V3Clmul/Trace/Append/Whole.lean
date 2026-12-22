module

public import ProverX64V3Clmul.Trace.Append.Model
public import ProverX64V3Clmul.Trace.Append.Prologue
public import ProverX64V3Clmul.Trace.Append.Join
public import ProverAsm.Model.Trace.Trace

/-!
# `RowSet::append`, whole (x86-64)

## The source rows as the model's

A part's `SET` rows sit in memory as Rust lays out `Srow` (`#[repr(C)]`, four `u32`s: `pc`, `fp`,
`r`, `bytecode_read`), each chunk's rows from `src p c`, and its offsets as `u32`s from `op p`
(`SrcRowsAt`). The bytes a dispatch writes for row `i` (`SrcRow`: the source row with its
`bytecode_read` advanced by its pc's offset) are then the encoding `encS` of the model's appended
row `rowAt` (`srow_bytes_model`), the hypothesis `appendPost_model` takes.

## The six tables, chained

`append_chain` composes the function's phases: the prologue (`prologue_spec`) to the `XOR` table's
tasks; each table's dispatch to its join's end (`.LBB507_311` for `SET`, `BJoin`); the step from
there to the next table's dispatch (`between_spec`); the `KECCAK` table's tail to the return. The
tables' dispatches are `TableDispatch` (`MUL`, `SET`, `DEREF`, `JUMP` proved in `Glue.lean`; `XOR` and
`KECCAK` named hypotheses until they land); what follows `drain` and the inline path (`HDrain`,
`HInline`), the next table's dispatch's hypotheses from the step's end (`HLink`) and the
`KECCAK` table's tail (`HTail`) are named hypotheses.
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Model.Trace ProverAsm.Model.Trace.Rows
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec

@[expose] public section

/-! ## The source rows as the model's -/

/-- An `Srow`'s `u32`s in Rust's order. -/
def srowField (r : Srow) : Nat → UInt32
  | 0 => r.pc
  | 1 => r.fp
  | 2 => r.r
  | _ => r.bytecodeRead

/-- **An `Srow`'s 16 bytes**, as Rust lays it out: `pc`, `fp`, `r`, `bytecode_read`, each a
little-endian `u32`. -/
def encS (r : Srow) (b : Nat) : UInt8 := u32Byte (srowField r (b / 4)).toNat (b % 4)

/-- **The parts' `SET` rows and offsets in memory** `d`: chunk `c` of part `p`'s row `j` the 16
bytes `encS` of the model's row from `src p c + 16 j`; part `p`'s offsets the model's, `u32`s from
`op p`. -/
structure SrcRowsAt (Q : Parts) {β : Type} (parts : List (β × Array UInt32)) (rows : β → Rows Srow)
    (src : Nat → Nat → BitVec 64) (d : DataMem) : Prop where
  rows : ∀ p (hp : p < parts.length) c (hc : c < (rows parts[p].1).chunks.size) j
    (hj : j < (rows parts[p].1).chunks[c].size), ∀ b < 16,
    d.get? (src p c + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 b) =
      some (encS (rows parts[p].1).chunks[c][j] b)
  ol : ∀ p (hp : p < parts.length), Q.ol p = parts[p].2.size
  offs : ∀ p (hp : p < parts.length) k (hk : k < parts[p].2.size),
    WordAt d (Q.op p + BitVec.ofNat 64 (4 * k)) 4 parts[p].2[k].toNat

theorem srowField_advance_lt (o : Array UInt32) (r : Srow) {k : Nat} (hk : k < 3) :
    srowField (Row.advance o r) k = srowField r k := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> rfl

theorem srowField_advance_3 (o : Array UInt32) (r : Srow) :
    srowField (Row.advance o r) 3 = r.bytecodeRead + o.getD r.pc.toNat 0 := rfl

/-- A `u32` word of four bytes `u32Byte w i` is `w`. -/
theorem wordAt_u32 {d : DataMem} {a : BitVec 64} {v w : Nat} (hv : WordAt d a 4 v) (hw : w < 2 ^ 32)
    (h : ∀ i < 4, d.get? (a + BitVec.ofNat 64 i) = some (u32Byte w i)) : v = w :=
  hv.2.symm.trans (wordAt_of_digits (by simpa using hw) h).2

theorem add_ofNat_16 (a : BitVec 64) (j o : Nat) :
    a + BitVec.ofNat 64 (RowKind.srow.size * j) + BitVec.ofNat 64 o =
      a + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 o := rfl

/-- **A source row's bytes, as the model's**: the bytes `SrcRow` gives row `j` of chunk `c` of part
`p` are the encoding of the model's row advanced by its part's offsets. -/
theorem srcRow_enc {Q : Parts} {β : Type} {parts : List (β × Array UInt32)} {rows : β → Rows Srow}
    {start : Nat} {src : Nat → Nat → BitVec 64} {bytes : Nat → Nat → UInt8} {d : DataMem}
    (hm : SrcRowsAt Q parts rows src d) {p c j : Nat} (hp : p < parts.length)
    (hc : c < (rows parts[p].1).chunks.size) (hj : j < (rows parts[p].1).chunks[c].size)
    (h : SrcRow .srow Q start src bytes d p c j) :
    ∀ b < RowKind.srow.size, bytes (start + Q.rowsBefore p c + j) b =
      encS (Row.advance parts[p].2 (rows parts[p].1).chunks[c][j]) b := by
  obtain ⟨pc, br, off, hpc, hbr, hlt, hoff, hb⟩ := h
  set row := (rows parts[p].1).chunks[c][j]
  have hrow := hm.rows p hp c hc j hj
  have hpcE : pc = row.pc.toNat := wordAt_u32 hpc row.pc.toNat_lt fun i hi ↦ by
    have := hrow (0 + i) (by omega)
    rw [show RowKind.srow.pcOff = 0 from rfl, show RowKind.srow.size = 16 from rfl, add_ofNat_add_ofNat]
    rw [this]
    show some (u32Byte (srowField row ((0 + i) / 4)).toNat ((0 + i) % 4)) = _
    rw [show (0 + i) / 4 = 0 by omega, show (0 + i) % 4 = i by omega]
    rfl
  have hbrE : br = row.bytecodeRead.toNat := wordAt_u32 hbr row.bytecodeRead.toNat_lt fun i hi ↦ by
    have := hrow (12 + i) (by omega)
    rw [show RowKind.srow.brOff = 12 from rfl, show RowKind.srow.size = 16 from rfl, add_ofNat_add_ofNat]
    rw [this]
    show some (u32Byte (srowField row ((12 + i) / 4)).toNat ((12 + i) % 4)) = _
    rw [show (12 + i) / 4 = 3 by omega, show (12 + i) % 4 = i by omega]
    rfl
  have hol := hm.ol p hp
  have hpcl : row.pc.toNat < parts[p].2.size := by rw [← hpcE, ← hol]; exact hlt
  have hoffE : off = parts[p].2[row.pc.toNat].toNat := by
    rw [hpcE] at hoff
    exact hoff.2.symm.trans (hm.offs p hp _ hpcl).2
  intro b hb16
  rw [hb b hb16]
  have h16 : RowKind.srow.size = 16 := rfl
  have h12 : RowKind.srow.brOff = 12 := rfl
  rw [h12]
  split
  · next hbr12 =>
    simp only [encS]
    rw [show b / 4 = 3 by omega, srowField_advance_3, show b % 4 = b - 12 by omega, UInt32.toNat_add,
      Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hpcl, Option.getD_some, hbrE, hoffE]
  · next hbr12 =>
    rw [h16] at hb16
    have := hrow b hb16
    rw [show RowKind.srow.size = 16 from rfl] at *
    rw [this, Option.getD_some]
    simp only [encS]
    rw [srowField_advance_lt _ _ (by omega)]

/-! ### Every appended row is some chunk's -/

/-- A row between consecutive ranges' first start and the `n`-th start is in one of the first `n`
ranges. -/
theorem consecutive_cover {pos len : Nat → Nat} (hc : Consecutive pos len) {i : Nat} (h0 : pos 0 ≤ i) :
    ∀ n, i < pos n → ∃ t < n, pos t ≤ i ∧ i < pos t + len t
  | 0, h => absurd h (by omega)
  | n + 1, h => by
    by_cases hi : i < pos n
    · obtain ⟨t, ht, h1, h2⟩ := consecutive_cover hc h0 n hi
      exact ⟨t, by omega, h1, h2⟩
    · exact ⟨n, by omega, by omega, by rw [← hc n]; exact h⟩

theorem tasksOf_getElem {α : Type} : ∀ (s : Nat) (bs : List (Array α × Array UInt32)) (t : Nat)
    (ht : t < (tasksOf s bs).length) (b : Array α × Array UInt32), bs[t]? = some b →
    (tasksOf s bs)[t].1 = b.1 ∧ (tasksOf s bs)[t].2.1 = b.2
  | _, [], _, ht, _, _ => by simp [tasksOf] at ht
  | s, (ch, o) :: bs, 0, _, b, hb => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
    subst hb
    simp [tasksOf]
  | s, (ch, o) :: bs, t + 1, ht, b, hb => by
    simp only [tasksOf, List.length_cons] at ht
    simp only [List.getElem?_cons_succ] at hb
    simp only [tasksOf, List.getElem_cons_succ]
    exact tasksOf_getElem (s + ch.size) bs t (by omega) b hb

/-- Task `(p, c)` is the block of chunk `c` of part `p` with its part's offsets. -/
theorem PartsModel.block_eq {α β : Type} {Q : Parts} {parts : List (β × Array UInt32)} {rows : β → Rows α}
    (h : PartsModel Q parts rows) {p c : Nat} (hp : p < parts.length) (hc : c < (rows parts[p].1).chunks.size) :
    (blocks parts rows)[Q.idx p c]? = some ((rows parts[p].1).chunks[c], parts[p].2) := by
  rw [blocks_eq_flatten, Parts.idx, h.chunksBefore p (Nat.le_of_lt hp)]
  have := getElem?_flatten_take (blockLists parts rows) (p := p) (c := c) (by simpa [blockLists])
    (by simpa [blockLists] using hc)
  rw [this]
  simp [blockLists]

/-- **The bytes the `SET` table's dispatch writes are the model's rows'**: under the parts as the
model's (`PartsModel`) and the source rows and offsets in memory (`SrcRowsAt`), the bytes `SrcRow`
gives every appended row, from the table's length `r.len` to past the last, are the encoding `encS`
of the model's appended row (`rowAt`): `appendPost_model`'s hypothesis. -/
theorem srow_bytes_model {β : Type} {Q : Parts} {parts : List (β × Array UInt32)} {rows : β → Rows Srow}
    (hP : PartsModel Q parts rows) (r : Rows Srow) {src : Nat → Nat → BitVec 64} {bytes : Nat → Nat → UInt8}
    {d : DataMem} (hm : SrcRowsAt Q parts rows src d)
    (hrows : ∀ p < Q.P, ∀ c < Q.nc p, ∀ j < Q.cl p c, SrcRow .srow Q r.len src bytes d p c j) :
    ∀ i, r.len ≤ i → i < r.len + total (blocks parts rows) → ∀ b < RowKind.srow.size,
      bytes i b = encS (rowAt (blocks parts rows) r.len i) b := by
  intro i hi0 hin b hb
  set bs := blocks parts rows
  have hn := hP.idx_eq r.len
  obtain ⟨-, h0, hN⟩ := tasks_consecutive r.len bs
  have hsz : (Rows.tasks r.len parts rows).1.size = (tasksOf r.len bs).length := by
    rw [tasks_eq, List.size_toArray]
  have hpos : ∀ t, Q.tpos r.len t = taskPos (tasksOf r.len bs) (r.len + total bs) t := hP.tpos_eq r.len
  obtain ⟨t, ht, h1, h2⟩ := consecutive_cover (Q.tpos_consecutive r.len)
    (show Q.tpos r.len 0 ≤ i by rw [hpos, h0]; exact hi0) (Q.idx Q.P 0)
    (by rw [hpos, hn, hsz, hN]; exact hin)
  obtain ⟨hpP, hcN, hidx⟩ := Q.task_ok ht
  set p := (Q.task t).1
  set c := (Q.task t).2
  have hp : p < parts.length := hP.P ▸ hpP
  have hc : c < (rows parts[p].1).chunks.size := hP.nc p hp ▸ hcN
  have htp : Q.tpos r.len t = r.len + Q.rowsBefore p c := by
    rw [← hidx]; exact Q.tpos_idx r.len hpP (Nat.le_of_lt hcN)
  have htl : Q.tlen t = Q.cl p c := by rw [← hidx]; exact Q.tlen_idx hpP hcN
  set j := i - Q.tpos r.len t
  have hj : j < Q.cl p c := by omega
  have hjc : j < (rows parts[p].1).chunks[c].size := hP.cl p hp c hc ▸ hj
  have hij : i = r.len + Q.rowsBefore p c + j := by omega
  rw [hij, srcRow_enc hm hp hc hjc (hrows p hpP c hcN j hj) b hb]
  -- The model's row `i`: task `t`'s row `j`.
  have hbt := hP.block_eq hp hc
  rw [hidx] at hbt
  have htl' : t < (tasksOf r.len bs).length := by rw [← hsz, ← hn]; exact ht
  obtain ⟨e1, e2⟩ := tasksOf_getElem r.len bs t htl' _ hbt
  have e3 : (tasksOf r.len bs)[t].2.2 = r.len + Q.rowsBefore p c := by
    rw [← htp, hpos]
    simp [taskPos, List.getElem?_eq_getElem htl']
  have key := rowAt_task r.len bs t htl' j (by rw [e1]; exact hjc)
  revert key e1 e2 e3
  generalize (tasksOf r.len bs)[t] = x
  obtain ⟨x1, x2, x3⟩ := x
  intro e1 e2 e3 key
  simp only at e1 e2 e3
  subst e1 e2 e3
  rw [key]

end

end ProverX64V3Clmul.Trace.Append
