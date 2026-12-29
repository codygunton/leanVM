module

public import ProverX64V3Clmul.Trace.Append.Body.Out
public import ProverAsm.Model.Trace.Pool
public import ProverAsm.Model.Trace.Tables
public import ProverAsm.Contract.Layout.Build
public import ProverAsm.Bus.X64.Kit

/-!
# What a table holds after `RowSet::append`, as the model's rows (x86-64)

`TabOut.rowsIn`: where the table held the rows `l` at the entry (`RowsIn`), and the parts' chunks hold the rows of the model's
`parts` (`PartsModel`, `SrcIn`), a table that `RowSet::append` has finished (`TabOut`) holds `l` and then the model's appended
rows (`Rows.appended`): each part's rows in order, each row's `bytecode_read` increased by its part's offset at its pc
(`Row.advance`). `RowsIn` is what the trace's readers take of a `Rows<T>` in memory (`Contract.Layout.RowsAt`), but for the
capacities and the pointers' alignment (`RowsIn.of_rowsAt`).

A row's layout in memory comes in as `RowMem`: its words, and that only its `bytecode_read` changes. Its instances are the five
row types' (`xrow_mem` to `krow_mem`), at the layouts of `Contract.Layout`.

The machine numbers the tasks by part and chunk (`Parts`), the model in a flat list (`blocks`, `tasksOf`). `PartsModel.row` gives
an appended row's part, chunk and place in it.
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.Trace ProverAsm.Model.Trace.Rows
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverAsm.Contract.Layout (U32At XrowAt SrowAt DrowAt JrowAt KrowAt)

@[expose] public section

variable {α β γ : Type}

/-! ## Lists of lists -/

/-- Entry `c` of list `p` is entry `(lengths before p) + c` of the flattened lists. -/
theorem getElem?_flatten_take {γ : Type} : ∀ (L : List (List γ)) {p c : Nat} (hp : p < L.length)
    (hc : c < L[p].length), L.flatten[((L.take p).map List.length).sum + c]? = some L[p][c]
  | [], _, _, hp, _ => by simp at hp
  | l :: L, 0, c, _, hc => by
    have hc' : c < l.length := hc
    simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, List.flatten_cons,
      List.getElem_cons_zero]
    rw [List.getElem?_append_left hc', List.getElem?_eq_getElem hc']
  | l :: L, p + 1, c, hp, hc => by
    simp only [List.length_cons] at hp
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatten_cons,
      List.getElem_cons_succ] at hc ⊢
    rw [List.getElem?_append_right (by omega), show l.length + ((L.take p).map List.length).sum + c -
      l.length = ((L.take p).map List.length).sum + c by omega]
    exact getElem?_flatten_take L (by omega) hc

/-- Task `t`'s chunk is block `t`'s. -/
theorem tasksOf_block : ∀ (s : Nat) (bs : List (Array α × Array UInt32)) (t : Nat)
    (ht : t < (tasksOf s bs).length) (b : Array α × Array UInt32), bs[t]? = some b →
    ((tasksOf s bs)[t].1).size = b.1.size
  | _, [], _, ht, _, _ => by simp [tasksOf] at ht
  | s, (ch, o) :: bs, 0, _, b, hb => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
    subst hb
    simp [tasksOf]
  | s, (ch, o) :: bs, t + 1, ht, b, hb => by
    simp only [tasksOf, List.length_cons] at ht
    simp only [List.getElem?_cons_succ] at hb
    simp only [tasksOf, List.getElem_cons_succ]
    exact tasksOf_block (s + ch.size) bs t (by omega) b hb

/-! ## The machine's parts as the model's -/

/-- **The machine's parts are the model's**: `P` parts, part `p`'s table chunks the model's
`rows (parts[p]).1` chunks, chunk `c` of `cl p c` rows. -/
structure PartsModel (Q : Parts) (parts : List (β × Array UInt32)) (rows : β → Rows α) : Prop where
  P : Q.P = parts.length
  nc : ∀ p (h : p < parts.length), Q.nc p = (rows parts[p].1).chunks.size
  cl : ∀ p (h : p < parts.length), ∀ c (hc : c < (rows parts[p].1).chunks.size),
    Q.cl p c = (rows parts[p].1).chunks[c].size

/-- The model's blocks as the parts' lists. -/
def blockLists (parts : List (β × Array UInt32)) (rows : β → Rows α) :
    List (List (Array α × Array UInt32)) :=
  parts.map fun q ↦ (rows q.1).chunks.toList.map (·, q.2)

theorem blocks_eq_flatten (parts : List (β × Array UInt32)) (rows : β → Rows α) :
    blocks parts rows = (blockLists parts rows).flatten := by
  rw [blocks, blockLists, List.flatMap_def]

theorem PartsModel.chunksBefore {Q : Parts} {parts : List (β × Array UInt32)} {rows : β → Rows α}
    (h : PartsModel Q parts rows) : ∀ p ≤ parts.length,
    Q.chunksBefore p = (((blockLists parts rows).take p).map List.length).sum
  | 0, _ => by simp [Parts.chunksBefore]
  | p + 1, hp => by
    rw [Q.chunksBefore_succ, h.chunksBefore p (by omega), h.nc p (by omega),
      List.take_add_one, List.map_append, List.sum_append]
    simp [blockLists, List.getElem?_eq_getElem (show p < parts.length by omega)]

/-- Task `(p, c)` is block `idx p c`. -/
theorem PartsModel.block {Q : Parts} {parts : List (β × Array UInt32)} {rows : β → Rows α}
    (h : PartsModel Q parts rows) {p c : Nat} (hp : p < Q.P) (hc : c < Q.nc p) :
    ∃ b, (blocks parts rows)[Q.idx p c]? = some b ∧ b.1.size = Q.cl p c := by
  have hp' : p < parts.length := h.P ▸ hp
  have hc' : c < (rows parts[p].1).chunks.size := h.nc p hp' ▸ hc
  refine ⟨(((rows parts[p].1).chunks[c], parts[p].2) : Array α × Array UInt32), ?_, (h.cl p hp' c hc').symm⟩
  rw [blocks_eq_flatten, Parts.idx, h.chunksBefore p (Nat.le_of_lt hp')]
  have := getElem?_flatten_take (blockLists parts rows) (p := p) (c := c) (by simpa [blockLists])
    (by simpa [blockLists] using hc')
  rw [this]
  simp [blockLists]

/-- The tasks' count is the blocks'. -/
theorem PartsModel.idx_eq {Q : Parts} {parts : List (β × Array UInt32)} {rows : β → Rows α}
    (h : PartsModel Q parts rows) (start : Nat) :
    Q.idx Q.P 0 = (Rows.tasks start parts rows).1.size := by
  rw [tasks_eq, List.size_toArray, length_tasksOf, Parts.idx, Nat.add_zero, h.P,
    h.chunksBefore _ (Nat.le_refl _), show (blockLists parts rows).take parts.length = blockLists parts rows by
      rw [List.take_of_length_le (by simp [blockLists])], blocks_eq_flatten, List.length_flatten]

/-- Task `t`'s rows are block `t`'s. -/
theorem PartsModel.tlen_eq {Q : Parts} {parts : List (β × Array UInt32)} {rows : β → Rows α}
    (h : PartsModel Q parts rows) (start t : Nat) :
    Q.tlen t = taskLen (tasksOf start (blocks parts rows)) t := by
  have hlen := h.idx_eq start
  rw [tasks_eq, List.size_toArray] at hlen
  by_cases ht : t < Q.idx Q.P 0
  · obtain ⟨p, c, hp, hc, hidx, htask⟩ := Q.task_of_lt ht
    obtain ⟨b, hb, hsz⟩ := h.block hp hc
    rw [← hidx] at hb
    have htl : t < (tasksOf start (blocks parts rows)).length := by omega
    simp only [Parts.tlen, ht, ↓reduceIte, htask]
    rw [← hsz]
    unfold taskLen
    rw [List.getElem?_eq_getElem htl]
    simp only [Option.map_some, Option.getD_some]
    exact (tasksOf_block start (blocks parts rows) t htl b hb).symm
  · simp only [Parts.tlen, ht, ↓reduceIte]
    unfold taskLen
    rw [List.getElem?_eq_none (by omega)]
    rfl

/-- Task `t`'s first row is block `t`'s, `stop` past the last. -/
theorem PartsModel.tpos_eq {Q : Parts} {parts : List (β × Array UInt32)} {rows : β → Rows α}
    (h : PartsModel Q parts rows) (start : Nat) : ∀ t,
    Q.tpos start t = taskPos (tasksOf start (blocks parts rows)) (start + total (blocks parts rows)) t
  | 0 => by
    rw [(tasks_consecutive start (blocks parts rows)).2.1]
    simp [Parts.tpos]
  | t + 1 => by
    rw [Q.tpos_consecutive start t, (tasks_consecutive start (blocks parts rows)).1 t,
      h.tpos_eq start t, h.tlen_eq start t]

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


/-- **An appended row's part, chunk and place**: row `i` of the table, from `start` on, is row `j` of chunk `c` of part `p`,
advanced by its part's offsets. -/
theorem PartsModel.row [Row α] [Inhabited α] {Q : Parts} {parts : List (β × Array UInt32)} {rows : β → Rows α}
    (hP : PartsModel Q parts rows) (start : Nat) {i : Nat} (hi0 : start ≤ i)
    (hin : i < start + total (blocks parts rows)) :
    ∃ p, ∃ hp : p < parts.length, ∃ c, ∃ hc : c < (rows parts[p].1).chunks.size, ∃ j,
      ∃ hj : j < (rows parts[p].1).chunks[c].size, p < Q.P ∧ c < Q.nc p ∧ j < Q.cl p c ∧ i = start + Q.rowsBefore p c + j ∧
        rowAt (blocks parts rows) start i = Row.advance parts[p].2 (rows parts[p].1).chunks[c][j] := by
  set bs := blocks parts rows
  have hn := hP.idx_eq start
  obtain ⟨-, h0, hN⟩ := tasks_consecutive start bs
  have hsz : (Rows.tasks start parts rows).1.size = (tasksOf start bs).length := by
    rw [tasks_eq, List.size_toArray]
  have hpos : ∀ t, Q.tpos start t = taskPos (tasksOf start bs) (start + total bs) t := hP.tpos_eq start
  obtain ⟨t, ht, h1, h2⟩ := consecutive_cover (Q.tpos_consecutive start)
    (show Q.tpos start 0 ≤ i by rw [hpos, h0]; exact hi0) (Q.idx Q.P 0) (by rw [hpos, hn, hsz, hN]; exact hin)
  obtain ⟨p, c, hpP, hcN, rfl, -⟩ := Q.task_of_lt ht
  have hp : p < parts.length := hP.P ▸ hpP
  have hc : c < (rows parts[p].1).chunks.size := hP.nc p hp ▸ hcN
  have htp : Q.tpos start (Q.idx p c) = start + Q.rowsBefore p c := Q.tpos_idx start hpP (Nat.le_of_lt hcN)
  have htl : Q.tlen (Q.idx p c) = Q.cl p c := Q.tlen_idx hpP hcN
  have hj : i - Q.tpos start (Q.idx p c) < Q.cl p c := by omega
  have hjc : i - Q.tpos start (Q.idx p c) < (rows parts[p].1).chunks[c].size := hP.cl p hp c hc ▸ hj
  refine ⟨p, hp, c, hc, _, hjc, hpP, hcN, hj, by omega, ?_⟩
  have hbt := hP.block_eq hp hc
  have htl' : Q.idx p c < (tasksOf start bs).length := by rw [← hsz, ← hn]; exact ht
  obtain ⟨e1, e2⟩ := tasksOf_getElem start bs _ htl' _ hbt
  have e3 : (tasksOf start bs)[Q.idx p c].2.2 = Q.tpos start (Q.idx p c) := by
    rw [hpos]
    simp [taskPos, List.getElem?_eq_getElem htl']
  have key := rowAt_task start bs _ htl' (i - Q.tpos start (Q.idx p c)) (by rw [e1]; exact hjc)
  revert key e1 e2 e3
  generalize (tasksOf start bs)[Q.idx p c] = x
  obtain ⟨x1, x2, x3⟩ := x
  intro e1 e2 e3 key
  simp only at e1 e2 e3
  subst e1 e2 e3
  rw [show Q.tpos start (Q.idx p c) + (i - Q.tpos start (Q.idx p c)) = i by omega] at key
  exact key

/-- The parts' rows are the model's appended rows. -/
theorem PartsModel.total {Q : Parts} {parts : List (β × Array UInt32)} {rows : β → Rows α}
    (hP : PartsModel Q parts rows) : Q.rowsBefore Q.P 0 = total (blocks parts rows) := by
  have h1 := Q.tpos_idx0 0 Q.P le_rfl
  have hN := (tasks_consecutive 0 (blocks parts rows)).2.2
  have hn := hP.idx_eq 0
  rw [tasks_eq, List.size_toArray] at hn
  rw [hP.tpos_eq 0, hn, hN] at h1
  omega

/-! ## A row in memory -/

/-- **A row's layout in memory**: a row of kind `k` as the tables read it (`toT`), at `a` in `d` (`rowAt`): it reads the row's
bytes only, wherever they are; its `pc` and its `bytecode_read` are `u32`s at the kind's offsets; and with another
`bytecode_read`, the other bytes the same, it is the row with that `bytecode_read`. -/
structure RowMem (k : RowKind) [Row α] (toT : α → γ) (rowAt : DataMem → BitVec 64 → γ → Prop) : Prop where
  agree : ∀ {d d' : DataMem} {a a' : BitVec 64} {r : γ}, rowAt d a r →
    (∀ b < k.size, d'.get? (a' + BitVec.ofNat 64 b) = d.get? (a + BitVec.ofNat 64 b)) → rowAt d' a' r
  pc : ∀ {d : DataMem} {a : BitVec 64} {r : α}, rowAt d a (toT r) → WordAt d (a + BitVec.ofNat 64 k.pcOff) 4 (Row.pc r).toNat
  br : ∀ {d : DataMem} {a : BitVec 64} {r : α}, rowAt d a (toT r) →
    WordAt d (a + BitVec.ofNat 64 k.brOff) 4 (Row.bytecodeRead r).toNat
  set : ∀ {d d' : DataMem} {a a' : BitVec 64} {r : α} {v : UInt32}, rowAt d a (toT r) →
    (∀ b < k.size, ¬ (k.brOff ≤ b ∧ b < k.brOff + 4) → (d.get? (a + BitVec.ofNat 64 b)).isSome →
      d'.get? (a' + BitVec.ofNat 64 b) = d.get? (a + BitVec.ofNat 64 b)) →
    WordAt d' (a' + BitVec.ofNat 64 k.brOff) 4 v.toNat → rowAt d' a' (toT (Row.setBytecodeRead r v))

section
variable {d d' : DataMem} {a a' : BitVec 64}

theorem wordAt_eq {n v v' : Nat} (h : WordAt d a n v) (h' : WordAt d a n v') : v = v' := h.2.symm.trans h'.2

/-- A word whose bytes are at another place. -/
theorem wordAt_move {n v : Nat} (h : WordAt d a n v)
    (he : ∀ i < n, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : WordAt d' a' n v := by
  refine ⟨fun i hi ↦ by rw [he i hi]; exact h.1 i hi, ?_⟩
  rw [← h.2]
  unfold wordOf
  congr 1
  exact List.map_congr_left fun i hi ↦ by rw [he i (List.mem_range.mp hi)]

theorem word_mv {o n v : Nat} (h : ∀ i < n, (d.get? (a + BitVec.ofNat 64 (o + i))).isSome →
    d'.get? (a' + BitVec.ofNat 64 (o + i)) = d.get? (a + BitVec.ofNat 64 (o + i)))
    (hw : WordAt d (a + BitVec.ofNat 64 o) n v) : WordAt d' (a' + BitVec.ofNat 64 o) n v :=
  wordAt_move hw fun i hi ↦ by
    have hm := hw.1 i hi
    rw [ProverAsm.Runtime.add_ofNat_add_ofNat] at hm ⊢
    rw [ProverAsm.Runtime.add_ofNat_add_ofNat]
    exact h i hi hm

theorem word_zero {n v : Nat} (h : WordAt d a n v) : WordAt d (a + BitVec.ofNat 64 0) n v := by
  rw [BitVec.add_zero]; exact h

theorem zero_word {n v : Nat} (h : WordAt d (a + BitVec.ofNat 64 0) n v) : WordAt d a n v := by
  rw [BitVec.add_zero] at h; exact h

end

theorem xrow_mem : RowMem .drow Xrow.toTables XrowAt where
  agree := fun ⟨h0, h1, h2, h3, h4, h5⟩ h ↦
    have m {o v : Nat} (ho : o + 4 ≤ 24) := fun hw ↦ word_mv (o := o) (n := 4) (v := v)
      (fun i hi _ ↦ h _ (show o + i < 24 by omega)) hw
    ⟨zero_word (m (by decide) (word_zero h0)), m (by decide) h1, m (by decide) h2, m (by decide) h3, m (by decide) h4, m (by decide) h5⟩
  pc := fun h ↦ word_zero h.1
  br := fun h ↦ h.2.2.2.2.2
  set := fun ⟨h0, h1, h2, h3, h4, _⟩ h hv ↦
    have m {o v : Nat} (ho : o + 4 ≤ 20) := fun hw ↦ word_mv (o := o) (n := 4) (v := v)
      (fun i hi hm ↦ h _ (show o + i < 24 by omega) (show ¬ (20 ≤ o + i ∧ _) by omega) hm) hw
    ⟨zero_word (m (by decide) (word_zero h0)), m (by decide) h1, m (by decide) h2, m (by decide) h3, m (by decide) h4, hv⟩

theorem drow_mem : RowMem .drow Drow.toTables DrowAt where
  agree := fun ⟨h0, h1, h2, h3, h4, h5⟩ h ↦
    have m {o v : Nat} (ho : o + 4 ≤ 24) := fun hw ↦ word_mv (o := o) (n := 4) (v := v)
      (fun i hi _ ↦ h _ (show o + i < 24 by omega)) hw
    ⟨zero_word (m (by decide) (word_zero h0)), m (by decide) h1, m (by decide) h2, m (by decide) h3, m (by decide) h4, m (by decide) h5⟩
  pc := fun h ↦ word_zero h.1
  br := fun h ↦ h.2.2.2.2.2
  set := fun ⟨h0, h1, h2, h3, h4, _⟩ h hv ↦
    have m {o v : Nat} (ho : o + 4 ≤ 20) := fun hw ↦ word_mv (o := o) (n := 4) (v := v)
      (fun i hi hm ↦ h _ (show o + i < 24 by omega) (show ¬ (20 ≤ o + i ∧ _) by omega) hm) hw
    ⟨zero_word (m (by decide) (word_zero h0)), m (by decide) h1, m (by decide) h2, m (by decide) h3, m (by decide) h4, hv⟩

theorem jrow_mem : RowMem .drow Jrow.toTables JrowAt where
  agree := fun ⟨h0, h1, h2, h3, h4, h5⟩ h ↦
    have m {o v : Nat} (ho : o + 4 ≤ 24) := fun hw ↦ word_mv (o := o) (n := 4) (v := v)
      (fun i hi _ ↦ h _ (show o + i < 24 by omega)) hw
    ⟨zero_word (m (by decide) (word_zero h0)), m (by decide) h1, m (by decide) h2, m (by decide) h3, m (by decide) h4, m (by decide) h5⟩
  pc := fun h ↦ word_zero h.1
  br := fun h ↦ h.2.2.2.2.2
  set := fun ⟨h0, h1, h2, h3, h4, _⟩ h hv ↦
    have m {o v : Nat} (ho : o + 4 ≤ 20) := fun hw ↦ word_mv (o := o) (n := 4) (v := v)
      (fun i hi hm ↦ h _ (show o + i < 24 by omega) (show ¬ (20 ≤ o + i ∧ _) by omega) hm) hw
    ⟨zero_word (m (by decide) (word_zero h0)), m (by decide) h1, m (by decide) h2, m (by decide) h3, m (by decide) h4, hv⟩

theorem srow_mem : RowMem .srow Srow.toTables SrowAt where
  agree := fun ⟨h0, h1, h2, h3⟩ h ↦
    have m {o v : Nat} (ho : o + 4 ≤ 16) := fun hw ↦ word_mv (o := o) (n := 4) (v := v)
      (fun i hi _ ↦ h _ (show o + i < 16 by omega)) hw
    ⟨zero_word (m (by decide) (word_zero h0)), m (by decide) h1, m (by decide) h2, m (by decide) h3⟩
  pc := fun h ↦ word_zero h.1
  br := fun h ↦ h.2.2.2
  set := fun ⟨h0, h1, h2, _⟩ h hv ↦
    have m {o v : Nat} (ho : o + 4 ≤ 12) := fun hw ↦ word_mv (o := o) (n := 4) (v := v)
      (fun i hi hm ↦ h _ (show o + i < 16 by omega) (show ¬ (12 ≤ o + i ∧ _) by omega) hm) hw
    ⟨zero_word (m (by decide) (word_zero h0)), m (by decide) h1, m (by decide) h2, hv⟩

theorem krow_mem : RowMem .krow Krow.toTables KrowAt where
  agree := fun ⟨s0, h0, s1, h1, h2, h3, h4, h5⟩ h ↦
    have m {o n v : Nat} (ho : o + n ≤ 176) := fun hw ↦ word_mv (o := o) (n := n) (v := v)
      (fun i hi _ ↦ h _ (show o + i < 176 by omega)) hw
    ⟨s0, fun j hj ↦ m (by omega) (h0 j hj), s1, fun j hj ↦ m (by omega) (h1 j hj), m (by decide) h2, m (by decide) h3,
      m (by decide) h4, m (by decide) h5⟩
  pc := fun h ↦ h.2.2.2.2.2.1
  br := fun h ↦ h.2.2.2.2.2.2.2
  set := fun ⟨s0, h0, s1, h1, h2, h3, h4, _⟩ h hv ↦
    have m {o n v : Nat} (ho : o + n ≤ 168) := fun hw ↦ word_mv (o := o) (n := n) (v := v)
      (fun i hi hm ↦ h _ (show o + i < 176 by omega) (show ¬ (168 ≤ o + i ∧ _) by omega) hm) hw
    ⟨s0, fun j hj ↦ m (by omega) (h0 j hj), s1, fun j hj ↦ m (by omega) (h1 j hj), m (by decide) h2, m (by decide) h3,
      m (by decide) h4, hv⟩

/-! ## A table's rows in memory -/

/-- **A `Rows<T>` at `a` holds `rows`** (`size` bytes a row, as `rowAt` says): its length at `24`; its chunks' `Vec`'s pointer
at `8` and length at `16`; row `i` in chunk `i / 2 ^ 14`, whose `Vec`'s pointer and length are at `8` and `16` of its entry.
`Contract.Layout.RowsAt` without the capacities and the pointers' alignment. -/
def RowsIn (size : Nat) (rowAt : DataMem → BitVec 64 → γ → Prop) (d : DataMem) (a : BitVec 64) (rows : Array γ) : Prop :=
  WordAt d (a + BitVec.ofNat 64 24) 8 rows.size ∧ ∃ (cp : BitVec 64) (nc : Nat), WordAt d (a + 8#64) 8 cp.toNat ∧
    WordAt d (a + 16#64) 8 nc ∧ ∀ i (h : i < rows.size), i / 16384 < nc ∧ NoWrap (centry cp (i / 16384)) 24 ∧
      ∃ (p : BitVec 64) (len : Nat), WordAt d (centry cp (i / 16384) + 8#64) 8 p.toNat ∧
        WordAt d (centry cp (i / 16384) + 16#64) 8 len ∧ i % 16384 < len ∧
        NoWrap (p + BitVec.ofNat 64 (size * (i % 16384))) size ∧ rowAt d (p + BitVec.ofNat 64 (size * (i % 16384))) rows[i]

/-- **The parts' chunks hold the model's rows**, in memory `M`: row `j` of chunk `c` of part `p` from `src p c`; its pc below the
part's offsets' count; the offsets the model's, `u32`s from `op p`. -/
structure SrcIn [Row α] (size : Nat) (toT : α → γ) (rowAt : DataMem → BitVec 64 → γ → Prop) (Q : Parts)
    (parts : List (β × Array UInt32)) (rows : β → Rows α) (src : Nat → Nat → BitVec 64) (M : DataMem) : Prop where
  row : ∀ p (hp : p < parts.length) c (hc : c < (rows parts[p].1).chunks.size) j
    (hj : j < (rows parts[p].1).chunks[c].size), rowAt M (src p c + BitVec.ofNat 64 (size * j)) (toT (rows parts[p].1).chunks[c][j])
  pc : ∀ p (hp : p < parts.length) c (hc : c < (rows parts[p].1).chunks.size) j
    (hj : j < (rows parts[p].1).chunks[c].size), (Row.pc (rows parts[p].1).chunks[c][j]).toNat < parts[p].2.size
  offs : ∀ p (hp : p < parts.length) k (hk : k < parts[p].2.size),
    WordAt M (Q.op p + BitVec.ofNat 64 (4 * k)) 4 parts[p].2[k].toNat

/-- `RowsIn` from the trace's own layout. -/
theorem RowsIn.of_rowsAt {size : Nat} {rowAt : DataMem → BitVec 64 → γ → Prop} {d : DataMem} {a : BitVec 64} {rows : Array γ}
    (h : ProverAsm.Contract.Layout.RowsAt size rowAt d a rows) : RowsIn size rowAt d a rows := by
  have w : ∀ {a : BitVec 64} {n : Nat}, ProverAsm.Statement.Commit.UsizeAt d a n → WordAt d a 8 n := fun h ↦
    ProverAsm.Bus.X64.wordAt_of_usizeAt h
  obtain ⟨-, hn, cp, nc, ⟨_, -, hp, hl, -⟩, hr⟩ := h
  refine ⟨w hn, cp, nc, w hp, w hl, fun i hi ↦ ?_⟩
  obtain ⟨h1, h2, p, len, ⟨_, -, hp', hl', -⟩, h3, h4, h5⟩ := hr i hi
  exact ⟨h1, h2, p, len, w hp', w hl', h3, h4, h5⟩

namespace Body

variable [Kraken.Labels] {C : CallG} {m : MachineData} {tb : Tbl} {hc : VecHdr} {cp : Nat → BitVec 64} {d M : DataMem}

omit [Kraken.Labels] in
/-- A row does not wrap around where its chunk does not. -/
theorem row_noWrap {i : Nat} (hw : NoWrap (cp (i / 16384)) tb.cb) : NoWrap (rowAddr tb.kind cp i) tb.kind.size := by
  have ecb : tb.cb = tb.kind.size * 16384 := Nat.mul_comm _ _
  rw [ecb] at hw
  have hs : 0 < tb.kind.size := by cases tb.kind <;> decide
  have h1 : tb.kind.size * (i % 16384) + tb.kind.size ≤ tb.kind.size * 16384 := by
    have := Nat.mul_le_mul_left tb.kind.size (show i % 16384 + 1 ≤ 16384 by omega)
    rwa [Nat.mul_succ] at this
  unfold NoWrap at hw ⊢
  unfold rowAddr
  rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
  omega

/-- **A finished table holds its old rows and the model's appended rows.** `l` are the rows at the entry `m`, as many as the
table's length `C.start tb`; `M` is the memory in which the parts' rows are read (`C.bytes`). -/
theorem TabOut.rowsIn [Row α] [Inhabited α] {toT : α → γ} {rowAt : DataMem → BitVec 64 → γ → Prop}
    (hk : RowMem tb.kind toT rowAt) {l : List α} {parts : List (β × Array UInt32)} {rows : β → Rows α}
    (h : TabOut tb C m hc cp d) (hnw : NoWrap hc.ptr (24 * hc.cap.toNat)) (hl : l.length = C.start tb)
    (hold : RowsIn tb.kind.size rowAt m.dmem (C.sf + BitVec.ofNat 64 tb.H) (l.map toT).toArray)
    (hvec : RawVecAt m.dmem (C.sf + BitVec.ofNat 64 tb.H) (C.hc0 tb))
    (hcnt : WordAt m.dmem (C.sf + BitVec.ofNat 64 tb.H + 16#64) 8 (C.c0 tb))
    (hptr : ∀ c < C.c0 tb, WordAt m.dmem (centry (C.hc0 tb).ptr c + 8#64) 8 (C.cp0 tb c).toNat)
    (hP : PartsModel (C.Q tb) parts rows) (hS : SrcIn tb.kind.size toT rowAt (C.Q tb) parts rows (C.src tb) M)
    (hb : C.bytes tb = (C.Q tb).byRow (C.start tb) (rowVal tb.kind (C.Q tb) (C.src tb) M)) :
    RowsIn tb.kind.size rowAt d (C.sf + BitVec.ofNat 64 tb.H) ((l ++ Rows.appended parts rows).map toT).toArray := by
  have hlen : (Rows.appended parts rows).length = (C.Q tb).rowsBefore (C.Q tb).P 0 := by
    rw [appended_eq, length_seqOf, hP.total]
  have hsz : ((l ++ Rows.appended parts rows).map toT).toArray.size = rowsE C tb := by
    simp only [List.size_toArray, List.length_map, List.length_append]
    rw [hl, hlen]
  obtain ⟨-, cpO, ncO, o1, o2, hO⟩ := hold
  obtain rfl : ncO = C.c0 tb := wordAt_eq o2 hcnt
  obtain rfl : cpO = (C.hc0 tb).ptr := BitVec.eq_of_toNat_eq (wordAt_eq o1 hvec.2)
  simp only [List.size_toArray, List.length_map] at hO
  refine ⟨by rw [hsz]; exact h.len, hc.ptr, chunksOf (rowsE C tb), h.vec.2, h.cnt, fun i hi ↦ ?_⟩
  have hiE : i < rowsE C tb := by rw [← hsz]; exact hi
  have hE0 : rowsE C tb = C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0 := rfl
  have hcE : i / 16384 < chunksOf (rowsE C tb) := by unfold chunksOf; omega
  have hcap := Nat.lt_of_lt_of_le hcE h.cap
  have h63 := h.cap63
  have hlen' : ∃ len, WordAt d (centry hc.ptr (i / 16384) + 16#64) 8 len ∧ i % 16384 < len := by
    by_cases hs : C.start tb / 16384 ≤ i / 16384
    · refine ⟨_, h.lens _ hs hcE, ?_⟩
      unfold xLen
      omega
    · obtain ⟨hc0, -, p, len, -, hw, hlt, -⟩ := hO i (by omega)
      refine ⟨len, wordAt_move hw fun k hk ↦ ?_, hlt⟩
      have := h.ents _ hc0 (16 + k) (by omega) (.inr (by omega))
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ProverAsm.Runtime.add_ofNat_add_ofNat,
        ProverAsm.Runtime.add_ofNat_add_ofNat]
      exact this
  obtain ⟨len, hw16, hlt⟩ := hlen'
  refine ⟨hcE, ?_, cp (i / 16384), len, h.ptrs _ hcE, hw16, hlt, row_noWrap (h.wrap _ hcE), ?_⟩
  · unfold centry
    unfold NoWrap at hnw ⊢
    rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
    omega
  show rowAt d (rowAddr tb.kind cp i) _
  simp only [List.getElem_toArray, List.getElem_map]
  by_cases hs : i < C.start tb
  · -- An old row.
    obtain ⟨hc0, -, p, _, hp, -, -, -, hr⟩ := hO i (by omega)
    obtain rfl : p = C.cp0 tb (i / 16384) := BitVec.eq_of_toNat_eq (wordAt_eq hp (hptr _ hc0))
    rw [List.getElem_append_left (by omega)]
    simp only [List.getElem_toArray, List.getElem_map] at hr
    refine hk.agree hr fun b hb' ↦ ?_
    have hq : rowReg tb.kind cp i (rowAddr tb.kind cp i + BitVec.ofNat 64 b) := inRange_ofLt hb'
    rw [show C.cp0 tb (i / 16384) + BitVec.ofNat 64 (tb.kind.size * (i % 16384)) = rowAddr tb.kind cp i by
      unfold rowAddr; rw [h.old _ hc0]]
    exact h.kept _ hc0 _ (row_chunk hiE (h.wrap _ hcE) hq).2 fun i' h0 hE ↦
      rows_apart h.wrap h.sep i i' hiE hE (by omega) _ hq
  · -- An appended row.
    have hs' : C.start tb ≤ i := by omega
    obtain ⟨p, hp, c, hc', j, hj, hpP, hcN, hjN, ei, er⟩ := hP.row (C.start tb) hs' (by rw [← hP.total]; exact hiE)
    have eel : (l ++ Rows.appended parts rows)[i]'(by simpa using hi) =
        Row.advance parts[p].2 (rows parts[p].1).chunks[c][j] := by
      rw [← er, List.getElem_append_right (by omega)]
      unfold Rows.rowAt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [length_seqOf, ← hP.total]; omega), Option.getD_some]
      simp only [appended_eq, hl]
    rw [eel]
    have hr := hS.row p hp c hc' j hj
    have hpc := hS.pc p hp c hc' j hj
    have bytes : ∀ b < tb.kind.size, d.get? (rowAddr tb.kind cp i + BitVec.ofNat 64 b) =
        some (rowVal tb.kind (C.Q tb) (C.src tb) M p c j b) := fun b hb' ↦ by
      rw [h.rows i hs' hiE b hb', hb]
      conv => lhs; rw [ei]
      rw [Parts.byRow_eq _ _ _ hpP hcN hjN]
    have hbo : tb.kind.brOff + 4 ≤ tb.kind.size := by cases tb.kind <;> decide
    refine hk.set hr (fun b hb' hn hm ↦ ?_) (wordAt_of_digits (UInt32.toNat_lt _) fun b hb' ↦ ?_)
    · rw [bytes b hb']
      unfold rowVal
      simp only [hn, ↓reduceIte]
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hm
      rw [hv, Option.getD_some]
    · rw [ProverAsm.Runtime.add_ofNat_add_ofNat, bytes _ (by omega)]
      unfold rowVal
      simp only [Nat.le_add_right, Nat.add_lt_add_left hb', and_self, ↓reduceIte, Nat.add_sub_cancel_left]
      rw [(hk.br hr).2, (hk.pc hr).2, (hS.offs p hp _ hpc).2, UInt32.toNat_add, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem hpc, Option.getD_some]
      rfl

end Body

end

end ProverX64V3Clmul.Trace.Append

#guard_axioms ProverX64V3Clmul.Trace.Append.PartsModel.row
#guard_axioms ProverX64V3Clmul.Trace.Append.PartsModel.total
#guard_axioms ProverX64V3Clmul.Trace.Append.xrow_mem
#guard_axioms ProverX64V3Clmul.Trace.Append.srow_mem
#guard_axioms ProverX64V3Clmul.Trace.Append.drow_mem
#guard_axioms ProverX64V3Clmul.Trace.Append.jrow_mem
#guard_axioms ProverX64V3Clmul.Trace.Append.krow_mem
#guard_axioms ProverX64V3Clmul.Trace.Append.RowsIn.of_rowsAt
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.TabOut.rowsIn
