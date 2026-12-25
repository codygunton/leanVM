module

public import ProverX64V3Clmul.Trace.Append.Glue
public import ProverAsm.Model.Trace.Site

/-!
# A table's dispatch on the machine, as the model's `append` (x86-64)

The machine proofs number the tasks by part and chunk (`Parts`: `Parts.idx`, `Parts.tpos`,
`Parts.tlen`); the model numbers its blocks in a flat list (`blocks`, `tasksOf`, `taskPos`,
`taskLen`). Where the machine's parts are the model's (`PartsModel`: as many parts, each part's
chunks, each chunk's rows), the two numberings agree (`tlen_eq`, `tpos_eq`, `idx_eq`), so the rows a
dispatch writes (`AppendPost` with the machine's numbering, the rows' bytes `bytes`) are the rows
`append_site_model` takes, where `bytes` encodes the model's appended rows (`appendPost_model`), and
`set_rows_model` gives the model's rows.
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.Trace ProverAsm.Model.Trace.Rows

@[expose] public section

variable {α β : Type}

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
  · obtain ⟨hp, hc, hidx⟩ := Q.task_ok ht
    obtain ⟨b, hb, hsz⟩ := h.block hp hc
    rw [hidx] at hb
    have htl : t < (tasksOf start (blocks parts rows)).length := by omega
    simp only [Parts.tlen, ht, ↓reduceIte]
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

/-- **The rows a dispatch writes, as the model's**: `AppendPost` with the machine's numbering of the
tasks (`Parts.tpos`, `Parts.idx`) and bytes `bytes` that encode, on the appended rows, the model's
appended rows (`rowAt`, by `enc`), is `AppendPost` with the model's numbering and encoding, the
hypothesis of `append_site_model`. -/
theorem appendPost_model [Row α] [Inhabited α] {Q : Parts} {parts : List (β × Array UInt32)}
    {rows : β → Rows α} (h : PartsModel Q parts rows) (r : Rows α) (enc : α → Nat → UInt8)
    {k : RowKind} {cp : Nat → BitVec 64} {bytes : Nat → Nat → UInt8} {S : Nat} {σ : RtState} {T : Nat}
    {lines : Nat → BitVec 64 × Nat} {m m' : MachineData}
    (hb : ∀ i, r.len ≤ i → i < r.len + total (blocks parts rows) → ∀ b < k.size,
      bytes i b = enc (rowAt (blocks parts rows) r.len i) b)
    (hp : AppendPost k cp bytes (Q.tpos r.len) (Q.idx Q.P 0) S σ T lines m m') :
    AppendPost k cp (fun i ↦ enc (rowAt (blocks parts rows) r.len i))
      (taskPos (tasksOf r.len (blocks parts rows)) (r.len + total (blocks parts rows)))
      (Rows.tasks r.len parts rows).1.size S σ T lines m m' := by
  have hpos : Q.tpos r.len = taskPos (tasksOf r.len (blocks parts rows)) (r.len + total (blocks parts rows)) :=
    funext (h.tpos_eq r.len)
  have hn := h.idx_eq r.len
  obtain ⟨-, h0, hN⟩ := tasks_consecutive r.len (blocks parts rows)
  have hsz : (Rows.tasks r.len parts rows).1.size = (tasksOf r.len (blocks parts rows)).length := by
    rw [tasks_eq, List.size_toArray]
  obtain ⟨hby, hsv⟩ := hp
  rw [hpos, hn] at hby
  refine ⟨fun q hq ↦ ⟨fun i hi0 hin hr ↦ ?_, (hby q hq).2⟩, hsv⟩
  rw [(hby q hq).1 i hi0 hin hr]
  rw [h0] at hi0
  rw [hsz, hN] at hin
  rw [hb i hi0 hin _ hr]

end

end ProverX64V3Clmul.Trace.Append
