module

public import ProverAsm.Contract.Bus.Callees
public import ProverAsm.Contract.Bus.Rows.Balance
public import ProverAsm.Model.Bus.Leaves.BalanceBlocks
public import ProverAsm.Model.Bus.Leaves.Filled
public import ProverAsm.Model.Witness.Columns.Cols
import ProverAsm.Model.Witness.Columns.Witness
import ProverAsm.Model.End.WitnessFits
import ProverAsm.Heavy

/-!
# What the leaves' blocks read

On the witness of an execution each term of each `LeafBlock` reads columns with at least the block's real rows, and a block has few terms (`reads_sides`). The groups' blocks are such blocks, or the deltas of two of one
shape, so the same holds of them (`reads_group`).
-/

namespace ProverAsm.Bus.X64.Balance.Leaves

open LeanVM LeanVM.Parameters LeanVM.Extraction LeanVM.Prover ProverAsm.Model.Bus.Leaves
open LeanVM.Protocol.Verifier hiding addTerm
open ProverAsm.Contract.Bus.Callees (srcCols)
open ProverAsm.Model.Bus.Balance (coordOfForm offsetAtom offsetCoord tableBlock)

@[expose] public section

/-- The block has at most `N` terms, and not too many real rows; each term reads columns of at least the block's real rows. -/
def Reads (cols : Array (Array K)) (N : Nat) (b : LeafBlock) : Prop := b.terms.size ≤ N ∧ b.rows ≤ 2 ^ 40 ∧ ∀ u ∈ b.terms, ∀ i ∈ srcCols u.1, b.rows ≤ (cols.getD i #[]).size

end

public section

/-! ## The terms -/

theorem mem_of_pop {α : Type} {a : Array α} {x : α} (h : x ∈ a.pop) : x ∈ a := by
  rw [← Array.mem_toList_iff, Array.toList_pop] at h
  exact Array.mem_toList_iff.mp (List.mem_of_mem_dropLast h)

theorem mem_swapRemove {α : Type} [Inhabited α] {a : Array α} {i : Nat} {x : α} (h : x ∈ swapRemove a i) : x ∈ a := by
  unfold swapRemove at h
  split at h
  · rename_i hi'
    have h := mem_of_pop h
    rw [Array.set!_eq_setIfInBounds] at h
    rcases Array.mem_or_eq_of_mem_setIfInBounds h with h | rfl
    · exact h
    · rw [Array.back!_eq_back?, Array.back?_eq_getElem?, Array.getElem?_eq_getElem (by omega)]
      exact Array.getElem_mem _
  · exact mem_of_pop h

theorem addTerm_all {P : Source → Prop} {ts : Array Term} {t : Term} (h : ∀ u ∈ ts, P u.1) (ht : P t.1) : ∀ u ∈ addTerm ts t, P u.1 := by
  intro u hu
  unfold addTerm at hu
  split at hu
  · rename_i i hi
    have hlt : i < ts.size := (Array.findIdx?_eq_some_iff_getElem.mp hi).1
    have hset : ∀ u ∈ ts.set! i (t.1, ts[i]!.2 + t.2), P u.1 := fun u hu ↦ by
      rw [Array.set!_eq_setIfInBounds] at hu
      rcases Array.mem_or_eq_of_mem_setIfInBounds hu with h' | rfl
      · exact h u h'
      · exact ht
    dsimp only at hu
    split at hu
    · exact hset u (mem_swapRemove hu)
    · exact hset u hu
  · rcases Array.mem_push.mp hu with h' | rfl
    · exact h u h'
    · exact ht

theorem size_addTerm (ts : Array Term) (t : Term) : (addTerm ts t).size ≤ ts.size + 1 := by
  unfold addTerm
  split
  · dsimp only
    split
    · unfold swapRemove
      split <;> simp <;> omega
    · simp
  · simp

theorem foldl_addTerm_all {P : Source → Prop} : ∀ (us : List Term) {ts : Array Term}, (∀ u ∈ ts, P u.1) → (∀ u ∈ us, P u.1) → ∀ u ∈ us.foldl addTerm ts, P u.1
  | [], _, h, _ => h
  | t :: us, _, h, hu => foldl_addTerm_all us (addTerm_all h (hu t List.mem_cons_self)) fun u h' ↦ hu u (List.mem_cons_of_mem _ h')

variable {P : Source → Prop} {pub : Nat}

/-- Each term's source among the pieces is as `P` says. -/
private abbrev Pieces (P : Source → Prop) (ps : List Piece) : Prop := ∀ s k, Piece.term s k ∈ ps → P s

theorem pushPieces_all (w : E) : ∀ (ps : List Piece) {st : Array Term × E}, (∀ u ∈ st.1, P u.1) → (∀ s k, Piece.term s k ∈ ps → P s) →
    (∀ u ∈ (ps.foldl (pushPiece w) st).1, P u.1) ∧ (ps.foldl (pushPiece w) st).1.size ≤ st.1.size + ps.length
  | [], _, h, _ => ⟨h, Nat.le_refl _⟩
  | p :: ps, st, h, hp => by
    have hstep : (∀ u ∈ (pushPiece w st p).1, P u.1) ∧ (pushPiece w st p).1.size ≤ st.1.size + 1 := by
      match p with
      | .const _ => exact ⟨h, Nat.le_succ _⟩
      | .term s none => exact ⟨addTerm_all h (hp s _ List.mem_cons_self), size_addTerm _ _⟩
      | .term s (some _) => exact ⟨addTerm_all h (hp s _ List.mem_cons_self), size_addTerm _ _⟩
    obtain ⟨r1, r2⟩ := pushPieces_all w ps hstep.1 fun s k hs ↦ hp s k (List.mem_cons_of_mem _ hs)
    exact ⟨r1, by rw [List.foldl_cons, List.length_cons]; have := hstep.2; omega⟩

theorem leafBlock_all {side offset : Nat} {w : Array E} {beta : E} {blk : Block} (h : ∀ c ∈ blk.coords, ∀ s k, Piece.term s k ∈ c.pieces pub → P s) :
    (∀ u ∈ (leafBlock pub side offset w beta blk).terms, P u.1) ∧ (leafBlock pub side offset w beta blk).terms.size ≤ (blk.coords.map fun c ↦ (c.pieces pub).length).sum := by
  suffices ∀ (cs : List (Coord × Nat)) (st : Array Term × E), (∀ u ∈ st.1, P u.1) → (∀ c ∈ cs, ∀ s k, Piece.term s k ∈ c.1.pieces pub → P s) →
      (∀ u ∈ (cs.foldl (fun st ci ↦ pushTerms pub (w.getD ci.2 0) ci.1 st) st).1, P u.1) ∧
        (cs.foldl (fun st ci ↦ pushTerms pub (w.getD ci.2 0) ci.1 st) st).1.size ≤ st.1.size + (cs.map fun c ↦ (c.1.pieces pub).length).sum by
    have r := this blk.coords.zipIdx (#[], beta) (fun _ hu ↦ absurd hu (Array.not_mem_empty _)) fun c hc ↦ h c.1 (by
      obtain ⟨c, i⟩ := c
      exact (List.mem_zipIdx hc).2.2 ▸ List.getElem_mem _)
    refine ⟨r.1, r.2.trans (Nat.le_of_eq ?_)⟩
    rw [show (blk.coords.zipIdx.map fun c ↦ (c.1.pieces pub).length) = (blk.coords.zipIdx.map Prod.fst).map fun c ↦ (c.pieces pub).length from by rw [List.map_map]; rfl, List.zipIdx_map_fst]
    exact Nat.zero_add _
  intro cs
  induction cs with
  | nil => exact fun st hs _ ↦ ⟨hs, Nat.le_refl _⟩
  | cons c cs ih =>
    intro st hs hc
    have h1 := pushPieces_all (w.getD c.2 0) (c.1.pieces pub) hs (hc c List.mem_cons_self)
    have h2 := ih (pushTerms pub (w.getD c.2 0) c.1 st) h1.1 fun c' h' ↦ hc c' (List.mem_cons_of_mem _ h')
    refine ⟨h2.1, h2.2.trans ?_⟩
    have := h1.2
    rw [List.map_cons, List.sum_cons]
    unfold pushTerms
    omega

/-! ## A table's coordinates -/

/-- A term's coordinate reads the term's columns, from `base`. -/
theorem termB_pieces (base : Nat) (t : List Nat × E) :
    ((ofBalance (offsetAtom base (termB t))).pieces pub).length = 1 ∧ ∀ s k, Piece.term s k ∈ (ofBalance (offsetAtom base (termB t))).pieces pub → ∀ i ∈ srcCols s, ∃ j ∈ t.1, i = base + j := by
  obtain ⟨m, c⟩ := t
  match m with
  | [] => exact ⟨rfl, fun s k h ↦ by simp [termB, offsetAtom, ofBalance, Coord.pieces] at h⟩
  | [i] =>
    simp only [termB]
    split <;> refine ⟨rfl, fun s k h ↦ ?_⟩ <;> simp only [offsetAtom, ofBalance, Coord.pieces, List.mem_singleton, Piece.term.injEq] at h <;> obtain ⟨rfl, -⟩ := h <;>
      exact fun j hj ↦ ⟨i, List.mem_singleton_self i, List.mem_singleton.mp hj⟩
  | [i, i'] =>
    refine ⟨rfl, fun s k h ↦ ?_⟩
    simp only [termB, offsetAtom, ofBalance, Coord.pieces, List.mem_singleton, Piece.term.injEq] at h
    obtain ⟨rfl, -⟩ := h
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact ⟨i, List.mem_cons_self, rfl⟩
    · exact ⟨i', List.mem_cons_of_mem _ (List.mem_singleton_self i'), List.mem_singleton.mp hj⟩
  | _ :: _ :: _ :: _ => exact ⟨rfl, fun s k h ↦ by simp [termB, offsetAtom, ofBalance, Coord.pieces] at h⟩

theorem piecesList_eq : ∀ cs : List Coord, Coord.piecesList pub cs = cs.flatMap (Coord.pieces pub)
  | [] => rfl
  | c :: cs => by rw [Coord.piecesList, piecesList_eq cs, List.flatMap_cons]

/-- A form's coordinate reads the form's columns, from `base`. -/
theorem form_pieces (base : Nat) (f : Form) :
    ((ofBalance (offsetCoord base (coordOfForm f))).pieces pub).length ≤ f.terms.length ∧
      ∀ s k, Piece.term s k ∈ (ofBalance (offsetCoord base (coordOfForm f))).pieces pub → ∀ i ∈ srcCols s, ∃ t ∈ f.terms, ∃ j ∈ t.1, i = base + j := by
  have hsub : ∀ t ∈ f.terms.filter (fun t ↦ t.2 != 0), t ∈ f.terms := fun t ht ↦ (List.mem_filter.mp ht).1
  have hlen := List.length_filter_le (fun t : List Nat × E ↦ t.2 != 0) f.terms
  unfold coordOfForm
  generalize f.terms.filter (fun t ↦ t.2 != 0) = ts at hsub hlen ⊢
  dsimp only
  change ((ofBalance (offsetCoord base (match ts.map termB with
    | [t] => t
    | _ => .sum (ts.map termB)))).pieces pub).length ≤ _ ∧ ∀ s k, Piece.term s k ∈ (ofBalance (offsetCoord base (match ts.map termB with
    | [t] => t
    | _ => .sum (ts.map termB)))).pieces pub → _
  have atom : ∀ t, offsetCoord base (termB t) = offsetAtom base (termB t) := fun ⟨m, c⟩ ↦ by
    match m with
    | [] => rfl
    | [i] => simp only [termB]; split <;> rfl
    | [_, _] => rfl
    | _ :: _ :: _ :: _ => rfl
  have many : ((ofBalance (offsetCoord base (.sum (ts.map termB)))).pieces pub).length ≤ f.terms.length ∧
      ∀ s k, Piece.term s k ∈ (ofBalance (offsetCoord base (.sum (ts.map termB)))).pieces pub → ∀ i ∈ srcCols s, ∃ t ∈ f.terms, ∃ j ∈ t.1, i = base + j := by
    have e : (ofBalance (offsetCoord base (.sum (ts.map termB)))).pieces pub = ts.flatMap fun t ↦ (ofBalance (offsetAtom base (termB t))).pieces pub := by
      simp only [offsetCoord, ofBalance, Coord.pieces, ofBalanceList_eq, piecesList_eq, List.flatMap_map, List.map_map, Function.comp_def]
    rw [e]
    constructor
    · refine Nat.le_trans (Nat.le_of_eq ?_) hlen
      simp only [List.length_flatMap, (termB_pieces base _).1, List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_one]
    · intro s k hs i hi
      obtain ⟨t, ht, hs⟩ := List.mem_flatMap.mp hs
      exact ⟨t, hsub t ht, (termB_pieces base t).2 s k hs i hi⟩
  match ts, hsub, hlen, many with
  | [t], hsub, hlen, _ =>
    simp only [List.map_cons, List.map_nil, atom]
    exact ⟨((termB_pieces base t).1).le.trans hlen, fun s k hs i hi ↦ ⟨t, hsub t (List.mem_singleton_self t), (termB_pieces base t).2 s k hs i hi⟩⟩
  | [], _, _, many => exact many
  | _ :: _ :: _, _, _, many => exact many

/-- Each flush of each table has few terms. -/
private def flushesSmall : Bool := tables.all fun t ↦ (t.flushes.push ++ t.flushes.pull).all fun c ↦ decide ((c.map fun f ↦ f.terms.length).sum ≤ 2 ^ 20)

private theorem flushesSmall_true : flushesSmall = true := by decide +kernel

/-- The tables' columns are after the framework's, each in its table. -/
private theorem table_index : ∀ t < 6, ∀ j < (tables.getD t default).width, 6 ≤ globalColumnBases.getD t 0 + j ∧ globalColumnBases.getD t 0 + j < 210 ∧ tableIndexOf (globalColumnBases.getD t 0 + j) = t := by decide +kernel

/-- **A table's block**: few terms; its columns are its table's, at its height; its real rows are within its height. -/
theorem busBlock_facts {rows : List Nat} {b : BusBlock} (hr : rows.length = 6)
    (hb : b ∈ (busBlocks (List.zipWith (fun n floor ↦ max (log2Ceil n) floor) rows tableLogFloors) rows).1 ++ (busBlocks (List.zipWith (fun n floor ↦ max (log2Ceil n) floor) rows tableLogFloors) rows).2.1 ++
      (busBlocks (List.zipWith (fun n floor ↦ max (log2Ceil n) floor) rows tableLogFloors) rows).2.2) :
    (b.coordinates.map fun f ↦ f.terms.length).sum ≤ 2 ^ 20 ∧ b.owner < 6 ∧ b.rows ∈ rows ∧ b.rows ≤ 2 ^ (List.zipWith (fun n floor ↦ max (log2Ceil n) floor) rows tableLogFloors).getD b.owner 0 := by
  have hS := flushesSmall_true
  unfold flushesSmall at hS
  rw [List.all_eq_true] at hS
  have row : ∀ t h n, (t, h, n) ∈ List.zip tables (List.zip (List.zipWith (fun n floor ↦ max (log2Ceil n) floor) rows tableLogFloors) rows) →
      t.opcode < 6 ∧ n ∈ rows ∧ n ≤ 2 ^ (List.zipWith (fun n floor ↦ max (log2Ceil n) floor) rows tableLogFloors).getD t.opcode 0 := by
    intro t h n hm
    match rows, hr with
    | [r0, r1, r2, r3, r4, r5], _ =>
      have up : ∀ r f, r ≤ 2 ^ max (log2Ceil r) f := fun r f ↦ ((ProverAsm.Model.End.log2Ceil_le_iff r _).mp (Nat.le_max_left _ _))
      simp only [tables, tableLogFloors, List.zipWith_cons_cons, List.zip_cons_cons, List.zip_nil_right, List.zipWith_nil_right, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> exact ⟨by decide, by simp, up _ _⟩
  simp only [busBlocks, List.mem_append, List.mem_flatMap, List.mem_map] at hb
  rcases hb with (⟨⟨t, h, n⟩, ht, c, hc, rfl⟩ | ⟨⟨t, h, n⟩, ht, c, hc, rfl⟩) | ⟨⟨t, h, n⟩, ht, l, hl, rfl⟩
  · exact ⟨of_decide_eq_true (List.all_eq_true.mp (hS t (List.of_mem_zip ht).1) c (List.mem_append_left _ hc)), row t h n ht⟩
  · exact ⟨of_decide_eq_true (List.all_eq_true.mp (hS t (List.of_mem_zip ht).1) c (List.mem_append_right _ hc)), row t h n ht⟩
  · exact ⟨by simp [Form.col], row t h n ht⟩

/-! ## The witness's columns -/

/-- The sizes of an execution's columns and of its bytecode's, and its layout's blocks. -/
theorem honest_sizes {L : Layout} {cols : Array (Array K)} (h : ProverAsm.Contract.Bus.Rows.HonestBus L cols) :
    cols.size = 210 ∧ (∀ c < 210, (cols.getD c #[]).size = 2 ^ ProverAsm.Model.Witness.Columns.kappaAt L.logMemory L.logBytecode L.tableLogHeights c) ∧
      L.bytecode.length = 2 ^ busBits * 2 ^ L.logBytecode ∧ L.logMemory ≤ 40 ∧ L.logBytecode ≤ 40 ∧ ∃ rows : List Nat, rows.length = 6 ∧ (∀ n ∈ rows, n ≤ 2 ^ 30) ∧ L.tableLogHeights = List.zipWith (fun n floor ↦ max (log2Ceil n) floor) rows tableLogFloors ∧
        (L.push, L.pull, L.count) = busBlocks L.tableLogHeights rows := by
  obtain ⟨prog, input, t, W, hW, rfl, rfl⟩ := h
  have hsz := (witness_build hW).2
  unfold witness? at hW
  split at hW
  swap
  · cases hW
  dsimp only at hW
  split at hW
  swap
  · cases hW
  rename_i steps _
  split at hW
  swap
  · cases hW
  obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp hW
  obtain ⟨hmem, hbc⟩ := ProverAsm.Model.Witness.Columns.rowsOf_sizes (powIndex t.logMemorySize) t.memory prog.logSize steps
  have hlog := ProverAsm.Model.Witness.Columns.logBytecode_eq hL
  have hlen := ProverAsm.Model.Witness.Columns.length_bytecodeWords prog
  have hbc := hbc.trans (congrArg (2 ^ ·) hlog.symm)
  have hmemL : L.logMemory = t.logMemorySize ∧ L.bytecode = bytecodeWords prog ∧ L.logMemory ≤ 40 ∧ L.logBytecode ≤ 40 ∧ ∃ rows : List Nat, rows.length = 6 ∧ (∀ n ∈ rows, n ≤ 2 ^ 30) ∧ L.tableLogHeights = List.zipWith (fun n floor ↦ max (log2Ceil n) floor) rows tableLogFloors ∧
      (L.push, L.pull, L.count) = busBlocks L.tableLogHeights rows := by
    unfold buildLayout at hL
    split at hL
    · cases hL
    · split at hL
      · rename_i hc
        cases hL
        exact ⟨rfl, rfl, hc.2.2.1.trans (by decide), hc.2.2.2.2.1.trans (by decide), _, hc.2.2.2.2.2, fun n hn ↦ of_decide_eq_true (List.all_eq_true.mp hc.2.2.2.1 n hn), rfl, rfl⟩
      · cases hL
  refine ⟨hsz, fun c hc ↦ ?_, ?_, hmemL.2.2⟩
  · have := ProverAsm.Model.Witness.Columns.size_colsOf t.memory _ L.tableLogHeights hmem hbc hc
    have e := hmemL.1
    rw [← e] at this
    exact this
  · show L.bytecode.length = 2 ^ busBits * 2 ^ L.logBytecode
    rw [hmemL.2.1, hlen, hlog, Nat.pow_add, Nat.mul_comm]
    rfl

/-- The bytecode's columns have one word for each instruction. -/
theorem size_publicCols {bc : Array K} {n : Nat} (h : bc.size = 2 ^ busBits * n) : (publicCols bc).size = 16 ∧ ∀ s < 16, ((publicCols bc).getD s #[]).size = n := by
  have hn : bc.size / 2 ^ busBits = n := by rw [h, Nat.mul_div_cancel_left _ (by decide)]
  refine ⟨by simp [publicCols, busBits], fun s hs ↦ ?_⟩
  have hs' : s < 2 ^ busBits := hs
  simp only [publicCols, hn]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hs', Option.getD_some, Array.size_extract, h]
  have : (s + 1) * n ≤ 2 ^ busBits * n := Nat.mul_le_mul_right _ hs'
  have e : (s + 1) * n = s * n + n := Nat.succ_mul s n
  show min ((s + 1) * n) (2 ^ busBits * n) - s * n = n
  omega

/-- **Each block of the three sides reads within the columns.** -/
theorem reads_sides {L : Layout} {cols : Array (Array K)} (h : ProverAsm.Contract.Bus.Rows.HonestBus L cols) (w : Array E) (beta : E) :
    ∀ b ∈ leafBlocks (busSides ((ProverAsm.Contract.Bus.Balance.sidesOf L).1.map ofBalanceBlock) ((ProverAsm.Contract.Bus.Balance.sidesOf L).2.1.map ofBalanceBlock)
      ((ProverAsm.Contract.Bus.Balance.sidesOf L).2.2.map ofBalanceBlock) w beta) cols.size, Reads (cols ++ publicCols L.bytecode.toArray) (2 ^ 20) b ∧ b.side < 3 := by
  obtain ⟨hsz, hcol, hbc, hlm, hlb, rows, hr, hr30, hh, hblk⟩ := honest_sizes h
  obtain ⟨hp, hps⟩ := size_publicCols (bc := L.bytecode.toArray) (n := 2 ^ L.logBytecode) (by rw [List.size_toArray, hbc])
  have getL : ∀ i < 210, ((cols ++ publicCols L.bytecode.toArray).getD i #[]).size = 2 ^ ProverAsm.Model.Witness.Columns.kappaAt L.logMemory L.logBytecode L.tableLogHeights i := fun i hi ↦ by
    rw [← hcol i hi, Array.getD_eq_getD_getElem?, Array.getElem?_append_left (by omega), ← Array.getD_eq_getD_getElem?]
  have getR : ∀ s < 16, ((cols ++ publicCols L.bytecode.toArray).getD (210 + s) #[]).size = 2 ^ L.logBytecode := fun s hs ↦ by
    rw [← hps s hs, Array.getD_eq_getD_getElem?, Array.getElem?_append_right (by omega), hsz, Nat.add_sub_cancel_left, ← Array.getD_eq_getD_getElem?]
  -- a block's coordinates are good
  have good : ∀ blk ∈ (ProverAsm.Contract.Bus.Balance.sidesOf L).1 ++ (ProverAsm.Contract.Bus.Balance.sidesOf L).2.1 ++ (ProverAsm.Contract.Bus.Balance.sidesOf L).2.2,
      blk.rows ≤ 2 ^ 40 ∧ ((ofBalanceBlock blk).coords.map fun c ↦ (c.pieces 210).length).sum ≤ 2 ^ 20 ∧
        ∀ c ∈ (ofBalanceBlock blk).coords, ∀ s k, Piece.term s k ∈ c.pieces 210 → ∀ i ∈ srcCols s, blk.rows ≤ ((cols ++ publicCols L.bytecode.toArray).getD i #[]).size := by
    have table : ∀ b ∈ L.push ++ L.pull ++ L.count, (tableBlock b).rows ≤ 2 ^ 40 ∧ ((ofBalanceBlock (tableBlock b)).coords.map fun c ↦ (c.pieces 210).length).sum ≤ 2 ^ 20 ∧
        ∀ c ∈ (ofBalanceBlock (tableBlock b)).coords, ∀ s k, Piece.term s k ∈ c.pieces 210 → ∀ i ∈ srcCols s, (tableBlock b).rows ≤ ((cols ++ publicCols L.bytecode.toArray).getD i #[]).size := by
      intro b hb
      have e1 : L.push = (busBlocks L.tableLogHeights rows).1 := by rw [← hblk]
      have e2 : L.pull = (busBlocks L.tableLogHeights rows).2.1 := by rw [← hblk]
      have e3 : L.count = (busBlocks L.tableLogHeights rows).2.2 := by rw [← hblk]
      rw [e1, e2, e3] at hb
      have hcols := (busBlocks_cols hb).1
      rw [hh] at hb
      obtain ⟨f1, f2, f4, f3⟩ := busBlock_facts hr hb
      rw [← hh] at f3
      simp only [ofBalanceBlock, tableBlock, List.map_map, Function.comp_def]
      refine ⟨(hr30 _ f4).trans (by decide), ?_, ?_⟩
      · refine Nat.le_trans (List.sum_le_sum fun f _ ↦ ?_) f1
        exact (form_pieces _ _).1.trans (ProverAsm.Model.Layout.Verifier.FormRs.ofForm_perm f).length_eq.le
      · intro c hc s k hs i hi
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hc
        obtain ⟨t, ht, j, hj, rfl⟩ := (form_pieces _ _).2 s k hs i hi
        have ht := (ProverAsm.Model.Layout.Verifier.FormRs.ofForm_perm f).mem_iff.mp ht
        have hj := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (hcols f hf) t ht) j hj)
        obtain ⟨g1, g2, g3⟩ := table_index b.owner f2 j hj
        rw [getL _ g2]
        simp only [ProverAsm.Model.Witness.Columns.kappaAt, show ¬ globalColumnBases.getD b.owner 0 + j < 4 by omega, show ¬ globalColumnBases.getD b.owner 0 + j = 4 by omega,
          show ¬ globalColumnBases.getD b.owner 0 + j = 5 by omega, ite_false, g3]
        exact f3
    have mem4 : ∀ i < 4, 2 ^ L.logMemory ≤ ((cols ++ publicCols L.bytecode.toArray).getD i #[]).size := fun i hi ↦ by
      rw [getL i (by omega)]
      simp only [ProverAsm.Model.Witness.Columns.kappaAt, hi, ite_true, Nat.le_refl]
    have bc4 : 2 ^ L.logBytecode ≤ ((cols ++ publicCols L.bytecode.toArray).getD 4 #[]).size := by
      rw [getL 4 (by decide)]
      exact Nat.le_refl _
    have few : ∀ cs : List Coord, (∀ c ∈ cs, (c.pieces 210).length ≤ 1) → cs.length ≤ 2 ^ 20 → (cs.map fun c ↦ (c.pieces 210).length).sum ≤ 2 ^ 20 := by
      intro cs hcs hl
      refine Nat.le_trans (List.sum_le_length_nsmul _ 1 fun n hn ↦ ?_) (by rw [List.length_map, smul_eq_mul]; omega)
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hn
      exact hcs c hc
    have code : ∀ count : Coord, (∀ s k, Piece.term s k ∈ count.pieces 210 → ∀ i ∈ srcCols s, 2 ^ L.logBytecode ≤ ((cols ++ publicCols L.bytecode.toArray).getD i #[]).size) → (count.pieces 210).length ≤ 1 →
        ((bytecodeBlock L.logBytecode count).coords.map fun c ↦ (c.pieces 210).length).sum ≤ 2 ^ 20 ∧
          ∀ c ∈ (bytecodeBlock L.logBytecode count).coords, ∀ s k, Piece.term s k ∈ c.pieces 210 → ∀ i ∈ srcCols s, 2 ^ L.logBytecode ≤ ((cols ++ publicCols L.bytecode.toArray).getD i #[]).size := by
      intro count hc hl
      constructor
      · refine few _ (fun c hm ↦ ?_) ?_
        · unfold bytecodeBlock at hm
          rcases List.mem_append.mp hm with hm | hm
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl
            exacts [Nat.le_refl 1, Nat.le_refl 1, hl]
          · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hm
            exact Nat.le_refl 1
        · simp [bytecodeBlock, busBits]
      · intro c hm s k hs i hi
        unfold bytecodeBlock at hm
        rw [List.mem_append, List.mem_map] at hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with (rfl | rfl | rfl) | ⟨j, hj, rfl⟩
        · simp [Coord.pieces] at hs
        · simp only [Coord.pieces, List.mem_singleton, Piece.term.injEq] at hs
          obtain ⟨rfl, -⟩ := hs
          exact absurd hi List.not_mem_nil
        · exact hc s k hs i hi
        · simp only [Coord.pieces, List.mem_singleton, Piece.term.injEq] at hs
          obtain ⟨rfl, -⟩ := hs
          obtain rfl := List.mem_singleton.mp hi
          have hj := List.mem_range.mp hj
          exact (getR _ (by simp only [busBits] at hj; omega)).ge
    have frame : ∀ blk ∈ ProverAsm.Model.Bus.Balance.frameworkPush L.logMemory L.logBytecode ++ ProverAsm.Model.Bus.Balance.frameworkPull L.logMemory L.logBytecode,
        blk.rows ≤ 2 ^ 40 ∧ ((ofBalanceBlock blk).coords.map fun c ↦ (c.pieces 210).length).sum ≤ 2 ^ 20 ∧
          ∀ c ∈ (ofBalanceBlock blk).coords, ∀ s k, Piece.term s k ∈ c.pieces 210 → ∀ i ∈ srcCols s, blk.rows ≤ ((cols ++ publicCols L.bytecode.toArray).getD i #[]).size := by
      have m0 := mem4 0 (by decide)
      have m1 := mem4 1 (by decide)
      have m2 := mem4 2 (by decide)
      have m3 := mem4 3 (by decide)
      have c1 := code (.const 1) (fun s k h ↦ by simp [Coord.pieces] at h) (by simp [Coord.pieces])
      have c2 := code (.col bytecodeFinalCounters) (fun s k h i hi ↦ by
        simp only [Coord.pieces, List.mem_singleton, Piece.term.injEq] at h
        obtain ⟨rfl, -⟩ := h
        obtain rfl := List.mem_singleton.mp hi
        exact bc4) (by simp [Coord.pieces])
      intro blk hb
      simp only [ProverAsm.Model.Bus.Balance.frameworkPush, ProverAsm.Model.Bus.Balance.frameworkPull, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
      have mem : ∀ cs : List Coord, (∀ c ∈ cs, c = .index ∨ (∃ v, c = .const v) ∨ ∃ i < 4, c = .col i) → cs.length ≤ 6 → (cs.map fun c ↦ (c.pieces 210).length).sum ≤ 2 ^ 20 ∧
          ∀ c ∈ cs, ∀ s k, Piece.term s k ∈ c.pieces 210 → ∀ i ∈ srcCols s, 2 ^ L.logMemory ≤ ((cols ++ publicCols L.bytecode.toArray).getD i #[]).size := by
        intro cs hcs hl
        constructor
        · refine few _ (fun c hc ↦ ?_) (by omega)
          rcases hcs c hc with rfl | ⟨v, rfl⟩ | ⟨i, -, rfl⟩ <;> simp [Coord.pieces]
        · intro c hc s k hs i hi
          rcases hcs c hc with rfl | ⟨v, rfl⟩ | ⟨i', hi', rfl⟩ <;> simp only [Coord.pieces, List.mem_singleton, Piece.term.injEq, reduceCtorEq] at hs
          · obtain ⟨rfl, -⟩ := hs
            exact absurd hi List.not_mem_nil
          · obtain ⟨rfl, -⟩ := hs
            obtain rfl := List.mem_singleton.mp hi
            exact mem4 _ hi'
      have state : ∀ v : K, (([Coord.const ProverAsm.Model.Bus.Balance.sepStateK, .const v, .const 1] : List Coord).map fun c ↦ (c.pieces 210).length).sum ≤ 2 ^ 20 ∧
          ∀ c ∈ ([Coord.const ProverAsm.Model.Bus.Balance.sepStateK, .const v, .const 1] : List Coord), ∀ s k, Piece.term s k ∈ c.pieces 210 → ∀ i ∈ srcCols s, 2 ^ 0 ≤ ((cols ++ publicCols L.bytecode.toArray).getD i #[]).size := by
        intro v
        refine ⟨by simp [Coord.pieces], fun c hc s k hs ↦ ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl <;> simp [Coord.pieces] at hs
      have p0 : 2 ^ 0 ≤ 2 ^ 40 := by decide
      have pm : 2 ^ L.logMemory ≤ 2 ^ 40 := Nat.pow_le_pow_right (by decide) hlm
      have pb : 2 ^ L.logBytecode ≤ 2 ^ 40 := Nat.pow_le_pow_right (by decide) hlb
      have h0 : memory0 < 4 := by decide
      have h1 : memory1 < 4 := by decide
      have h2 : memory2 < 4 := by decide
      have h3 : memoryFinalCounters < 4 := by decide
      rcases hb with (rfl | rfl | rfl) | rfl | rfl | rfl
      · exact ⟨p0, state 1⟩
      · refine ⟨pm, mem _ (fun c hc ↦ ?_) (Nat.le_refl 6)⟩
        simp only [ofBalanceBlock, ProverAsm.Model.Bus.Balance.Block.full, ofBalance, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
        exacts [.inr (.inl ⟨_, rfl⟩), .inl rfl, .inr (.inl ⟨_, rfl⟩), .inr (.inr ⟨_, h0, rfl⟩), .inr (.inr ⟨_, h1, rfl⟩), .inr (.inr ⟨_, h2, rfl⟩)]
      · rw [ofBalance_bytecodeBlock]
        exact ⟨pb, c1⟩
      · exact ⟨p0, state _⟩
      · refine ⟨pm, mem _ (fun c hc ↦ ?_) (Nat.le_refl 6)⟩
        simp only [ofBalanceBlock, ProverAsm.Model.Bus.Balance.Block.full, ofBalance, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
        exacts [.inr (.inl ⟨_, rfl⟩), .inl rfl, .inr (.inr ⟨_, h3, rfl⟩), .inr (.inr ⟨_, h0, rfl⟩), .inr (.inr ⟨_, h1, rfl⟩), .inr (.inr ⟨_, h2, rfl⟩)]
      · rw [ofBalance_bytecodeBlock]
        exact ⟨pb, c2⟩
    intro blk hb
    simp only [ProverAsm.Contract.Bus.Balance.sidesOf, List.mem_append, List.mem_map] at hb
    rcases hb with ((hb | ⟨b, hb, rfl⟩) | hb | ⟨b, hb, rfl⟩) | ⟨b, hb, rfl⟩
    · exact frame blk (List.mem_append_left _ hb)
    · exact table b (List.mem_append_left _ (List.mem_append_left _ hb))
    · exact frame blk (List.mem_append_right _ hb)
    · exact table b (List.mem_append_left _ (List.mem_append_right _ hb))
    · exact table b (List.mem_append_right _ hb)
  intro b hb
  rw [hsz] at hb
  unfold leafBlocks at hb
  obtain ⟨⟨sd, s⟩, hs, hb⟩ := List.mem_flatMap.mp hb
  obtain ⟨⟨blk', i⟩, hi, rfl⟩ := List.mem_map.mp hb
  have hblk' : blk' ∈ sd.1 := (List.mem_zipIdx hi).2.2 ▸ List.getElem_mem _
  obtain ⟨-, hs3, hsd⟩ := List.mem_zipIdx hs
  have hs3 : s < 3 := by simpa [busSides] using hs3
  obtain ⟨blk, hm, rfl⟩ : ∃ blk ∈ (ProverAsm.Contract.Bus.Balance.sidesOf L).1 ++ (ProverAsm.Contract.Bus.Balance.sidesOf L).2.1 ++ (ProverAsm.Contract.Bus.Balance.sidesOf L).2.2, ofBalanceBlock blk = blk' := by
    rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with rfl | rfl | rfl <;> rw [hsd] at hblk' <;> obtain ⟨blk, hm, e⟩ := List.mem_map.mp hblk'
    · exact ⟨blk, List.mem_append_left _ (List.mem_append_left _ hm), e⟩
    · exact ⟨blk, List.mem_append_left _ (List.mem_append_right _ hm), e⟩
    · exact ⟨blk, List.mem_append_right _ hm, e⟩
  obtain ⟨g0, g1, g2⟩ := good blk hm
  have r := leafBlock_all (P := fun s ↦ ∀ i ∈ srcCols s, blk.rows ≤ ((cols ++ publicCols L.bytecode.toArray).getD i #[]).size) (side := s) (offset := sd.2.1.offsets.getD i 0) (w := sd.2.2.1) (beta := sd.2.2.2) g2
  exact ⟨⟨r.2.trans g1, g0, r.1⟩, hs3⟩

/-! ## The groups' blocks -/

theorem reads_pick {cols : Array (Array K)} {N : Nat} {prev b : LeafBlock} (hp : Reads cols N prev) (hb : Reads cols N b) (hr : prev.rows = b.rows) : Reads cols N (pick prev b) := by
  unfold pick
  split
  · rename_i h
    refine ⟨h.le.trans hb.1, hb.2.1, ?_⟩
    show ∀ u ∈ b.terms.foldl addTerm prev.terms, _
    rw [← Array.foldl_toList]
    exact foldl_addTerm_all (P := fun s ↦ ∀ i ∈ srcCols s, b.rows ≤ (cols.getD i #[]).size) _ (fun u hu i hi ↦ hr ▸ hp.2.2 u hu i hi) fun u hu ↦ hb.2.2 u (Array.mem_toList_iff.mp hu)
  · exact hb

/-- **Each block of a group reads within the columns**, when each block of the sides does. -/
theorem reads_group {cols : Array (Array K)} {N : Nat} {blocks : List LeafBlock} (h : ∀ b ∈ blocks, Reads cols N b ∧ b.side < 3) (shape : Nat × Nat) : ∀ b ∈ group blocks shape, Reads cols N b ∧ b.side < 3 := by
  rw [group_eq]
  have hs : ∀ b ∈ sortedOf blocks shape, (Reads cols N b ∧ b.side < 3) ∧ b.rows = shape.2 := fun b hb ↦ by
    obtain ⟨h1, h2⟩ := mem_sortedOf.mp hb
    exact ⟨h b h1, congrArg Prod.snd h2⟩
  generalize sortedOf blocks shape = l at hs
  match l, hs with
  | [], _ => exact fun _ h ↦ absurd h List.not_mem_nil
  | b :: bs, hs =>
    have main : ∀ (bs : List LeafBlock) (prev : LeafBlock), ((Reads cols N prev ∧ prev.side < 3) ∧ prev.rows = shape.2) → (∀ b ∈ bs, (Reads cols N b ∧ b.side < 3) ∧ b.rows = shape.2) →
        ∀ b ∈ members prev bs, Reads cols N b ∧ b.side < 3 := by
      intro bs
      induction bs with
      | nil => exact fun _ _ _ _ h ↦ absurd h List.not_mem_nil
      | cons b bs ih =>
        intro prev hp hbs x hx
        have hb := hbs b List.mem_cons_self
        rcases List.mem_cons.mp hx with rfl | hx
        · refine ⟨reads_pick hp.1.1 hb.1.1 (hp.2.trans hb.2.symm), ?_⟩
          unfold pick
          split <;> exact hb.1.2
        · exact ih b hb (fun b' h' ↦ hbs b' (List.mem_cons_of_mem _ h')) x hx
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (hs x List.mem_cons_self).1
    · exact main bs b (hs b List.mem_cons_self) (fun b' h' ↦ hs b' (List.mem_cons_of_mem _ h')) x hx

end

#guard_axioms reads_sides
#guard_axioms reads_group

end ProverAsm.Bus.X64.Balance.Leaves
