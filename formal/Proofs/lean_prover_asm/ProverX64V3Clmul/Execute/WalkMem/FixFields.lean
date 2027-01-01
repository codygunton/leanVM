module

public import ProverAsm.Model.Segments.SegCounts
public import ProverX64V3Clmul.Execute.WalkMem.FixWords
public import ProverX64V3Clmul.Execute.WalkMem.StepRows
public import ProverX64V3Clmul.Execute.WalkMem.InsMatch
import ProverAsm.Heavy

/-!
# A segment's rows after its fixups are its rows made serial (x86-64)

`rowsFixed`: where the `RowSet` holds the rows `rs` of a segment's walk (`passRows`), after the fixups of
these rows (`layRow`), each by `D` of its cell, each table's rows' fields are those of `fixRow D 0`. The counts
of the segment's own cells have no fixup and need none (`D` is zero there).
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Plan PassRow)
open ProverAsm.Model.Segments (Fixup layRow layRows_spec fixRow opCounts)
open ProverAsm.Model.Trace (Emit CountRow readCountsN rowCounts rowCounts_length countsOf cntBump)
open ProverX64V3Clmul.Execute.SegRun (passRows)
open LeanVM.Semantics (LeanIsaInstruction)

/-! ## A row's counts among its fields -/

public theorem reads_length : ∀ (cs : List Nat) (mc : Nat → Nat), (readCountsN cs mc).length = cs.length
  | [], _ => rfl
  | c :: cs, mc => by simp only [readCountsN, List.length_cons, reads_length cs]

theorem opCounts_le {op : ProverAsm.Model.Execute.Op} {ins : LeanIsaInstruction} (h : OpIns op ins) :
    opCounts op ≤ countsOf ins := by
  cases op <;> cases ins <;> first
    | exact h.elim
    | exact Nat.le_refl _

public theorem tableOf_lt (ins : LeanIsaInstruction) : tableOf ins < 6 := by cases ins <;> simp [tableOf]

public theorem countOff_le {ins : LeanIsaInstruction} {i : Nat} (h : i < countsOf ins) :
    countOff (tableOf ins) i + 4 ≤ rowBytes.getD (tableOf ins) 0 := by
  have h30 : LeanVM.Protocol.Verifier.keccakCounts = 30 := rfl
  cases ins <;> simp only [countsOf, h30] at h <;> simp [tableOf, countOff, rowBytes] <;> omega

theorem countOff_apart {ins : LeanIsaInstruction} {i i' : Nat} (h : i < countsOf ins) (h' : i' < countsOf ins)
    (hne : i ≠ i') : countOff (tableOf ins) i + 4 ≤ countOff (tableOf ins) i' ∨
      countOff (tableOf ins) i' + 4 ≤ countOff (tableOf ins) i := by
  have h30 : LeanVM.Protocol.Verifier.keccakCounts = 30 := rfl
  cases ins <;> simp only [countsOf, h30] at h h' <;> simp [tableOf, countOff] <;> omega

/-- A row's count `i` is a field of it. -/
public theorem rowFields_count {e : Emit} {cs : List Nat} {br i : Nat} (hl : cs.length = countsOf e.ins)
    (hi : i < countsOf e.ins) : (countOff (tableOf e.ins) i, 4, cs.getD i 0) ∈ rowFields e cs br := by
  rw [← hl] at hi
  unfold rowFields
  cases h : e.ins <;> dsimp only <;> rw [List.mem_append, List.mem_append]
  case keccak => exact .inl (.inr (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))
  case setConstant =>
    rw [h] at hl
    have hl : cs.length = 1 := hl
    obtain rfl : i = 0 := by omega
    exact .inl (.inr (List.mem_map.2 ⟨0, List.mem_range.2 hi, rfl⟩))
  all_goals exact .inl (.inr (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))

/-- **A row's field is one of its counts or a field that no count touches.** -/
theorem rowFields_split {e : Emit} {cs : List Nat} {br : Nat} (hl : cs.length = countsOf e.ins)
    {f : Nat × Nat × Nat} (hf : f ∈ rowFields e cs br) :
    (∃ i < countsOf e.ins, f = (countOff (tableOf e.ins) i, 4, cs.getD i 0)) ∨
      ((∀ cs' : List Nat, cs'.length = countsOf e.ins → f ∈ rowFields e cs' br) ∧
        ∀ i < countsOf e.ins, f.1 + f.2.1 ≤ countOff (tableOf e.ins) i ∨
          countOff (tableOf e.ins) i + 4 ≤ f.1) := by
  have h30 : LeanVM.Protocol.Verifier.keccakCounts = 30 := rfl
  unfold rowFields at hf ⊢
  cases h : e.ins <;> rw [h] at hf hl <;> dsimp only at hf ⊢ <;>
    simp only [countsOf, h30] at hl ⊢ <;>
    rw [List.mem_append, List.mem_append] at hf
  case keccak =>
    rcases hf with (hf | hf) | hf
    · refine .inr ⟨fun cs' _ ↦ List.mem_append_left _ (List.mem_append_left _ hf), fun k hk ↦ ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hf
      have hi := List.mem_range.1 hi
      exact .inl (show 8 * i + 8 ≤ 32 + 4 * k by omega)
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hf
      have hi := List.mem_range.1 hi
      exact .inl ⟨i, by omega, rfl⟩
    · refine .inr ⟨fun cs' _ ↦ List.mem_append_right _ hf, fun k hk ↦ .inr ?_⟩
      show 32 + 4 * k + 4 ≤ f.1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  case setConstant =>
    rcases hf with (hf | hf) | hf
    · refine .inr ⟨fun cs' _ ↦ List.mem_append_left _ (List.mem_append_left _ hf), fun k hk ↦ .inl ?_⟩
      show f.1 + f.2.1 ≤ 8
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> dsimp only <;> omega
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hf
      have hi := List.mem_range.1 hi
      obtain rfl : i = 0 := by omega
      exact .inl ⟨0, by omega, rfl⟩
    · refine .inr ⟨fun cs' hl' ↦ List.mem_append_right _ (by rw [hl', ← hl]; exact hf), fun k hk ↦ .inr ?_⟩
      rw [List.mem_singleton] at hf
      subst hf
      show 8 + 4 ≤ 8 + 4 * cs.length
      omega
  all_goals
    rcases hf with (hf | hf) | hf
    · refine .inr ⟨fun cs' _ ↦ List.mem_append_left _ (List.mem_append_left _ hf), fun k hk ↦ .inl ?_⟩
      show f.1 + f.2.1 ≤ 8 + 4 * k
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> dsimp only <;> omega
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hf
      have hi := List.mem_range.1 hi
      exact .inl ⟨i, by omega, rfl⟩
    · refine .inr ⟨fun cs' hl' ↦ List.mem_append_right _ (by rw [hl', ← hl]; exact hf), fun k hk ↦ .inr ?_⟩
      rw [List.mem_singleton] at hf
      subst hf
      show 8 + 4 * k + 4 ≤ 8 + 4 * cs.length
      omega

/-! ## The rows -/

/-- The rows on a table, with their cells. -/
theorem filter_cells (rs : List PassRow) (t : Nat) :
    (rs.map fun r ↦ (tableOf r.emit.ins, r.emit.cells)).filter (fun x ↦ x.1 = t) =
      (rs.filter fun r ↦ tableOf r.emit.ins = t).map fun r ↦ (tableOf r.emit.ins, r.emit.cells) := by
  rw [List.filter_map]
  rfl

public section

section
variable {plan : Plan} {prog : LeanVM.Semantics.LeanIsaProgram} (hM : InsMatch plan prog) {rs : List PassRow}
  (hcells : ∀ r ∈ rs, ∃ (i : Nat) (hi : i < plan.prog.size), r.emit.ins = ProverAsm.Model.Trace.insAt prog i ∧
    r.emit.cells.length ≤ opCounts plan.prog[i]) {own : Nat → Bool}
include hM hcells

/-- **The row that a fixup names**: it is at the fixup's index in its table, and has the fixup's cell, not the segment's own, at the fixup's place. -/
theorem fixup_row : ∀ f ∈ ((rs.map fun r ↦ (tableOf r.emit.ins, r.emit.cells)).foldl (layRow own) ([], fun _ ↦ 0)).1,
    ∃ r ∈ rs, tableOf r.emit.ins = f.table ∧ (rs.filter fun r ↦ tableOf r.emit.ins = f.table)[f.row]? = some r ∧
      r.emit.cells[f.field]? = some f.cell ∧ own f.cell = false ∧ f.field < countsOf r.emit.ins := fun f hf ↦ by
  obtain ⟨-, s2, -⟩ := layRows_spec own (rs.map fun r ↦ (tableOf r.emit.ins, r.emit.cells))
  simp only [filter_cells] at s2
  obtain ⟨y, h1, h2, h3⟩ := (s2 f).1 hf
  rw [List.getElem?_map, Option.map_eq_some_iff] at h1
  obtain ⟨r, h1, rfl⟩ := h1
  have hm := List.mem_filter.1 (List.mem_of_getElem? h1)
  obtain ⟨i, hi, e, h⟩ := hcells r hm.1
  have hlen : r.emit.cells.length ≤ countsOf r.emit.ins := by
    rw [e]
    exact h.trans (opCounts_le (hM i hi))
  exact ⟨r, hm.1, by simpa using hm.2, h1, h2, h3, Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.1 h2).1 hlen⟩

/-- **The fixups' counts are at places that share no byte.** -/
theorem fixup_off : ((rs.map fun r ↦ (tableOf r.emit.ins, r.emit.cells)).foldl (layRow own) ([], fun _ ↦ 0)).1.Pairwise fun f f' ↦
    FixPlace.Off ⟨f.table, f.row, countOff f.table f.field⟩ ⟨f'.table, f'.row, countOff f'.table f'.field⟩ := by
  refine (layRows_spec own (rs.map fun r ↦ (tableOf r.emit.ins, r.emit.cells))).2.2.imp_of_mem fun {f f'} hf hf' hne ↦ ?_
  obtain ⟨r, -, ht, h1, -, -, h2⟩ := fixup_row hM hcells f hf
  obtain ⟨r', -, ht', h1', -, -, h2'⟩ := fixup_row hM hcells f' hf'
  unfold FixPlace.Off
  dsimp only
  by_cases e1 : f.table = f'.table
  · by_cases e2 : f.row = f'.row
    · have e3 : f.field ≠ f'.field := fun e ↦ hne ⟨e1, e2, e⟩
      rw [← e1, ← e2, h1] at h1'
      cases h1'
      rw [← e1, ← ht]
      exact .inr (.inr (countOff_apart h2 h2' e3))
    · exact .inr (.inl e2)
  · exact .inl e1

end

/-- **A segment's rows after its fixups**: each table's rows' fields are those of the rows made serial by `D`. -/
theorem rowsFixed {plan : Plan} {prog : LeanVM.Semantics.LeanIsaProgram} (hM : InsMatch plan prog)
    {rs : List PassRow}
    (hcells : ∀ r ∈ rs, ∃ (i : Nat) (hi : i < plan.prog.size), r.emit.ins = ProverAsm.Model.Trace.insAt prog i ∧
      r.emit.cells.length ≤ opCounts plan.prog[i])
    {d : DataMem} {rw : BitVec 64} {rh : List RowsHdr} (H : RowSetHolds d rw rh fun j ↦ passRows j rs)
    (hd : Disjoint (rowSetBlocks rh)) {own : Nat → Bool} {D : Nat → Nat} (hD : ∀ c, own c = true → D c = 0)
    (hb : ∀ r ∈ rs, ∀ v ∈ (fixRow D (fun _ ↦ 0) r).reads, v < 2 ^ 32) {j : Nat} (hj : j < 6) {i : Nat}
    {fs' : List (Nat × Nat × Nat)}
    (hi : (((rs.map (fixRow D fun _ ↦ 0)).filter fun r ↦ tableOf r.emit.ins = j).map cntFields)[i]? = some fs')
    {f : Nat × Nat × Nat} (hf : f ∈ fs') :
    WordAt ((((rs.map fun r ↦ (tableOf r.emit.ins, r.emit.cells)).foldl (layRow own) ([], fun _ ↦ 0)).1.map
        fun f ↦ (FixPlace.addr rh ⟨f.table, f.row, countOff f.table f.field⟩, D f.cell % 2 ^ 32)).foldl
          (fun d x ↦ rmw32 x.1 x.2 d) d)
      (rowAddr (tableHdr rh j) (rowBytes.getD j 0) i + BitVec.ofNat 64 f.1) f.2.1 f.2.2 := by
  have key := fixup_row hM hcells (own := own)
  have off := fixup_off hM hcells (own := own)
  obtain ⟨-, s2, -⟩ := layRows_spec own (rs.map fun r ↦ (tableOf r.emit.ins, r.emit.cells))
  simp only [filter_cells] at s2
  generalize ((rs.map fun r ↦ (tableOf r.emit.ins, r.emit.cells)).foldl (layRow own) ([], fun _ ↦ 0)).1 = X
    at s2 key off ⊢
  have hmap : (X.map fun f ↦ (FixPlace.addr rh ⟨f.table, f.row, countOff f.table f.field⟩, D f.cell % 2 ^ 32)) =
      (X.map fun f ↦ ((⟨f.table, f.row, countOff f.table f.field⟩ : FixPlace), D f.cell % 2 ^ 32)).map
        fun x ↦ (x.1.addr rh, x.2) := by
    rw [List.map_map]
    rfl
  rw [hmap]
  have hflen : ∀ t, (passRows t rs).length = (rs.filter fun r ↦ tableOf r.emit.ins = t).length := fun t ↦ by
    unfold passRows
    rw [List.length_map]
  refine RowSetHolds.fixed (F := fun j ↦ passRows j rs)
    (F' := fun j ↦ ((rs.map (fixRow D fun _ ↦ 0)).filter fun r ↦ tableOf r.emit.ins = j).map cntFields)
    H hd ?_ ?_ (fun _ _ _ h ↦ passRows_le h) ?_ hj hi hf
  · intro x hx
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx
    obtain ⟨r, -, ht, h1, -, -, h2⟩ := key f hf
    dsimp only
    rw [← ht]
    refine ⟨tableOf_lt _, ?_, countOff_le h2⟩
    rw [ht, hflen]
    exact (List.getElem?_eq_some_iff.1 h1).1
  · rw [List.pairwise_map]
    exact off
  · intro j hj i fs' hi
    rw [List.filter_map, List.map_map, List.getElem?_map, Option.map_eq_some_iff] at hi
    obtain ⟨r, hr, rfl⟩ := hi
    have hr : (rs.filter fun r ↦ tableOf r.emit.ins = j)[i]? = some r := hr
    have hm := List.mem_filter.1 (List.mem_of_getElem? hr)
    have ht : tableOf r.emit.ins = j := by simpa using hm.2
    -- a fixup of this row, by its place among the cells
    have hx : ∀ x ∈ X.map (fun f ↦ ((⟨f.table, f.row, countOff f.table f.field⟩ : FixPlace), D f.cell % 2 ^ 32)),
        x.1.tab = j → x.1.row = i → ∃ k, x.1.off = countOff (tableOf r.emit.ins) k ∧ k < countsOf r.emit.ins ∧
          ∃ c, r.emit.cells[k]? = some c ∧ own c = false := by
      intro x hx e1 e2
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx
      dsimp only at e1 e2
      obtain ⟨r', -, -, h1, h2, h3, h4⟩ := key f hf
      rw [e1, e2, hr] at h1
      cases h1
      exact ⟨f.field, by dsimp only; rw [e1, ht], h4, f.cell, h2, h3⟩
    refine ⟨rowFields r.emit (rowCounts r.emit r.mc) (r.bc r.emit.pc.toNat), ?_, fun f hf ↦ ?_⟩
    · unfold passRows
      rw [List.getElem?_map, hr]
      rfl
    have hl1 := rowCounts_length r.emit r.mc
    have hl2 : ((List.range (countsOf r.emit.ins)).map
        fun k ↦ (fixRow D (fun _ ↦ 0) r).reads.getD k 0).length = countsOf r.emit.ins := by
      rw [List.length_map, List.length_range]
    rcases rowFields_split (br := r.bc r.emit.pc.toNat) hl2 hf with ⟨k, hk, rfl⟩ | ⟨h1, h2⟩
    · refine ⟨(rowCounts r.emit r.mc).getD k 0, rowFields_count hl1 hk, ?_⟩
      have eg : ∀ g : Nat → Nat, ((List.range (countsOf r.emit.ins)).map g).getD k 0 = g k := fun g ↦ by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
        rfl
      unfold rowCounts
      dsimp only
      rw [eg, eg]
      have hoff : ∀ x ∈ X.map (fun f ↦ ((⟨f.table, f.row, countOff f.table f.field⟩ : FixPlace),
          D f.cell % 2 ^ 32)), x.1.tab = j → x.1.row = i → (∀ c, r.emit.cells[k]? = some c → own c = true) →
          countOff (tableOf r.emit.ins) k + 4 ≤ x.1.off ∨ x.1.off + 4 ≤ countOff (tableOf r.emit.ins) k := by
        intro x hxm e1 e2 ho
        obtain ⟨k', e, hk', c, hc, hoc⟩ := hx x hxm e1 e2
        rw [e]
        refine countOff_apart hk hk' fun ek ↦ ?_
        subst ek
        rw [ho c hc] at hoc
        cases hoc
      have hz : (fixRow D (fun _ ↦ 0) r).reads =
          List.zipWith (· + ·) (readCountsN r.emit.cells r.mc) (r.emit.cells.map D) := rfl
      cases hc : r.emit.cells[k]? with
      | none =>
        have hk0 := List.getElem?_eq_none_iff.1 hc
        have e1 : (readCountsN r.emit.cells r.mc).getD k 0 = 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [reads_length]; exact hk0)]
          rfl
        have e2 : (fixRow D (fun _ ↦ 0) r).reads.getD k 0 = 0 := by
          rw [hz, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by
            rw [List.length_zipWith, reads_length, List.length_map]; omega)]
          rfl
        exact .inl ⟨e2.trans e1.symm, fun x hxm a1 a2 ↦ hoff x hxm a1 a2 fun c h ↦ by rw [hc] at h; cases h⟩
      | some c =>
        have hkl := (List.getElem?_eq_some_iff.1 hc).1
        have hrl : k < (readCountsN r.emit.cells r.mc).length := by rw [reads_length]; exact hkl
        have e1 : (readCountsN r.emit.cells r.mc)[k]? = some ((readCountsN r.emit.cells r.mc).getD k 0) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrl]
          rfl
        have e2 : (fixRow D (fun _ ↦ 0) r).reads[k]? = some ((readCountsN r.emit.cells r.mc).getD k 0 + D c) := by
          rw [hz, List.getElem?_zipWith, e1, List.getElem?_map, hc]
          rfl
        have e3 : (fixRow D (fun _ ↦ 0) r).reads.getD k 0 = (readCountsN r.emit.cells r.mc).getD k 0 + D c := by
          rw [List.getD_eq_getElem?_getD, e2]
          rfl
        rw [e3]
        have hlt := hb r hm.1 _ (List.mem_of_getElem? e2)
        cases ho : own c with
        | true =>
          rw [hD c ho, Nat.add_zero]
          exact .inl ⟨rfl, fun x hxm a1 a2 ↦ hoff x hxm a1 a2 fun c' h ↦ by rw [hc] at h; cases h; exact ho⟩
        | false =>
          refine .inr ⟨rfl, D c % 2 ^ 32, List.mem_map.2 ⟨⟨j, i, k, c⟩, (s2 _).2 ⟨(tableOf r.emit.ins, r.emit.cells), ?_, hc, ho⟩, ?_⟩, by omega⟩
          · dsimp only
            rw [List.getElem?_map, hr]
            rfl
          · dsimp only
            rw [ht]
    · exact ⟨f.2.2, h1 _ hl1, .inl ⟨rfl, fun x hxm a1 a2 ↦ by
        obtain ⟨k', e, hk', -⟩ := hx x hxm a1 a2
        rw [e]
        exact h2 k' hk'⟩⟩

end

#guard_axioms rowsFixed

end ProverX64V3Clmul.Execute.WalkMem
