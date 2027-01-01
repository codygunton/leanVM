module

public import ProverX64V3Clmul.Execute.WalkMem.RunTables
public import ProverAsm.Model.Trace.Tables
import ProverAsm.Heavy

/-!
# The walk's rows are those of the recorded trace

`record` pushes each step's row with its counts as `u32`s, read from arrays. `record_tables`: its tables are `runTables`, the ones that the walk's `RowSet` holds, where each
step's pc and cells are in the arrays and no count reaches `2^32`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.RunRecord

open ProverAsm.Model.Trace

public section

/-- The counts `f` of the first `n` places, as `u32`s. -/
def arr (n : Nat) (f : Nat → Nat) : Array UInt32 := Array.ofFn fun i : Fin n ↦ UInt32.ofNat (f i)

theorem arr_getD {n : Nat} {f : Nat → Nat} {c : Nat} (hc : c < n) : (arr n f).getD c 0 = UInt32.ofNat (f c) := by
  unfold arr
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp [hc]

theorem arr_modify {n : Nat} {f : Nat → Nat} {c : Nat} : (arr n f).modify c (· + 1) = arr n (cntBump f c) := by
  unfold arr cntBump
  refine Array.ext (by simp) fun i h1 h2 ↦ ?_
  rw [Array.getElem_modify, Array.getElem_ofFn, Array.getElem_ofFn]
  by_cases h : c = i
  · subst h
    simp [UInt32.ofNat_add]
  · simp [h, Ne.symm h]

theorem arr_zero (n : Nat) : Array.replicate n 0 = arr n fun _ ↦ 0 := by
  unfold arr
  refine Array.ext (by simp) fun i h1 h2 ↦ ?_
  simp

/-- The counts `mc` with the reads of `cells`. -/
def addCells (mc : Nat → Nat) : List Nat → Nat → Nat
  | [] => mc
  | c :: cs => addCells (cntBump mc c) cs

theorem addCells_eq : ∀ (cs : List Nat) (mc : Nat → Nat), addCells mc cs = fun c ↦ mc c + cs.count c
  | [], _ => rfl
  | c :: cs, mc => by
    rw [addCells, addCells_eq cs]
    funext d
    unfold cntBump
    by_cases h : d = c
    · subst h
      rw [ite_eq_left rfl, List.count_cons_self]
      omega
    · rw [ite_eq_right h, List.count_cons_of_ne (Ne.symm h)]

theorem readCounts_arr {n : Nat} : ∀ (cs : List Nat) (mc : Nat → Nat), (∀ c ∈ cs, c < n) →
    readCounts cs (arr n mc) = ((readCountsN cs mc).map UInt32.ofNat, arr n (addCells mc cs))
  | [], _, _ => rfl
  | c :: cs, mc, h => by
    rw [readCounts, arr_getD (h c List.mem_cons_self), arr_modify, readCounts_arr cs _ fun d hd ↦ h d (List.mem_cons_of_mem _ hd)]
    rfl

/-- A read's count is below its cell's after the step. -/
theorem readCountsN_lt : ∀ (cs : List Nat) (mc : Nat → Nat), ∀ v ∈ readCountsN cs mc, ∃ c, v < mc c + cs.count c
  | [], _, _, h => absurd h List.not_mem_nil
  | c :: cs, mc, v, h => by
    rw [readCountsN, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨c, by rw [List.count_cons_self]; omega⟩
    · obtain ⟨d, hd⟩ := readCountsN_lt cs (cntBump mc c) v h
      refine ⟨d, ?_⟩
      unfold cntBump at hd
      by_cases hdc : d = c
      · subst hdc
        rw [ite_eq_left rfl] at hd
        rw [List.count_cons_self]
        omega
      · rw [ite_eq_right hdc] at hd
        rw [List.count_cons_of_ne (Ne.symm hdc)]
        exact hd

/-- A row's counts are read from the reads'. -/
theorem rowCounts_getD (e : Emit) (mc : Nat → Nat) {j : Nat} (hj : j < countsOf e.ins) :
    (rowCounts e mc).getD j 0 = (readCountsN e.cells mc).getD j 0 := by
  unfold rowCounts
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  rfl

/-- The tables `t` with the row of the step `e` after the steps `es`. -/
def withStep (t : ProverAsm.Model.Witness.Tables.Trace) (es : List Emit) (e : Emit) : ProverAsm.Model.Witness.Tables.Trace :=
  ⟨t.xor ++ (stepTable 0 xrowOf es [e]).toArray, t.mul ++ (stepTable 1 xrowOf es [e]).toArray, t.set ++ (stepTable 2 srowOf es [e]).toArray,
    t.deref ++ (stepTable 3 drowOf es [e]).toArray, t.jump ++ (stepTable 4 jrowOf es [e]).toArray, t.keccak ++ (stepTable 5 krowOf es [e]).toArray⟩

theorem stepTable_snoc {α : Type} {j : Nat} {f : Emit → List Nat → Nat → α} (e : Emit) : ∀ (es' es : List Emit),
    stepTable j f es (es' ++ [e]) = stepTable j f es es' ++ stepTable j f (es ++ es') [e]
  | [], es => by simp [stepTable]
  | a :: es', es => by
    rw [List.cons_append, stepTable, stepTable, stepTable_snoc e es' (es ++ [a]), List.append_assoc]
    simp

theorem runTables_snoc (es : List Emit) (e : Emit) : runTables (es ++ [e]) = withStep (runTables es) es e := by
  simp [runTables, withStep, stepTable_snoc]

/-- **What the trace's state holds after the steps `es`.** -/
structure Inv (n N : Nat) (es : List Emit) (s : Rec) : Prop where
  wf : s.rows.WF
  tables : s.rows.toTables = runTables es
  bc : s.bytecodeCount = arr n (esBc es)
  mem : s.memCount = arr N (esCnt es)

/-- `Rec.step`'s push of a step is its table's row. -/
theorem step_tables {n N : Nat} {rs : RowSet} (h : rs.WF) (e : Emit) {es : List Emit} (hpc : e.pc.toNat < n) (hcl : ∀ c ∈ e.cells, c < N)
    (hc : ∀ v ∈ readCountsN e.cells (esCnt es), v < 2 ^ 32) (hb : esBc es e.pc.toNat < 2 ^ 32) :
    (Rec.step ⟨rs, arr n (esBc es), arr N (esCnt es)⟩ e).rows.WF ∧
      (Rec.step ⟨rs, arr n (esBc es), arr N (esCnt es)⟩ e).rows.toTables = withStep rs.toTables es e := by
  have hk : ∀ j < countsOf e.ins, (((readCountsN e.cells (esCnt es)).map UInt32.ofNat).getD j 0).toNat = (rowCounts e (esCnt es)).getD j 0 := fun j hj ↦ by
    rw [rowCounts_getD e _ hj, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    rcases hg : (readCountsN e.cells (esCnt es))[j]? with _ | v
    · rfl
    · exact UInt32.toNat_ofNat_of_lt' (hc v (List.mem_of_getElem? hg))
  have hbr : (UInt32.ofNat (esBc es e.pc.toNat)).toNat = esBc es e.pc.toNat := UInt32.toNat_ofNat_of_lt' hb
  have hrd := readCounts_arr e.cells (esCnt es) hcl
  have hgb := arr_getD (f := esBc es) hpc
  obtain ⟨pc, fp, ins, cells, fill, placed⟩ := e
  dsimp only at hk hbr hrd hgb
  cases ins with
  | xor x y z =>
    have p := holds_push h.xor
    refine ⟨⟨(p _).1, h.mul, h.set, h.deref, h.jump, h.keccak⟩, ?_⟩
    simp only [Rec.step, hrd, hgb, RowSet.toTables, (p _).2, withStep, stepTable, tableOf, xrowOf, Xrow.toTables, List.map_append, List.map_cons, List.map_nil, hbr,
      hk 0 (by simp [countsOf]), hk 1 (by simp [countsOf]), hk 2 (by simp [countsOf])]
    simp
  | mulNative x y z =>
    have p := holds_push h.mul
    refine ⟨⟨h.xor, (p _).1, h.set, h.deref, h.jump, h.keccak⟩, ?_⟩
    simp only [Rec.step, hrd, hgb, RowSet.toTables, (p _).2, withStep, stepTable, tableOf, xrowOf, Xrow.toTables, List.map_append, List.map_cons, List.map_nil, hbr,
      hk 0 (by simp [countsOf]), hk 1 (by simp [countsOf]), hk 2 (by simp [countsOf])]
    simp
  | setConstant x k =>
    have p := holds_push h.set
    refine ⟨⟨h.xor, h.mul, (p _).1, h.deref, h.jump, h.keccak⟩, ?_⟩
    simp only [Rec.step, hrd, hgb, RowSet.toTables, (p _).2, withStep, stepTable, tableOf, srowOf, Srow.toTables, List.map_append, List.map_cons, List.map_nil, hbr,
      hk 0 (by simp [countsOf])]
    simp
  | deref x y z m =>
    have p := holds_push h.deref
    refine ⟨⟨h.xor, h.mul, h.set, (p _).1, h.jump, h.keccak⟩, ?_⟩
    simp only [Rec.step, hrd, hgb, RowSet.toTables, (p _).2, withStep, stepTable, tableOf, drowOf, Drow.toTables, List.map_append, List.map_cons, List.map_nil, hbr,
      hk 0 (by simp [countsOf]), hk 1 (by simp [countsOf]), hk 2 (by simp [countsOf])]
    simp
  | jump x y z =>
    have p := holds_push h.jump
    refine ⟨⟨h.xor, h.mul, h.set, h.deref, (p _).1, h.keccak⟩, ?_⟩
    simp only [Rec.step, hrd, hgb, RowSet.toTables, (p _).2, withStep, stepTable, tableOf, jrowOf, Jrow.toTables, List.map_append, List.map_cons, List.map_nil, hbr,
      hk 0 (by simp [countsOf]), hk 1 (by simp [countsOf]), hk 2 (by simp [countsOf])]
    simp
  | keccak mm tail b8 cap out x f =>
    have p := holds_push h.keccak
    refine ⟨⟨h.xor, h.mul, h.set, h.deref, h.jump, (p _).1⟩, ?_⟩
    have hr : (Vector.ofFn fun j : Fin rowCells ↦ ((readCountsN cells (esCnt es)).map UInt32.ofNat).getD j.val 0).toArray.map UInt32.toNat =
        (rowCounts ⟨pc, fp, .keccak mm tail b8 cap out x f, cells, fill, placed⟩ (esCnt es)).toArray := by
      refine Array.ext ?_ fun j h1 h2 ↦ ?_
      · rw [Array.size_map, Vector.size_toArray, List.size_toArray, rowCounts_length]
        rfl
      · have hj : j < rowCells := by simpa using h1
        rw [Array.getElem_map, Vector.getElem_toArray, Vector.getElem_ofFn, List.getElem_toArray]
        refine (hk j hj).trans ?_
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h2)]
        rfl
    simp only [Rec.step, hrd, hgb, RowSet.toTables, (p _).2, withStep, stepTable, tableOf, krowOf, Krow.toTables, List.map_append, List.map_cons, List.map_nil, hbr, hr]
    simp

/-- A step keeps the counts. -/
theorem step_counts {n N : Nat} {rs : RowSet} (e : Emit) {es : List Emit} (hcl : ∀ c ∈ e.cells, c < N) :
    (Rec.step ⟨rs, arr n (esBc es), arr N (esCnt es)⟩ e).bytecodeCount = arr n (esBc (es ++ [e])) ∧
      (Rec.step ⟨rs, arr n (esBc es), arr N (esCnt es)⟩ e).memCount = arr N (esCnt (es ++ [e])) := by
  have e1 : addCells (esCnt es) e.cells = esCnt (es ++ [e]) := by
    rw [addCells_eq]
    exact funext fun c ↦ (esCnt_append es e c).symm
  have e2 : cntBump (esBc es) e.pc.toNat = esBc (es ++ [e]) := funext fun i ↦ by
    rw [esBc_append]
    unfold cntBump
    by_cases hi : i = e.pc.toNat
    · rw [ite_eq_left hi, ite_eq_left hi.symm, hi]
    · rw [ite_eq_right hi, ite_eq_right (Ne.symm hi), Nat.add_zero]
  have hrd := readCounts_arr e.cells (esCnt es) hcl
  unfold Rec.step
  simp only [hrd, arr_modify, e1, e2, and_self]

/-- **The steps recorded.** -/
theorem record_inv {n N : Nat} : ∀ (es' es : List Emit) {s : Rec}, Inv n N es s → (∀ e ∈ es', e.pc.toNat < n ∧ ∀ c ∈ e.cells, c < N) →
    (∀ c, esCnt (es ++ es') c < 2 ^ 32) → (∀ i, esBc (es ++ es') i < 2 ^ 32) → Inv n N (es ++ es') (record es' s)
  | [], es, s, h, _, _, _ => by rwa [List.append_nil]
  | e :: es', es, s, h, hr, hc, hl => by
    have hsplit : es ++ e :: es' = (es ++ [e]) ++ es' := by simp
    have mono : ∀ (a b : List Emit) c, esCnt a c ≤ esCnt (a ++ b) c := fun a b c ↦ by simp [esCnt, List.flatMap_append, List.count_append]
    obtain ⟨h1, h2, h3, h4⟩ := h
    obtain ⟨rs, bc, mc⟩ := s
    dsimp only at h1 h2 h3 h4
    subst h3 h4
    obtain ⟨hpc, hcl⟩ := hr e List.mem_cons_self
    obtain ⟨w, ht⟩ := step_tables h1 e hpc hcl (es := es) (fun v hv ↦ by
      obtain ⟨c, hv⟩ := readCountsN_lt _ _ v hv
      rw [← esCnt_append] at hv
      have h1 := mono (es ++ [e]) es' c
      rw [← hsplit] at h1
      have := hc c
      omega) (by
      have h1 : esBc es e.pc.toNat ≤ esBc (es ++ e :: es') e.pc.toNat := by simp [esBc, List.countP_append]
      have := hl e.pc.toNat
      omega)
    obtain ⟨c1, c2⟩ := step_counts (n := n) (rs := rs) e (es := es) hcl
    rw [hsplit] at hc hl ⊢
    exact record_inv es' (es ++ [e]) ⟨w, by rw [ht, h2, runTables_snoc], c1, c2⟩ (fun x hx ↦ hr x (List.mem_cons_of_mem _ hx)) hc hl

/-- **The recorded trace's tables are the walk's**, where no cell's and no pc's count reaches `2 ^ 32`. -/
theorem record_tables_of {n N : Nat} {es : List Emit} (hr : ∀ e ∈ es, e.pc.toNat < n ∧ ∀ c ∈ e.cells, c < N) (hc : ∀ c, esCnt es c < 2 ^ 32)
    (hl : ∀ i, esBc es i < 2 ^ 32) : (record es ⟨RowSet.new, Array.replicate n 0, Array.replicate N 0⟩).rows.toTables = runTables es := by
  refine (record_inv es [] (n := n) (N := N) ⟨RowSet.wf_new, ?_, arr_zero n, arr_zero N⟩ hr hc hl).tables
  simp [runTables, stepTable, RowSet.toTables, RowSet.new, Rows.new, Rows.toList]

/-- **The recorded trace's tables are the walk's.** -/
theorem record_tables {n N : Nat} {es : List Emit} (hr : ∀ e ∈ es, e.pc.toNat < n ∧ ∀ c ∈ e.cells, c < N) (hc : ∀ c, esCnt es c < 2 ^ 32)
    (hl : es.length < 2 ^ 32) : (record es ⟨RowSet.new, Array.replicate n 0, Array.replicate N 0⟩).rows.toTables = runTables es :=
  record_tables_of hr hc fun _ ↦ Nat.lt_of_le_of_lt List.countP_le_length hl

#guard_axioms record_tables

end

end ProverX64V3Clmul.Execute.WalkMem.RunRecord
