module

public import ProverAsm.Model.Segments.Lanes
public import ProverAsm.Model.Execute.EmitRun
public import ProverAsm.Model.Trace.Tables
public import ProverAsm.Model.Witness.Columns.Values
import ProverAsm.Model.End.Count

/-!
# A run's records against the statement's steps

For the emits `es` of a run that match the statement's steps `steps` (`Trace.Matches`):

- `record_mem`, `walkEmits_len`: the cells' counters that `Trace.record` keeps are the numbers of reads, and no counter reaches `2^32`;
- `entries_steps`: the entries of a table are its opcode's steps, in order;
- `lanes_steps`: the states that the run hands `keccak_steps` are the input states of the statement's `KECCAK` steps.
-/

namespace ProverAsm.Model.Trace

public section

/-- **`Trace.record`'s access counts over `Nat`**: each cell's count is the counter's plus the reads of it, where no count reaches `2^32`. -/
theorem record_mem : ∀ (es : List Emit) (rows : RowSet) (bc mc : Array UInt32), (∀ e ∈ es, ∀ c ∈ e.cells, c < mc.size) →
    (∀ c, (mc.getD c 0).toNat + esCnt es c < 2 ^ 32) →
    (record es ⟨rows, bc, mc⟩).memCount.size = mc.size ∧
      ∀ c, ((record es ⟨rows, bc, mc⟩).memCount.getD c 0).toNat = (mc.getD c 0).toNat + esCnt es c
  | [], _, _, _, _, _ => ⟨rfl, fun c ↦ by simp [record, esCnt]⟩
  | e :: es, rows, bc, mc, hs, hb => by
    have hc : ∀ c, esCnt (e :: es) c = e.cells.count c + esCnt es c := fun c ↦ by simp [esCnt, List.count_append]
    obtain ⟨-, r2, r3⟩ := readCounts_nat e.cells mc (hs e List.mem_cons_self) fun c ↦ by
      have := hb c
      rw [hc] at this
      omega
    have hrec : record (e :: es) ⟨rows, bc, mc⟩ = record es (Rec.step ⟨rows, bc, mc⟩ e) := rfl
    have hstep : Rec.step ⟨rows, bc, mc⟩ e = ⟨(Rec.step ⟨rows, bc, mc⟩ e).rows, bc.modify e.pc.toNat (· + 1), (readCounts e.cells mc).2⟩ := rfl
    obtain ⟨h1, h2⟩ := record_mem es (Rec.step ⟨rows, bc, mc⟩ e).rows (bc.modify e.pc.toNat (· + 1)) (readCounts e.cells mc).2
      (fun e' h c hx ↦ by rw [r2]; exact hs e' (List.mem_cons_of_mem _ h) c hx) fun c ↦ by
        have := hb c
        rw [hc] at this
        rw [r3 c]
        omega
    rw [hrec, hstep]
    exact ⟨h1.trans r2, fun c ↦ by rw [h2 c, r3 c, hc]; omega⟩

/-- A cell is read at most as often as the steps read cells. -/
theorem esCnt_le (es : List Emit) (c : Nat) : esCnt es c ≤ (es.map (·.cells.length)).sum := by
  unfold esCnt
  refine List.count_le_length.trans ?_
  rw [List.length_flatMap]

end

end ProverAsm.Model.Trace

namespace ProverAsm.Model.Execute

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover

public section

variable {T : Type} [GPowTable T]

/-- A step reads at most 30 cells. -/
theorem stepEmit_cells (plan : Plan) (prog : LeanIsaProgram) (m : Mem T) (r : Run) : (stepEmit plan prog m r).cells.length ≤ 30 := by
  unfold stepEmit
  split
  · next m1 r1 _ =>
    cases plan.prog[r1.pc]! with
    | keccak mo tail b8 cap out x flags =>
      have := written_le flags
      simp only [emitOf, List.length_append, List.length_map, List.length_range]
      omega
    | _ => simp [emitOf]
  · simp

/-- **A walk's steps are at most the step limit, of at most 30 cells each.** -/
theorem walkEmits_len (plan : Plan) (prog : LeanIsaProgram) (stop : Stop) (ks : Array KeccakState) (m : Mem T) (r : Run) (hr : r.steps ≤ maxSteps) :
    (walkEmits plan prog stop ks m r).length + r.steps ≤ maxSteps ∧ ∀ e ∈ walkEmits plan prog stop ks m r, e.cells.length ≤ 30 := by
  have nil : ([] : List Trace.Emit).length + r.steps ≤ maxSteps ∧ ∀ e ∈ ([] : List Trace.Emit), e.cells.length ≤ 30 :=
    ⟨by simpa using hr, fun _ h ↦ absurd h List.not_mem_nil⟩
  rw [walkEmits]
  split
  · exact nil
  · exact nil
  · split
    · exact nil
    · split
      · exact nil
      · next m' r' ks' hs =>
        have h1 := walkStep_steps hs
        obtain ⟨a, b⟩ := walkEmits_len plan prog stop ks' m' r' (by omega)
        refine ⟨by rw [List.length_cons]; omega, fun e he ↦ ?_⟩
        rcases List.mem_cons.1 he with rfl | he
        · exact stepEmit_cells plan prog m r
        · exact b e he
termination_by maxSteps - r.steps
decreasing_by omega

/-- The instruction as the tables read it is the program's. -/
theorem toTables_toIns (op : Op) : op.toTables.toIns = op.toIsa := by
  cases op with
  | keccak mo tail b8 cap out x flags =>
    have h4 : (fun i : Fin 4 ↦ g ^ mo[i]) = quad (g ^ mo[0]) (g ^ mo[1]) (g ^ mo[2]) (g ^ mo[3]) := by
      funext i
      match i with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | 3 => rfl
    have h2 : (fun i : Fin 2 ↦ g ^ x[i]) = pair (g ^ x[0]) (g ^ x[1]) := by
      funext i
      match i with
      | 0 => rfl
      | 1 => rfl
    show LeanIsaInstruction.keccak (fun i ↦ g ^ mo[i]) _ _ _ _ (fun i ↦ g ^ x[i]) _ = LeanIsaInstruction.keccak _ _ _ _ _ _ _
    rw [h4, h2]
  | _ => rfl

omit [GPowTable T] in
/-- `readCells` gives the 17 words where each read succeeds. -/
theorem readCells_of {rd : K → Option E} {fp : K} {off : Fin 17 → K} {F : Fin 17 → E} (h : ∀ c, rd (fp * off c) = some (F c)) :
    readCells rd fp off = some F := by
  have hl : ∀ l : List (Fin 17), l.foldr (readStep rd fp off) (some fun _ ↦ 0) = some fun c ↦ if c ∈ l then F c else 0 := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.foldr_cons, ih]
      unfold readStep
      rw [h a]
      refine congrArg some (funext fun c ↦ ?_)
      by_cases hc : c = a
      · subst hc; simp
      · simp [hc]
  have h2 := hl (List.finRange 17)
  simp only [List.mem_finRange, ↓reduceIte] at h2
  exact h2

end

end ProverAsm.Model.Execute

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Extraction
open ProverAsm.Model.Execute (Plan Op laneIn toTables_toIns readCells_of keccakInputOf keccakInputOf_eq readIn_of_gLogIn)
open ProverAsm.Model.Trace (Emit Matches insAt)
open ProverAsm.Model.Witness.Tables (Entry Entries entriesOf stepEntries keccakParts)

public section

/-- **The entries of table `t` are the steps of its opcode**, in order. -/
theorem entries_steps (memIdx : Std.HashMap UInt64 Nat) {κ : Nat} (img : MemoryImage κ) (logSize : Nat) (steps : Array Step) {t : Nat} (ht : t < 6) :
    ((entriesOf memIdx img logSize steps).tabs.getD t #[]).toList.map (·.step) =
      steps.toList.filter fun st ↦ opTableIdx st.ins.opcode = t := by
  suffices h : ∀ (l : List Step) (acc : Entries), acc.tabs.size = 6 →
      ((l.foldl (stepEntries memIdx img) acc).tabs.getD t #[]).toList.map (·.step) =
        (acc.tabs.getD t #[]).toList.map (·.step) ++ l.filter fun st ↦ opTableIdx st.ins.opcode = t by
    unfold entriesOf
    rw [← Array.foldl_toList, h _ _ (by simp)]
    simp [Array.getD_eq_getD_getElem?, ht]
  intro l
  induction l with
  | nil => simp
  | cons st l ih =>
    intro acc ha
    rw [List.foldl_cons, ih _ (by simpa [stepEntries] using ha)]
    have hst : ((stepEntries memIdx img acc st).tabs.getD t #[]).toList.map (·.step) =
        (acc.tabs.getD t #[]).toList.map (·.step) ++ if opTableIdx st.ins.opcode = t then [st] else [] := by
      obtain ⟨tabs, mem, bc⟩ := acc
      have ha' : t < tabs.size := by
        have : tabs.size = 6 := ha
        omega
      simp only [stepEntries]
      by_cases hk : opTableIdx st.ins.opcode = t
      · rw [hk, ProverAsm.Model.Trace.getD_modify_self _ _ _ ha']
        simp
      · rw [ProverAsm.Model.Trace.getD_modify_ne _ _ hk]
        simp [hk]
    rw [hst, List.append_assoc]
    congr 1
    by_cases hk : opTableIdx st.ins.opcode = t <;> simp [hk]

/-- **A `KECCAK` step's lanes**: with the memory's words the image's, the state from the cells that the emit reads is the statement's input state. -/
theorem laneIn_parts {plan : Plan} {prog : LeanIsaProgram} {κ : Nat} {img : MemoryImage κ} {memIdx : Std.HashMap UInt64 Nat}
    {code : Array Witness.Tables.Op} {st : Step} {e : Emit} (hm : Matches memIdx img prog code st e) {w : Nat → E}
    (hw : ∀ c (h : c < 2 ^ κ), w c = img ⟨c, h⟩) {mo : Vector Nat 4} {tail b8 cap out : Nat} {x : Vector Nat 2} {flags : KeccakFlags}
    (hop : plan.prog[e.pc.toNat]? = some (.keccak mo tail b8 cap out x flags))
    (hins : insAt prog e.pc.toNat = (Op.keccak mo tail b8 cap out x flags).toIsa) (hs : (laneIn plan w e).isSome)
    (hz : ∀ c ∈ e.cells.take 17, (w c).c2 = 0) : laneIn plan w e = some (keccakParts memIdx img st.fp st.ins).1 := by
  have hi : st.ins = (Op.keccak mo tail b8 cap out x flags).toIsa := hm.ins.trans (hm.insAt.symm.trans hins)
  have hc := hm.cells
  rw [hi] at hc ⊢
  unfold Op.toIsa at hc ⊢
  simp only [addrsIn, List.map_append, List.map_map] at hc
  -- the cells read
  have h17 : (List.finRange 17).map (fun c ↦ (gLogIn memIdx κ (st.fp * keccakInputCellOffset (quad (g ^ mo[0]) (g ^ mo[1])
      (g ^ mo[2]) (g ^ mo[3])) (g ^ tail) (g ^ b8) (g ^ cap) (pair (g ^ x[0]) (g ^ x[1])) c)).map Fin.val) =
      (e.cells.take 17).map some := by
    have := congrArg (List.take 17) hc
    rw [List.take_left' (by simp), ← List.map_take] at this
    exact this
  have hlen : (e.cells.take 17).length = 17 := by simpa using (congrArg List.length h17).symm
  set L := e.cells.take 17 with hLd
  have hrd : ∀ c : Fin 17, readIn memIdx img (st.fp * keccakInputCellOffset (quad (g ^ mo[0]) (g ^ mo[1])
      (g ^ mo[2]) (g ^ mo[3])) (g ^ tail) (g ^ b8) (g ^ cap) (pair (g ^ x[0]) (g ^ x[1])) c) = some ((L.map w).getD c.val 0) := fun c ↦ by
    have h1 := congrArg (fun l : List (Option Nat) ↦ l[c.val]?) h17
    simp only [List.getElem?_map, List.getElem?_eq_getElem (show c.val < (List.finRange 17).length by simp),
      List.getElem?_eq_getElem (show c.val < L.length by omega), Option.map_some, List.getElem_finRange, Fin.cast_mk, Fin.eta, Option.some.injEq] at h1
    unfold readIn
    obtain ⟨i, hi1, hi2⟩ := Option.map_eq_some_iff.1 h1
    rw [hi1]
    show some (img i) = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (show c.val < L.length by omega), ← hi2]
    exact congrArg some (hw i.val i.isLt).symm
  have hcells := readCells_of hrd
  -- the state
  have hl : laneIn plan w e = keccakInput flags fun c ↦ (L.map w).getD c.val 0 := by
    unfold laneIn
    rw [hop]
    dsimp only
    rw [← hLd, ← keccakInputOf_eq flags (L.map w) (fun v hv ↦ by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hv
      exact hz c hc), List.map_map]
    rfl
  rw [hl] at hs ⊢
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hs
  unfold keccakParts
  simp only [hcells, Option.getD_some, hv]

/-- **`keccak_steps` are the input states of the statement's `KECCAK` steps**, in order. -/
theorem lanes_steps {plan : Plan} {prog : LeanIsaProgram} {κ : Nat} {img : MemoryImage κ} {memIdx : Std.HashMap UInt64 Nat}
    {code : Array Witness.Tables.Op} {w : Nat → E} (hw : ∀ c (h : c < 2 ^ κ), w c = img ⟨c, h⟩)
    (hsize : plan.prog.size = 2 ^ prog.logSize) (hprog : ∀ i (h : i < plan.prog.size), insAt prog i = (plan.prog[i]).toIsa) :
    ∀ {steps : List Step} {es : List Emit}, List.Forall₂ (Matches memIdx img prog code) steps es →
      (∀ e ∈ es, ∀ mo tail b8 cap out x flags, plan.prog[e.pc.toNat]? = some (.keccak mo tail b8 cap out x flags) →
        (laneIn plan w e).isSome ∧ ∀ c ∈ e.cells.take 17, (w c).c2 = 0) →
      es.filterMap (laneIn plan w) = (steps.filter fun st ↦ opTableIdx st.ins.opcode = 5).map fun st ↦ (keccakParts memIdx img st.fp st.ins).1
  | _, _, .nil, _ => rfl
  | st :: steps, e :: es, .cons hm hrest, hr => by
    have ih := lanes_steps hw hsize hprog hrest fun e' h ↦ hr e' (List.mem_cons_of_mem _ h)
    have hlt : e.pc.toNat < plan.prog.size := by rw [hsize]; exact hm.pcLt
    have hop : plan.prog[e.pc.toNat]? = some plan.prog[e.pc.toNat] := Array.getElem?_eq_getElem hlt
    have hins := hprog _ hlt
    have hi : st.ins = (plan.prog[e.pc.toNat]).toIsa := hm.ins.trans (hm.insAt.symm.trans hins)
    generalize plan.prog[e.pc.toNat] = op at hop hins hi
    rw [List.filterMap_cons, List.filter_cons]
    cases op with
    | keccak mo tail b8 cap out x flags =>
      obtain ⟨h1, h2⟩ := hr e List.mem_cons_self mo tail b8 cap out x flags hop
      have hk : decide (opTableIdx st.ins.opcode = 5) = true := by rw [hi]; rfl
      rw [laneIn_parts hm hw hop hins h1 h2, hk]
      simp only [↓reduceIte, List.map_cons, ih]
    | _ =>
      have hn : laneIn plan w e = none := by unfold laneIn; rw [hop]
      have hk : decide (opTableIdx st.ins.opcode = 5) = false := by rw [hi]; rfl
      rw [hn, hk]
      exact ih

end

end ProverAsm.Model.Segments

#guard_axioms ProverAsm.Model.Segments.lanes_steps
#guard_axioms ProverAsm.Model.Execute.walkEmits_len
#guard_axioms ProverAsm.Model.Trace.record_mem
