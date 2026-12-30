module

public import ProverAsm.Contract.Layout.Build
public import ProverAsm.Model.Trace.Tables
public import ProverAsm.Model.Witness.Columns.Values
public import ProverAsm.Model.Layout.LayoutOf
import ProverAsm.Model.Witness.Columns.Witness
import ProverAsm.Model.End.Count
import ProverAsm.Model.Execute.GInj
import ProverAsm.Heavy
import Mathlib.Tactic.IntervalCases

/-!
# The build's conditions from the run

`layout::build`'s model has a witness, and its stack has the layout's size, where the build's arguments agree with the
specification's rows of the run: `buildLayout` accepts the sizes, the run's data agree with the rows (`RunAgrees`), and
the tables' fill gives their columns (`FillsTables`). `RunRows` states what the executor owes for this, in the terms of
its own model: the program's instructions, the recorded trace (`RowSet.Records`, `record_entries`'s conclusion), the
memory with its counts and the steps' lanes.

- `RunRows.fills`: the tables' columns, from the recorded trace;
- `RunRows.layout`: the prover's layout of the run's sizes is the verifier's, which `buildLayout` accepts;
- `RunRows.build`: the build has a witness, whose stack has the layout's lanes.

**Open.** `RunRows` itself. Its writer is lane B: `ExecuteWithPostM` says that the slot holds the model's run
(`ExecRepr.execAt`), and no instance of `ExecRepr` exists yet, so nothing says that the run's bytes are `BuildArgs`
that satisfy `RunRows`.
-/

namespace ProverAsm.Contract.Prove

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Extraction LeanVM.Prover LeanVM.Protocol.Verifier
open ProverAsm.Contract.Layout
open ProverAsm.Model.Trace (insAt)
open ProverAsm.Model.Witness.Columns (RunAgrees FillsTables StackLayout tableCol)
open ProverAsm.Model.Witness.Tables (TableKind FillCtx CtxAgrees TableRel entriesOf specColumn)

@[expose] public section

/-- **The build's arguments are those of a run**: on the program `prog`, with the memory `img` of `2^κ` cells and the
steps `steps`.

- `code`, `size`: `isa::Program`'s instructions are the program's. Writer: lane B (`start`'s program);
- `trace`: the recorded rows record the steps' entries. Writer: lane B (`Model.Trace.record_entries`);
- `agrees`: the memory, the counts and the lanes of the `KECCAK` steps are those of the rows. Writer: lane B;
- the four bounds: a valid input's (`ReplayFacts`, `HoldsPublicInput`). -/
structure RunRows (prog : LeanIsaProgram) {κ : Nat} (img : MemoryImage κ) (steps : Array Step) (a : BuildArgs) :
    Prop where
  logSize : prog.logSize < 30
  memGe : minLogMem ≤ κ
  memLe : κ ≤ maxLogMem
  stepsLe : steps.size ≤ 2 ^ 30
  size : a.prog.size = 2 ^ prog.logSize
  code : ∀ n < 2 ^ prog.logSize, (a.prog.getD n default).toIns = insAt prog n
  trace : ∃ rs : ProverAsm.Model.Trace.RowSet, a.trace = rs.toTables ∧
    rs.Records (powIndex κ) img prog a.prog (entriesOf (powIndex κ) img prog.logSize steps).tabs
  agrees : RunAgrees img (rowsOf (powIndex κ) img prog.logSize steps) a.run

section
variable {prog : LeanIsaProgram} {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {a : BuildArgs}

/-- The rows' six tables. -/
theorem size_rowsOf_tabs : (rowsOf (powIndex κ) img prog.logSize steps).tabs.size = 6 := by
  unfold rowsOf
  rw [← Array.foldl_toList]
  suffices ∀ (l : List Step) (acc : Rows), (l.foldl (stepRows (powIndex κ) img) acc).tabs.size = acc.tabs.size from
    (this _ _).trans (by simp)
  intro l
  induction l with
  | nil => exact fun _ => rfl
  | cons st l ih => exact fun acc => (ih _).trans (ProverAsm.Model.End.size_stepRows_tabs _ _ _ _)

/-- A table has at most the steps' rows. -/
theorem size_rowsOf_le {t : Nat} (ht : t < 6) :
    ((rowsOf (powIndex κ) img prog.logSize steps).tabs.getD t #[]).size ≤ steps.size := by
  unfold rowsOf
  rw [← Array.foldl_toList, ProverAsm.Model.End.size_getD_foldl_stepRows _ _ _ _ (by simpa using ht)]
  have h : ((Array.replicate 6 (#[] : Array (Array K))).getD t #[]).size = 0 := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, ite_eq_left ht]
    rfl
  simp only [h, Nat.zero_add]
  exact (List.countP_le_length).trans (by simp)

/-- The six row counts. -/
def rowCounts (prog : LeanIsaProgram) {κ : Nat} (img : MemoryImage κ) (steps : Array Step) : Vector Nat 6 :=
  Vector.ofFn fun t => ((rowsOf (powIndex κ) img prog.logSize steps).tabs.getD t.val #[]).size

theorem rowCounts_toList : (rowCounts prog img steps).toList =
    (rowsOf (powIndex κ) img prog.logSize steps).tabs.toList.map (·.size) := by
  refine List.ext_getElem (by simp [size_rowsOf_tabs]) fun i h1 h2 => ?_
  have h3 : i < (rowsOf (powIndex κ) img prog.logSize steps).tabs.size := by simpa using h2
  simp [rowCounts, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h3]

/-- **`buildLayout` accepts the run's sizes**, and the prover's layout of them is its layout. -/
theorem RunRows.layout (h : RunRows prog img steps a)
    (hl : a.layout = ProverAsm.Model.Layout.layoutOf prog.logSize κ (rowCounts prog img steps)) :
    ∃ L, buildLayout (bytecodeWords prog) κ
        ((rowsOf (powIndex κ) img prog.logSize steps).tabs.toList.map (·.size)) = some L ∧
      a.stackLayout = StackLayout.ofLayout L ∧ L.logBytecode = prog.logSize := by
  have hsz : ∀ t, t < 6 → (rowCounts prog img steps).toList.getD t 0 ≤ 2 ^ 30 := fun t ht => by
    have := (size_rowsOf_le (prog := prog) (img := img) (steps := steps) ht).trans h.stepsLe
    simpa [rowCounts, List.getD_eq_getElem?_getD, ht] using this
  obtain ⟨L, hL⟩ : ∃ L, buildLayout (bytecodeWords prog) κ (rowCounts prog img steps).toList = some L := by
    have hlen : (rowCounts prog img steps).toList.length = 6 := by simp
    generalize (rowCounts prog img steps).toList = rs at hsz hlen
    match rs, hlen with
    | [r0, r1, r2, r3, r4, r5], _ =>
      obtain ⟨L, hL, -⟩ := ProverAsm.Model.End.buildLayout_some prog h.logSize h.memGe h.memLe
        (r0 := r0) (r1 := r1) (r2 := r2) (r3 := r3) (r4 := r4) (r5 := r5) (by
          intro r hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hsz 0 (by decide)
          · exact hsz 1 (by decide)
          · exact hsz 2 (by decide)
          · exact hsz 3 (by decide)
          · exact hsz 4 (by decide)
          · exact hsz 5 (by decide))
      exact ⟨L, hL⟩
  have hlog := ProverAsm.Model.Witness.Columns.logBytecode_eq hL
  obtain ⟨h1, -, -, -, h5, h6⟩ := ProverAsm.Model.Layout.layoutOf_eq hL
  refine ⟨L, by rw [← rowCounts_toList]; exact hL, ?_, hlog⟩
  rw [hlog, ← hl] at h1 h5 h6
  unfold BuildArgs.stackLayout StackLayout.ofLayout ProverAsm.Model.Witness.Columns.stackedPlacements
  rw [h1, h5, h6]

/-- The context of table `t`'s fill, as `BuildArgs.fill` makes it. -/
def fillCtx (a : BuildArgs) (kind : TableKind) (t : Nat) : FillCtx :=
  ⟨a.trace, fun c => (a.mem.cell c).word, ProverAsm.Model.Witness.Columns.gPowers a.run.span, a.prog,
    keccakInputsOf a.blocks (2 ^ a.layout.taus.toList.getD opKeccak 0), 2 ^ a.layout.taus.toList.getD t 0,
    kind.padding⟩

/-- The windows of table `t`'s fill: the table's height for every column, none for the `KECCAK` input lanes. -/
def fillWindows (kind : TableKind) (n : Nat) : Array (Array K) :=
  Array.ofFn (n := kind.nCommittedColumns) fun c =>
    if kind = .keccak ∧ keccakIn ≤ c.val ∧ c.val < keccakOut then #[] else Array.replicate n 0

theorem fill_of {t : Nat} {kind : TableKind} (h : ProverAsm.Model.Witness.Tables.tables[t]? = some kind) (i : Nat) :
    a.fill t i = (kind.fill (fillCtx a kind t) (fillWindows kind (2 ^ a.layout.taus.toList.getD t 0))).getD i #[] := by
  unfold BuildArgs.fill tableFill
  rw [h]
  rfl

theorem fillCtx_agrees (h : RunRows prog img steps a) (kind : TableKind) (t : Nat) :
    CtxAgrees (fillCtx a kind t) img where
  gpow i hi := by simp [fillCtx, ProverAsm.Model.Witness.Columns.gPowers]
  mem i hi := h.agrees.memWord ⟨i, hi⟩
  le := h.memLe.trans (by decide)
  inj x y hx hy e := by
    have hp : 2 ^ κ ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) h.memLe
    refine ProverAsm.Model.Execute.gInj ?_ ?_ e
    · simp only [Set.mem_Iio]; omega
    · simp only [Set.mem_Iio]; omega

/-- **`q_keccak`'s input lanes**: the committed states hold the input of each `KECCAK` step. -/
theorem keccakInputs_of (h : RunRows prog img steps a) {n : Nat}
    (hn : ((entriesOf (powIndex κ) img prog.logSize steps).tabs.getD 5 #[]).size ≤ n) {x : Nat}
    (hx : x < ((entriesOf (powIndex κ) img prog.logSize steps).tabs.getD 5 #[]).size) (l : Fin 25) :
    (keccakInputsOf a.blocks n).getD (l.val * n + x) 0 =
      K.ofLane (Keccak.lane (ProverAsm.Model.Witness.Tables.keccakParts (powIndex κ) img
        ((entriesOf (powIndex κ) img prog.logSize steps).tabs.getD 5 #[])[x].step.fp
        ((entriesOf (powIndex κ) img prog.logSize steps).tabs.getD 5 #[])[x].step.ins).1 l) := by
  have hop := ProverAsm.Model.Witness.Tables.entriesOf_opcode (powIndex κ) img prog.logSize steps 5 _
    (Array.getElem_mem hx)
  have hR : (rowsOf (powIndex κ) img prog.logSize steps).tabs.getD 5 #[] =
      ((entriesOf (powIndex κ) img prog.logSize steps).tabs.getD 5 #[]).map
        (ProverAsm.Model.Witness.Tables.Entry.row (powIndex κ) img) := by
    rw [ProverAsm.Model.Witness.Tables.rowsOf_tabs]
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
    cases (entriesOf (powIndex κ) img prog.logSize steps).tabs[5]? <;> simp
  have hk : a.trace.keccak.size = ((entriesOf (powIndex κ) img prog.logSize steps).tabs.getD 5 #[]).size := by
    have := h.agrees.keccakRows
    rw [hR, Array.size_map] at this
    exact this
  have hb := h.agrees.blocks x (by rw [show a.run.keccakRows = a.trace.keccak.size from rfl, hk]; exact hx)
  rw [hR] at hb
  have hxn : x < n := by omega
  have hl := l.isLt
  have hi : l.val * n + x < qkeccakSlots * n := by
    have h1 : (l.val + 1) * n ≤ qkeccakSlots * n :=
      Nat.mul_le_mul_right n ((show l.val + 1 ≤ 25 by omega).trans (by decide))
    rw [Nat.succ_mul] at h1
    omega
  have hmod : (l.val * n + x) % n = x := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hxn]
  have hdiv : (l.val * n + x) / n = l.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hxn, Nat.zero_add]
  have hls : l.val < qkeccakSlots := by
    have : 25 ≤ qkeccakSlots := by decide
    omega
  have e1 : (keccakInputsOf a.blocks n).getD (l.val * n + x) 0 = laneK (a.blocks.getD x zeroState) l.val := by
    unfold keccakInputsOf
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hi]
    simp only [Option.getD_some, hmod, hdiv, ProverAsm.Model.Witness.Columns.stateSlotsAt]
    rw [Array.getD_eq_getD_getElem?]
    simp [hls]
  have hb' : a.blocks.getD x zeroState = inState (((entriesOf (powIndex κ) img prog.logSize steps).tabs.getD 5
      #[]).map (ProverAsm.Model.Witness.Tables.Entry.row (powIndex κ) img)) x := hb
  rw [e1, hb', ProverAsm.Model.Witness.Columns.laneK_inState _ _ hl, ProverAsm.Model.Witness.Tables.cellAt_map,
    dite_eq_left hx]
  generalize ((entriesOf (powIndex κ) img prog.logSize steps).tabs.getD 5 #[])[x] = e at hop ⊢
  unfold ProverAsm.Model.Witness.Tables.Entry.row
  cases hc : e.step.ins with
  | keccak om otail ob8 ocap oout ox f =>
    rw [ProverAsm.Model.Witness.Tables.rowIn_keccak]
    generalize ProverAsm.Model.Witness.Tables.keccakParts (powIndex κ) img e.step.fp _ = P
    have hin : keccakIn = 18 := rfl
    rw [Array.getD_eq_getD_getElem?, hin]
    simp only [Array.append_assoc]
    rw [Array.getElem?_append_right (by simp), Array.getElem?_append_left (by simp)]
    simp [laneK]
  | _ => rw [hc] at hop; exact absurd hop (by simp [LeanIsaInstruction.opcode, opTableIdx])

/-- **The tables' columns**: `fill_table`'s are the specification's, from the recorded trace. -/
theorem RunRows.fills (h : RunRows prog img steps a) {L : Layout}
    (hL : buildLayout (bytecodeWords prog) κ
      ((rowsOf (powIndex κ) img prog.logSize steps).tabs.toList.map (·.size)) = some L)
    (hl : a.stackLayout = StackLayout.ofLayout L) :
    FillsTables (rowsOf (powIndex κ) img prog.logSize steps) L.tableLogHeights a.fill := by
  have htau : a.layout.taus.toList = L.tableLogHeights := congrArg StackLayout.taus hl
  intro t ht i hi hn
  obtain ⟨kind, hk, hix, hw, hkec⟩ : ∃ kind, ProverAsm.Model.Witness.Tables.tables[t]? = some kind ∧ kind.index = t ∧
      kind.nCommittedColumns = tableWidths.getD t 0 ∧ (kind = .keccak ↔ t = opKeccak) := by
    rw [ProverAsm.Model.Witness.Columns.tableWidths_eq]
    interval_cases t
    · exact ⟨.arith true, rfl, rfl, rfl, by decide⟩
    · exact ⟨.arith false, rfl, rfl, rfl, by decide⟩
    · exact ⟨.set, rfl, rfl, rfl, by decide⟩
    · exact ⟨.deref, rfl, rfl, rfl, by decide⟩
    · exact ⟨.jump, rfl, rfl, rfl, by decide⟩
    · exact ⟨.keccak, rfl, rfl, by decide, by decide⟩
  -- the `KECCAK` table's rows fit its height
  have hfit : ((entriesOf (powIndex κ) img prog.logSize steps).tabs.getD 5 #[]).size ≤
      2 ^ a.layout.taus.toList.getD opKeccak 0 := by
    obtain ⟨-, -, -, hs, -⟩ := ProverAsm.Model.Witness.Columns.layout_facts hL
    have hR : ((rowsOf (powIndex κ) img prog.logSize steps).tabs.getD 5 #[]).size =
        ((entriesOf (powIndex κ) img prog.logSize steps).tabs.getD 5 #[]).size := by
      rw [ProverAsm.Model.Witness.Tables.rowsOf_tabs]
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
      cases (entriesOf (powIndex κ) img prog.logSize steps).tabs[5]? <;> simp
    rw [htau, show L.tableLogHeights.getD opKeccak 0 = _ from hs, ← hR,
      ProverAsm.Model.Witness.Columns.nStepsLog_eq]
    exact (ProverAsm.Model.End.log2Ceil_le_iff _ _).mp (Nat.le_max_left _ _)
  have hrel : TableRel (fillCtx a kind t) κ img kind
      ((entriesOf (powIndex κ) img prog.logSize steps).tabs.getD kind.index #[]) := by
    obtain ⟨rs, htr, hrec⟩ := h.trace
    by_cases hkk : kind = .keccak
    · refine ProverAsm.Model.Trace.tableRel_of_records (ctx := fillCtx a kind t) hrec htr h.code
        (fun x hx l => ?_) kind
      have ht5 : t = opKeccak := hkec.mp hkk
      subst ht5
      exact keccakInputs_of h hfit hx l
    · -- the lanes are asked of the `KECCAK` table's context only
      have := ProverAsm.Model.Trace.tableRel_of_records (ctx := fillCtx a kind opKeccak) hrec htr h.code
        (fun x hx l => keccakInputs_of h hfit hx l) kind
      cases kind with
      | keccak => exact absurd rfl hkk
      | arith b => cases b <;> exact ⟨this.1, fun x h1 h2 => ⟨(this.2 x h1 h2).pc, (this.2 x h1 h2).fp,
          (this.2 x h1 h2).ins, (this.2 x h1 h2).bc, (this.2 x h1 h2).counts, (this.2 x h1 h2).inMem⟩⟩
      | set => exact ⟨this.1, fun x h1 h2 => ⟨(this.2 x h1 h2).pc, (this.2 x h1 h2).fp,
          (this.2 x h1 h2).ins, (this.2 x h1 h2).bc, (this.2 x h1 h2).counts, (this.2 x h1 h2).inMem⟩⟩
      | deref => exact ⟨this.1, fun x h1 h2 => ⟨(this.2 x h1 h2).pc, (this.2 x h1 h2).fp,
          (this.2 x h1 h2).ins, (this.2 x h1 h2).bc, (this.2 x h1 h2).counts, (this.2 x h1 h2).inMem⟩⟩
      | jump => exact ⟨this.1, fun x h1 h2 => ⟨(this.2 x h1 h2).pc, (this.2 x h1 h2).fp,
          (this.2 x h1 h2).ins, (this.2 x h1 h2).bc, (this.2 x h1 h2).counts, (this.2 x h1 h2).inMem⟩⟩
  have hwn : ∀ c (hc : c < (fillWindows kind (2 ^ a.layout.taus.toList.getD t 0)).size),
      (fillWindows kind (2 ^ a.layout.taus.toList.getD t 0))[c] =
        if kind = .keccak ∧ keccakIn ≤ c ∧ c < keccakOut then #[]
        else Array.replicate (2 ^ a.layout.taus.toList.getD t 0) 0 := fun c hc => by
    simp [fillWindows]
  have hiw : i < (fillWindows kind (2 ^ a.layout.taus.toList.getD t 0)).size := by
    simpa [fillWindows, hw] using hi
  have hni : ¬ (kind = .keccak ∧ keccakIn ≤ i ∧ i < keccakOut) := fun ⟨h1, h2⟩ => hn ⟨hkec.mp h1, h2⟩
  rw [fill_of hk, ProverAsm.Model.Witness.Tables.fill_eq kind (fillCtx a kind t) img prog.logSize steps
    (a.layout.taus.toList.getD t 0) (fillCtx_agrees h kind t) hrel rfl rfl _ (by simp [fillWindows])
    (fun c hc => by
      rw [hwn c hc]
      split
      · exact .inl rfl
      · exact .inr (by simp [fillCtx]))
    (fun hk c hc h1 h2 => by rw [hwn c hc, ite_eq_left ⟨hk, h1, h2⟩]; rfl)]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using hiw), Option.getD_some,
    Array.getElem_mapFinIdx, hwn i hiw, ite_eq_right hni, ite_eq_right (by simp), hix, htau]
  unfold specColumn tableCol
  by_cases hkk : kind = .keccak
  · obtain rfl := hkec.mp hkk
    subst hkk
    by_cases ho : keccakOut ≤ i ∧ i < keccakInw
    · rw [ite_eq_left ⟨rfl, ho⟩, ite_eq_left ⟨rfl, ho⟩]
      rfl
    · rw [ite_eq_right (fun hh => ho hh.2), ite_eq_right (fun hh => ho hh.2)]
  · rw [ite_eq_right (fun hh => hkk hh.1), ite_eq_right (fun hh => hkk (hkec.mpr hh.1))]

/-- **The build has a witness, and its stack has the layout's lanes.** -/
theorem RunRows.build (h : RunRows prog img steps a)
    (hl : a.layout = ProverAsm.Model.Layout.layoutOf prog.logSize κ (rowCounts prog img steps)) {chunk : Nat}
    (hc : 0 < chunk) : ∃ L w, buildLayout (bytecodeWords prog) κ
        ((rowsOf (powIndex κ) img prog.logSize steps).tabs.toList.map (·.size)) = some L ∧
      a.stackLayout = StackLayout.ofLayout L ∧
      ProverAsm.Model.Witness.Columns.build chunk a.fill a.run a.stackLayout = some w ∧
      w.q.size = L.stackLanes <<< (L.stackLog - 6) := by
  obtain ⟨L, hL, hs, hb⟩ := h.layout hl
  obtain ⟨h1, h2⟩ := ProverAsm.Model.Witness.Columns.rowsOf_sizes (powIndex κ) img prog.logSize steps
  obtain ⟨w, hw, -, -, hq⟩ := ProverAsm.Model.Witness.Columns.build_eq img _ _ L hL h1 (by rw [hb]; exact h2) a.run
    h.agrees a.fill (h.fills hL hs) chunk hc
  exact ⟨L, w, hL, hs, by rw [hs]; exact hw, hq⟩

end

end

#guard_axioms RunRows.build

end ProverAsm.Contract.Prove
