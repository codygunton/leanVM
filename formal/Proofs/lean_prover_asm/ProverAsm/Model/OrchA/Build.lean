module

public import ProverAsm.Model.OrchA.Pcs
public import ProverAsm.Model.Witness.Columns.Witness
public import ProverAsm.Model.End.Prove

/-!
# `cpu::build`, from the witness build's model

The orchestration's `Callees.build` and `Callees.columns` as lane A's model of the witness build
(`Witness.Columns.build`, `StackWitness.columns`): `buildA` runs the model at what it reads of the
layout (`stackLayoutA`) on the run's data and the tables' fill, and keeps the stack, the `KECCAK`
words, the layout, the memory's log-size and `Blocks::place`'s reduction of the run's `KECCAK`
rows; `columnsA` reads the columns back.

`build_of`: on a witness `W` of the execution, `layout_of`'s layout being lane A's model and the
run's data and the tables' fill agreeing with `W`'s rows (`build_witness`), the build's columns
are `W.cols` (`RunA.cols`), its stack cuts `W.stack` in the layout's lanes (`StackCut`), its
`q_keccak` window is `W`'s `qkeccak` column and its reduction is `shape` of `W`'s `KECCAK` rows
(lane A's half of `KeccakWitnessEnds`).

Named hypotheses: `WriteCommittedSpec`, that `Witness::write_committed` writes what the model's
`place` writes (owner: B, `writeCommitted_col`, `cody/prover-fv/b-kgkr-witness`); `BuildRunA`,
that the run's data agree with the rows (`RunAgrees`; its `keccakRows` is
`tr.keccak.len() = W.rows.getD opKeccak 0`, owner: B, `executeOnce_spec`,
`cody/prover-fv/b-exec` 6e2aa19f3e) and the tables' fill is their columns (owner: `tables.rs`).
-/

namespace ProverAsm.Model.OrchA

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol.Verifier
open LeanVM.Extraction ProverAsm.Model.Orch ProverAsm.Model.Witness.Columns

@[expose] public section

variable {T : Types}

open ProverAsm.Model.Witness.Columns in
theorem build_witness_rows {prog : LeanIsaProgram} {input : PublicInput} {t : LeanVM.Semantics.Execution prog}
    {W : LeanVM.Prover.Witness} (h : witness? prog input t = some W) :
    ∃ steps : Array Step,
      runSteps (powIndex t.logMemorySize) (powIndex prog.logSize) prog t = some steps ∧
      let acc := rowsOf (powIndex t.logMemorySize) t.memory prog.logSize steps
      W.rows = acc.tabs.toList.map (·.size) ∧
      ∀ (r : Run), RunAgrees t.memory acc r → ∀ (fill : Nat → Nat → Array K),
        FillsTables acc W.layout.tableLogHeights fill →
        ∀ chunk, 0 < chunk →
        ∃ w, build chunk fill r (StackLayout.ofLayout W.layout) = some w ∧
          w.columns (StackLayout.ofLayout W.layout) = W.cols ∧
          W.stack = w.q ++ Array.replicate (2 ^ W.layout.stackLog - w.q.size) 0 ∧
          w.q.size = W.layout.stackLanes <<< (W.layout.stackLog - 6) := by
  unfold witness? at h
  split_ifs at h
  rcases hrs : runSteps (powIndex t.logMemorySize) (powIndex prog.logSize) prog t with _ | steps
  · simp [hrs] at h
  simp only [hrs] at h
  split_ifs at h
  obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp h
  refine ⟨steps, rfl, rfl, fun r hr fill hfill chunk hchunk ↦ ?_⟩
  obtain ⟨hmem, hbc⟩ := rowsOf_sizes (powIndex t.logMemorySize) t.memory prog.logSize steps
  have hbc' : (rowsOf (powIndex t.logMemorySize) t.memory prog.logSize steps).bc.size =
      2 ^ L.logBytecode := by rw [logBytecode_eq hL]; exact hbc
  obtain ⟨w, hb, hc, hs, hq⟩ := build_eq t.memory _ _ L hL hmem hbc' r hr fill hfill chunk hchunk
  simp only [buildWitness]
  exact ⟨w, hb, hc, hs, hq⟩


/-! ## The glue -/

/-- What `cpu::build` reads of `cpu::Layout`: the placements, the stack's shape, the heights. -/
def stackLayoutA (l : Orch.Layout T) : StackLayout :=
  ⟨l.placements, l.shape.mu, l.shape.nLanes, l.taus⟩

/-- **`cpu::build` as the orchestration calls it** (`Callees.build`): the witness build's model at
the memory fill's chunk `chunk`, on the run's data `run` and the tables' fill `fill`; its stack and
`KECCAK` words, the layout, the memory's log-size, and `Blocks::place`'s reduction of
`tr.keccak.len()` steps. A failed build, a panic of the Rust, leaves an empty witness. -/
def buildA (logMemLen : T.Memory → Nat) (chunk : Nat)
    (run : T.Program → Orch.Execution T → Blocks → Run)
    (fill : T.Program → Orch.Execution T → Nat → Nat → Array K) (program : T.Program)
    (exec : Orch.Execution T) (l : Orch.Layout T) (blocks : Blocks) : Orch.Witness T :=
  let r := run program exec blocks
  let sw := (build chunk (fill program exec) r (stackLayoutA l)).getD ⟨#[], #[], #[]⟩
  ⟨sw.q, (sw.words.toList, sw.inputs.toList), l, logMemLen exec.mem,
    ⟨shape r.keccakRows, r.keccakRows⟩⟩

/-- **`Witness::columns`** (`Callees.columns`): the model's columns of the witness's stack and
`KECCAK` words at its layout. -/
def columnsA (w : Orch.Witness T) : List (Array K) :=
  (StackWitness.columns ⟨w.q, w.virt.1.toArray, w.virt.2.toArray⟩ (stackLayoutA w.layout)).toList

/-- **`Witness::write_committed` writes what the witness build's `place` writes** (owner: B,
`writeCommitted_col`, `cody/prover-fv/b-kgkr-witness`): slot `s` of step `x` of the committed
states of `steps` steps, at `s·n + x` for the padded steps `n`, is `stateSlotsAt`'s. -/
def WriteCommittedSpec (C : Callees T) : Prop :=
  ∀ (steps : Nat) (lanes : List KeccakState) (s : Nat) (hs : s < qkeccakSlots) (x : Nat),
    x < 2 ^ (shape steps).nLog →
      (C.writeCommitted (shape steps) lanes).getD (s * 2 ^ (shape steps).nLog + x) 0 =
        (stateSlotsAt lanes.toArray x)[s]'hs

/-- **The run's data and the tables' fill agree with the witness's rows** (owners: B's executor,
`executeOnce_spec` at `cody/prover-fv/b-exec` 6e2aa19f3e, whose `tr.keccak.len()` is
`RunAgrees.keccakRows`; `tables.rs`'s fill): at the steps of `t`, the run of `program` with the
lanes `blocks` agrees with their rows, and every table's column with a window is theirs
(`FillsTables`). -/
structure BuildRunA (run : T.Program → Orch.Execution T → Blocks → Run)
    (fill : T.Program → Orch.Execution T → Nat → Nat → Array K) (program : T.Program)
    (exec : Orch.Execution T) (blocks : Blocks) (prog : LeanIsaProgram)
    (t : LeanVM.Semantics.Execution prog) (W : LeanVM.Prover.Witness) : Prop where
  agrees : ∀ steps,
    runSteps (powIndex t.logMemorySize) (powIndex prog.logSize) prog t = some steps →
    RunAgrees t.memory (rowsOf (powIndex t.logMemorySize) t.memory prog.logSize steps)
      (run program exec blocks)
  fill : ∀ steps,
    runSteps (powIndex t.logMemorySize) (powIndex prog.logSize) prog t = some steps →
    FillsTables (rowsOf (powIndex t.logMemorySize) t.memory prog.logSize steps)
      W.layout.tableLogHeights (fill program exec)

/-- **`cpu::build` keeps its layout** (`BuildKeepsLayout`) when it is `buildA`. -/
theorem buildKeepsLayout_of (C : Callees T) {chunk : Nat}
    {run : T.Program → Orch.Execution T → Blocks → Run}
    {fill : T.Program → Orch.Execution T → Nat → Nat → Array K}
    (hbuild : C.build = buildA C.logMemLen chunk run fill) : BuildKeepsLayout C := by
  intro program exec l blocks
  rw [hbuild]
  exact ⟨rfl, rfl⟩

/-! ## The layout as the model reads it -/

/-- `layout_of`'s layout, as the witness build reads it, is the verifier's layout's. -/
theorem stackLayoutA_layoutOfA (blk : Layout.Block → T.Block) {bytecode : List K}
    {logMemory : Nat} {rows : List Nat} {L : LeanVM.Protocol.Verifier.Layout}
    (h : buildLayout bytecode logMemory rows = some L) :
    stackLayoutA (layoutOfA blk L.logBytecode logMemory rows) = StackLayout.ofLayout L := by
  obtain ⟨hlen, -⟩ := Layout.buildLayout_some h
  rw [← toList_rowsVec hlen] at h
  obtain ⟨htaus, -, -, -, hp, hs⟩ := Layout.layoutOf_eq h
  simp only [stackLayoutA, layoutOfA, layoutOfRs, StackLayout.ofLayout, stackedPlacements]
  rw [htaus, hp, hs]

/-- A layout's lanes fit its stack. -/
theorem stackLanes_fit {bytecode : List K} {κ : Nat} {rows : List Nat}
    {L : LeanVM.Protocol.Verifier.Layout} (h : buildLayout bytecode κ rows = some L) :
    6 ≤ L.stackLog ∧ L.stackLanes <<< (L.stackLog - 6) ≤ 2 ^ L.stackLog := by
  obtain ⟨-, -, -, -, -, hlog, hlanes⟩ := Witness.Columns.buildLayout_some h
  have hsl : 6 ≤ L.stackLog := by
    rw [hlog, placementsOf_eq]; exact (Nat.le_max_left _ _).trans' (by decide)
  have hl : L.stackLanes = committedLanes (placedTotal (kappasOf L)) L.stackLog := by
    rw [hlanes, hlog, placementsOf_eq]
  rw [hl]
  exact ⟨hsl, (committed_bounds _ _ hsl (placedTotal_le _ L hlog)).2⟩

/-- **The committed words cut the stack** (`StackCut`) when they are `n` lanes of `2^(μ-6)` words
within `2^μ`, the stack them zero-padded. -/
theorem stackCut_of {q stack : Array K} {μ n : Nat} (hμ : 6 ≤ μ) (hq : q.size = n <<< (μ - 6))
    (hle : n <<< (μ - 6) ≤ 2 ^ μ) (hs : stack = q ++ Array.replicate (2 ^ μ - q.size) 0) :
    StackCut q stack μ := by
  rw [Nat.shiftLeft_eq] at hq hle
  refine ⟨n, ?_, hq, fun i ↦ ?_⟩
  · have h2 : 2 ^ μ = 2 ^ (μ - 6) * 64 := by
      rw [show (64 : Nat) = 2 ^ 6 from rfl, ← Nat.pow_add, Nat.sub_add_cancel hμ]
    rw [h2, Nat.mul_comm n] at hle
    exact Nat.le_of_mul_le_mul_left hle (Nat.two_pow_pos _)
  · rw [hs]
    by_cases hi : i < q.size
    · simp [Array.getD_eq_getD_getElem?, Array.getElem?_append_left hi]
    · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (show q.size ≤ i by omega),
        Array.getElem?_append_right (show q.size ≤ i by omega), Array.getElem?_replicate]
      split <;> rfl

theorem getD_fold_set_below {α : Type} (n base : Nat) (val : Nat → α) (xs : Array α) {c : Nat}
    (hc : c < base) (d : α) :
    (Nat.fold n (fun k _ w ↦ w.set! (base + k) (val k)) xs).getD c d = xs.getD c d :=
  fold_inv (fun _ w ↦ w.getD c d = xs.getD c d) n _ xs rfl fun i _ w hw ↦ by
    simp only [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds,
      Array.getElem?_setIfInBounds, show base + i ≠ c by omega, ↓reduceIte] at hw ⊢
    exact hw

/-- **`Witness::columns`' `q_keccak`** is its window of the stack. -/
theorem columns_qkeccak (w : StackWitness) (L : LeanVM.Protocol.Verifier.Layout) {pl : Placement}
    (hpl : L.placements.getD qkeccak none = some pl) :
    (w.columns (StackLayout.ofLayout L)).getD qkeccak #[] =
      w.q.extract pl.index (pl.index + 2 ^ pl.variableCount) := by
  have hs : (stackedPlacements L)[qkeccak]? = some (some pl) := by
    have h : (stackedPlacements L).getD qkeccak none = some pl :=
      (getD L.placements (c := qkeccak) (by decide)).trans hpl
    rcases h' : (stackedPlacements L)[qkeccak]? with _ | x
    · rw [List.getD_eq_getElem?_getD, h'] at h; cases h
    · rw [List.getD_eq_getElem?_getD, h', Option.getD_some] at h; rw [h]
  unfold StackWitness.columns
  dsimp only
  rw [getD_fold_set_below _ _ _ _ (by decide), getD_fold_set_below _ _ _ _ (by decide)]
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, List.getElem?_zipIdx]
  simp only [StackLayout.ofLayout, hs, Option.map_some, Option.getD_some, qkeccakSlotOf_eq,
    Nat.zero_add]
  rw [show keccakSlot qkeccak = none by rw [keccakSlot_eq]; decide]

/-! ## The contract -/

/-- **`cpu::build`'s witness on the run is the specification's** (`RunA.cols`, `RunA.stack`, lane
A's half of `KeccakWitnessEnds`): `layout_of` being lane A's model, `cpu::build` and
`Witness::columns` the witness build's (`buildA`, `columnsA`), the executor's sizes the
specification's, and the run's data and the tables' fill agreeing with `W`'s rows. -/
theorem build_of (C : Callees T) (blk : Layout.Block → T.Block)
    (hlayout : C.layoutOf = layoutOfA blk) {chunk : Nat} (hchunk : 0 < chunk)
    {run : T.Program → Orch.Execution T → Blocks → Run}
    {fill : T.Program → Orch.Execution T → Nat → Nat → Array K}
    (hbuild : C.build = buildA C.logMemLen chunk run fill) (hcolumns : C.columns = columnsA)
    {prog : LeanIsaProgram} {input : PublicInput} {t : LeanVM.Semantics.Execution prog}
    {W : LeanVM.Prover.Witness} (hW : witness? prog input t = some W) {program : T.Program}
    {exec : Orch.Execution T} {blocks : Blocks} (hlb : C.logBytecode program = prog.logSize)
    (hlm : C.logMemLen exec.mem = t.logMemorySize) (hrows : C.rowCounts exec.trace = W.rows)
    (hrun : BuildRunA run fill program exec blocks prog t W) :
    let w := C.build program exec (C.layoutOf (C.logBytecode program) (C.logMemLen exec.mem)
      (C.rowCounts exec.trace)) blocks
    (C.columns w).toArray = W.cols ∧ StackCut w.q W.stack W.layout.stackLog ∧
      qKeccakOf w = W.cols.getD qkeccak #[] ∧
      w.keccakReduction = ⟨shape (W.rows.getD opKeccak 0), W.rows.getD opKeccak 0⟩ := by
  have hL := buildLayout_of_witness hW
  have hlb' : C.logBytecode program = W.layout.logBytecode := by
    rw [hlb, (Bus.Balance.witness_layout hW).2]
  obtain ⟨steps, hsteps, hWrows, hbw⟩ := build_witness_rows hW
  obtain ⟨sw, hb, hcols, hstack, hsize⟩ := hbw _ (hrun.agrees steps hsteps) _
    (hrun.fill steps hsteps) chunk hchunk
  have hl := stackLayoutA_layoutOfA blk hL
  -- the run's `KECCAK` rows are `W`'s
  have hk : (run program exec blocks).keccakRows = W.rows.getD opKeccak 0 := by
    rw [(hrun.agrees steps hsteps).keccakRows, hWrows]
    simp only [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?, List.getElem?_map,
      Array.getElem?_toList]
    rw [show opKeccak = 5 from rfl]
    cases (rowsOf (powIndex t.logMemorySize) t.memory prog.logSize steps).tabs[5]? <;> rfl
  dsimp only
  rw [hbuild, hlayout, hlb', hlm, hrows]
  simp only [buildA, hl, hb, Option.getD_some]
  obtain ⟨h6, hfit⟩ := stackLanes_fit hL
  refine ⟨?_, stackCut_of h6 hsize hfit hstack, ?_, by rw [hk]⟩
  · rw [hcolumns, columnsA]
    simp only [Array.toArray_toList, hl]
    exact hcols
  · -- `q_keccak`'s window
    have h5 : qkeccak ∈ blockColsOf (kappasOf W.layout) :=
      (mem_blockColsOf_layout W.layout 5).mpr (by decide)
    obtain ⟨-, -, -, -, hpl, -, -⟩ := Witness.Columns.buildLayout_some hL
    have hp5 := placement_block W.layout hpl h5
    rw [← hcols, columns_qkeccak sw W.layout hp5]
    simp only [qKeccakOf, Orch.Layout.window]
    have hag := (layoutOfA_spec blk hL).2.2.1
    rw [hag, getD _ (by decide), hp5]
    rfl

end

end ProverAsm.Model.OrchA
