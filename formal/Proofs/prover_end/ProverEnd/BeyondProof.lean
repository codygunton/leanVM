import ProverEnd.BeyondDraft
import ProverEnd.BeyondChecks
import ProverEnd.End
import ProverEnd.ReplayParts
import ProverAsm.Contract.Prove.BuildRows
import ProverAsm.Contract.Prove.ReplayRowsOf
import ProverAsm.Model.OrchA.Build
import ProverAsm.Model.OrchA.Aligned
import ProverAsm.Model.OrchA.BusFollows
import ProverAsm.Model.OrchA.FormsDeg2
import ProverAsm.Model.OrchA.Leaves
import ProverAsm.Model.OrchA.TableFollows

namespace ProverFv.Drafts.C11Beyond

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol.Verifier
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Extraction
open ProverAsm.Model ProverAsm.Model.Orch ProverAsm.Model.OrchA ProverAsm.Model.End ProverAsm.Model.ExecOrch
open ProverAsm.Contract.Prove ProverAsm.Contract.Layout
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (ExecError WalkState)
open ProverAsm.Model.Segments (toExecution)
open ProverAsm.Model.Trace (Emit)
open ProverX64V3Clmul.Shim (StartProgram)
open ProverX64V3Clmul.Execute.ExecOnce (serialExec)

theorem segmentRunSupplied : SegmentRunSupplied := by
  intro Block C x program hv hsp result h
  rcases h with ⟨m, y, es, h, hC⟩ | ⟨e, h, hC⟩
  · exact ⟨1, ProverEnd.Beyond.segExecutesAs_of_serial hv hsp h hC⟩
  · exact ⟨1, ProverEnd.Beyond.segExecutesAs_of_fails hv hsp h hC⟩

theorem modelsSupplied : ModelsSupplied := fun _ _ _ ↦
  { blocks := fun _ ↦ rfl
    layout := rfl
    build := fun _ _ _ _ ↦ ⟨rfl, rfl⟩
    balance := rfl
    table := rfl
    commit := rfl
    ood := rfl
    mle := fun _ _ ↦ rfl
    open_ := rfl }

theorem ladder_some {μ ρ : Nat} (hμ1 : Whir.minLogStack ≤ μ) (hμ2 : μ ≤ Whir.maxLogStack)
    (hρ1 : 1 ≤ ρ) (hρ4 : ρ ≤ 4) : ∃ config, Whir.ladder μ ρ = some config := by
  have hall : ((List.range 15).all fun i ↦ (List.range 4).all fun j ↦
      (Whir.ladder (16 + i) (1 + j)).isSome) = true := by decide +kernel
  have h := List.all_eq_true.1 (List.all_eq_true.1 hall (μ - 16)
    (List.mem_range.2 (by unfold Whir.maxLogStack at hμ2; omega))) (ρ - 1)
    (List.mem_range.2 (by omega))
  rw [show 16 + (μ - 16) = μ by unfold Whir.minLogStack at hμ1; omega,
    show 1 + (ρ - 1) = ρ by omega] at h
  exact Option.isSome_iff_exists.1 h

open ProverAsm.Model.KeccakGkr.Witness (Buf colBuf writeCommitted WrittenBy ColOf colOf_writeCommitted runLoop_mwrites) in
/-- Past the states, `write_committed` with no slice to zero leaves the buffer as it was. -/
theorem writeCommitted_past {shape : ProverAsm.Model.KeccakGkr.Witness.Shape} (hv : shape.Valid) (inputs : Array KeccakState) (committed fresh : Buf) {p : Nat}
    (h1 : shape.slots * shape.n ≤ p) : writeCommitted shape inputs committed 0 fresh p = committed p := by
  unfold writeCommitted
  generalize (if (inputs.size + 511) / 512 < shape.nBlocks then _ else none : Option Buf) = pad
  have h := ((runLoop_mwrites hv (inputs := inputs) (pad := pad) (extent := none) (written := (inputs.size + 511) / 512) (fun e h ↦ by cases h))
    ⟨ProverAsm.Model.KeccakGkr.Witness.colNew shape 0 committed, fun _ ↦ 0⟩ p).1.2 (by omega)
  refine Eq.trans h ?_
  simp [ProverAsm.Model.KeccakGkr.Witness.colNew]

/-- The specification's `q_keccak` column of a witness, from the replay's rows. -/
theorem witness_qkeccak {prog : LeanIsaProgram} {input : PublicInput} {t : Semantics.Execution prog} {W : LeanVM.Prover.Witness}
    (hW : witness? prog input t = some W) (R : ReplayFacts prog input t) :
    let rows := (rowsOf (powIndex t.logMemorySize) t.memory prog.logSize R.steps).tabs.getD 5 #[]
    let h := W.layout.tableLogHeights.getD opKeccak 0
    W.cols.getD qkeccak #[] = qkeccakColumn rows h (midStates rows h) := by
  unfold witness? at hW
  rw [ite_eq_left R.boundary] at hW
  simp only [R.replay] at hW
  split at hW
  · obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.1 hW
    simp only [buildWitness]
    unfold colsOf
    simp [columnAt, qkeccak, opKeccak]
  · cases hW

/-- The build's witness depends on no Keccak buffer. -/
theorem haltWitness_eq (v : Free) (x : Input) (program : ProverAsm.Model.Shim.Program) (y : WalkState GPow) (es : List Emit)
    (c : ProverAsm.Model.KeccakGkr.Witness.Buf) :
    haltWitness v x program y es = witnessOfRun (v.callees (haltRun program y es) c) program program.decoded.witness (x.input.word0, x.input.word1)
      (serialExec program y es) := rfl

theorem witnessOfRun_eq (v : Free) (x : Input) (program : ProverAsm.Model.Shim.Program) (y : WalkState GPow) (es : List Emit)
    (c : ProverAsm.Model.KeccakGkr.Witness.Buf) :
    witnessOfRun (v.callees (haltRun program y es) c) program program.decoded.witness (x.input.word0, x.input.word1) (serialExec program y es) =
      buildOf v.chunk program (serialExec program y es) (layoutOfRun (v.callees (haltRun program y es) c) program (serialExec program y es)) ⟨y.2.2.toList⟩ := rfl

/-- The build's model with the fill at given heights. -/
theorem buildOf_eq (C : Callees T) (hC : C.logMemLen = fun m ↦ Nat.log2 m.len) (chunk : Nat) (program : ProverAsm.Model.Shim.Program) (e : Orch.Execution T)
    (l : Orch.Layout T) (ks : Orch.Blocks) (taus : List Nat) (h : l.taus = taus) :
    buildOf chunk program e l ks = buildA C.logMemLen chunk buildRunOf (fun p e ↦ buildFillOf p e ks taus) program e l ks := by
  subst h
  rw [hC]
  rfl

/-- The build's arguments for the run. -/
def haltArgs (x : Input) (program : ProverAsm.Model.Shim.Program) (y : WalkState GPow) (es : List Emit) (t : Semantics.Execution x.prog)
    (steps : Array Step) : BuildArgs where
  mem := imageOf (pagedMem y y.1.pages)
  pages := fun _ ↦ 0
  pagesBuf := 0
  pagesCap := 0
  urBuf := 0
  urCap := 0
  trace := (serialExec (Block := ProverAsm.Model.Layout.Block) program y es).trace.rows
  bytecodeCount := bcCounts program y
  counts := 1 + max ((bcCounts program y).foldl max 0) y.1.counts
  cycles := 0
  memUsed := (toExecution y).memUsed
  prog := (program.decoded.prog.map ProverAsm.Model.Execute.Op.toTables).toArray
  blocks := y.2.2
  blocksBuf := 0
  blocksCap := 0
  layout := ProverAsm.Model.Layout.layoutOf x.prog.logSize t.logMemorySize (rowCounts x.prog t.memory steps)
  inputs := fun _ ↦ False

section
variable {x : Input} {program : ProverAsm.Model.Shim.Program} {m : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow}
  {es : List Emit} {t : Semantics.Execution x.prog} {W : LeanVM.Prover.Witness}

theorem halt_rows (h : Halts x program m y es t W) (R : ReplayFacts x.prog x.input t) :
    RunRows x.prog t.memory R.steps (haltArgs x program y es t R.steps) :=
  rows_of_serial h.valid h.started h.serial (P := y.1.pages) ⟨Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ h.executed R
    (ProverEnd.replayParts_of_execute h.executed R)

theorem halt_counts (h : Halts x program m y es t W) (R : ReplayFacts x.prog x.input t) :
    let e := serialExec (Block := ProverAsm.Model.Layout.Block) program y es
    [e.trace.rows.xor.size, e.trace.rows.mul.size, e.trace.rows.set.size, e.trace.rows.deref.size, e.trace.rows.jump.size,
      e.trace.rows.keccak.size] = (rowCounts x.prog t.memory R.steps).toList := by
  have hr := halt_rows h R
  have key : ∀ i < 6, fillRows (ProverAsm.Model.Witness.Tables.tables.getD i .set) (haltArgs x program y es t R.steps).trace =
      (rowCounts x.prog t.memory R.steps).toList.getD i 0 := fun i hi ↦ hr.fillRows_eq hi
  have hl : (rowCounts x.prog t.memory R.steps).toList.length = 6 := by simp
  generalize (rowCounts x.prog t.memory R.steps).toList = l at key hl
  match l, hl with
  | [a, b, c, d, e, f], _ =>
    have k0 := key 0 (by decide)
    have k1 := key 1 (by decide)
    have k2 := key 2 (by decide)
    have k3 := key 3 (by decide)
    have k4 := key 4 (by decide)
    have k5 := key 5 (by decide)
    exact congr (congrArg List.cons k0) (congr (congrArg List.cons k1) (congr (congrArg List.cons k2) (congr (congrArg List.cons k3)
      (congr (congrArg List.cons k4) (congr (congrArg List.cons k5) rfl)))))

theorem halt_witness_rows (h : Halts x program m y es t W) (R : ReplayFacts x.prog x.input t) :
    W.rows = (rowCounts x.prog t.memory R.steps).toList := by
  obtain ⟨steps, hsteps, hWrows, -⟩ := build_witness_rows h.witness
  obtain rfl : R.steps = steps := Option.some.inj (R.replay.symm.trans hsteps)
  rw [hWrows, ← rowCounts_toList]

theorem halt_layout (h : Halts x program m y es t W) (R : ReplayFacts x.prog x.input t) :
    buildLayout (bytecodeWords x.prog) t.logMemorySize ((rowsOf (powIndex t.logMemorySize) t.memory x.prog.logSize R.steps).tabs.toList.map (·.size)) =
        some W.layout ∧
      (haltArgs x program y es t R.steps).stackLayout = ProverAsm.Model.Witness.Columns.StackLayout.ofLayout W.layout := by
  obtain ⟨L, hL, hs, -⟩ := (halt_rows h R).layout rfl
  have h1 := buildLayout_of_witness h.witness
  rw [halt_witness_rows h R, rowCounts_toList] at h1
  obtain rfl : L = W.layout := Option.some.inj (hL.symm.trans h1)
  exact ⟨hL, hs⟩

/-- The fill at the layout's heights. -/
def haltFill (y : WalkState GPow) (W : LeanVM.Prover.Witness) : ProverAsm.Model.Shim.Program → Orch.Execution T → Nat → Nat → Array K :=
  fun p e ↦ buildFillOf p e ⟨y.2.2.toList⟩ W.layout.tableLogHeights

theorem halt_build (h : Halts x program m y es t W) (R : ReplayFacts x.prog x.input t) :
    BuildRunA buildRunOf (haltFill y W) program (serialExec program y es) ⟨y.2.2.toList⟩ x.prog t W := by
  have hr := halt_rows h R
  obtain ⟨hL, hs⟩ := halt_layout h R
  have htaus : (haltArgs x program y es t R.steps).layout.taus.toList = W.layout.tableLogHeights :=
    congrArg ProverAsm.Model.Witness.Columns.StackLayout.taus hs
  have hfill : (haltArgs x program y es t R.steps).fill = haltFill y W program (serialExec program y es) := by
    unfold BuildArgs.fill haltFill
    rw [htaus]
    rfl
  refine ⟨fun s hs' ↦ ?_, fun s hs' ↦ ?_⟩ <;> obtain rfl : R.steps = s := Option.some.inj (R.replay.symm.trans hs')
  · exact hr.agrees
  · rw [← hfill]; exact hr.fills hL hs

theorem halt_sizes (h : Halts x program m y es t W) (R : ReplayFacts x.prog x.input t) :
    program.decoded.prog.length.log2 = x.prog.logSize ∧ (serialExec (Block := ProverAsm.Model.Layout.Block) program y es).mem.len.log2 = t.logMemorySize := by
  refine ⟨by rw [(prog_size h.valid h.started).2.1, Nat.log2_two_pow], ?_⟩
  have h2 : (serialExec (Block := ProverAsm.Model.Layout.Block) program y es).mem.len = 2 ^ t.logMemorySize := (halt_rows h R).agrees.memLen
  rw [h2, Nat.log2_two_pow]

/-- `q_keccak`'s window against the column of `Blocks::place`, for a buffer that holds the later words. -/
theorem halt_column (h : Halts x program m y es t W) (R : ReplayFacts x.prog x.input t) {q : Array K} (hq : q = W.cols.getD qkeccak #[])
    (freshW : ProverAsm.Model.KeccakGkr.Witness.Buf) :
    q = writeCommittedCol (shape (W.rows.getD opKeccak 0)) y.2.2.toList (ProverAsm.Model.KeccakGkr.Witness.colBuf q) 0 freshW := by
  have hr := halt_rows h R
  generalize hn : W.rows.getD opKeccak 0 = n
  have hN : W.layout.tableLogHeights.getD opKeccak 0 = (shape n).nLog := by rw [witness_keccak_nLog h.witness, hn]
  have hcol := witness_qkeccak h.witness R
  rw [hN] at hcol
  obtain ⟨hP, hpk⟩ := ProverAsm.Model.KeccakGkr.Stage.packLog_spec n
  have hsh : ProverAsm.Model.KeccakGkr.Stage.toGkrShape (shape n) = ⟨(shape n).nLog, 12⟩ := rfl
  have hvs : (⟨(shape n).nLog, 12⟩ : ProverAsm.Model.KeccakGkr.Witness.Shape).Valid :=
    ⟨by show 9 ≤ (shape n).nLog; omega, by show 0 < 12; decide, by show 12 ∣ 24; decide⟩
  unfold writeCommittedCol
  rw [hsh]
  generalize (shape n).nLog = N at hcol hvs
  have hsz : q.size = 2 ^ (N + 6) := by rw [hq, hcol]; simp [qkeccakColumn]
  have hpos : 0 < 2 ^ N := Nat.two_pow_pos N
  have hsl : (⟨N, 12⟩ : ProverAsm.Model.KeccakGkr.Witness.Shape).slots = 50 := by
    unfold ProverAsm.Model.KeccakGkr.Witness.Shape.slots ProverAsm.Model.KeccakGkr.Witness.Shape.segments
    norm_num
  refine Array.ext (by rw [hsz]; simp) fun i h1 h2 ↦ ?_
  have hl0 : q[i] = q.getD i 0 := by simp [Array.getD_eq_getD_getElem?, h1]
  rw [Array.getElem_ofFn, hl0]
  by_cases hlt : i < 50 * 2 ^ N
  · have hx : i % 2 ^ N < 2 ^ N := Nat.mod_lt _ hpos
    have hk : i / 2 ^ N < 50 := (Nat.div_lt_iff_lt_mul hpos).2 hlt
    have hdm : i / 2 ^ N * 2 ^ N + i % 2 ^ N = i := by rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    have hA := ProverAsm.Model.Witness.Columns.stateSlotsAt_of_col y.2.2.toList.toArray (2 ^ N) 50 12
      (ProverAsm.Model.KeccakGkr.Witness.writeCommitted ⟨N, 12⟩ y.2.2.toList.toArray (ProverAsm.Model.KeccakGkr.Witness.colBuf q) 0 freshW) rfl rfl
      (fun hs hx ↦ ProverAsm.Model.KeccakGkr.Witness.writeCommitted_col hvs _ _ _ (hsl.symm ▸ hs) hx) hx hk
    have hb0 : y.2.2.toList.toArray = (haltArgs x program y es t R.steps).run.blocks := rfl
    have hBk := ProverAsm.Model.Witness.Columns.stateSlotsAt_eq _ N y.2.2.toList.toArray (by rw [hb0]; exact hr.agrees.blocksSize.trans hr.agrees.keccakRows)
      (fun x hx ↦ by rw [hb0]; exact hr.agrees.blocks x (by rw [hr.agrees.keccakRows]; exact hx)) hx hk
    rw [hdm] at hA hBk
    rw [hA, hBk, hq, hcol]
  · rw [writeCommitted_past hvs _ _ _ (by rw [hsl]; exact Nat.le_of_not_lt hlt)]
    rfl

/-- The run's facts for callees given by their fields. -/
theorem run_core (h : Halts x program m y es t W) (R : ReplayFacts x.prog x.input t) {C : Callees T} {chunk threads : Nat} (hchunk : 0 < chunk)
    {freshW : ProverAsm.Model.KeccakGkr.Witness.Buf} {w : Orch.Witness T}
    (hb : C.logBytecode program = program.decoded.prog.length.log2) (hm : C.logMemLen = fun m ↦ Nat.log2 m.len)
    (hr : C.rowCounts (serialExec program y es).trace = (rowCounts x.prog t.memory R.steps).toList) (hl : C.layoutOf = layoutOfA id) (hc : C.columns = columnsA)
    (hw : w = buildOf chunk program (serialExec program y es) (layoutOfRun C program (serialExec program y es)) ⟨y.2.2.toList⟩)
    (hwc : C.writeCommitted = fun sh lanes ↦ writeCommittedCol sh lanes (ProverAsm.Model.KeccakGkr.Witness.colBuf (qKeccakOf w)) 0 freshW) :
    LayoutFits C program (serialExec program y es) ∧ RunARest C leavesOf threads x.prog t W (serialExec program y es) w x.rho ∧
      KeccakBuildA C w ⟨y.2.2.toList⟩ W (W.rows.getD opKeccak 0) := by
  obtain ⟨e1, e2⟩ := halt_sizes h R
  obtain ⟨hL, hs⟩ := halt_layout h R
  have hB := halt_build h R
  have hW := h.witness
  have hR := halt_witness_rows h R
  have hrr := halt_rows h R
  have hlb : C.logBytecode program = x.prog.logSize := hb.trans e1
  have hlm : C.logMemLen (serialExec (Block := ProverAsm.Model.Layout.Block) program y es).mem = t.logMemorySize := by rw [hm]; exact e2
  have hrows : C.rowCounts (serialExec program y es).trace = W.rows := hr.trans hR.symm
  generalize serialExec (Block := ProverAsm.Model.Layout.Block) program y es = e at *
  have hbc := (ProverAsm.Model.Bus.Balance.witness_layout hW).2
  obtain ⟨-, -, -, hmu⟩ := layoutOfA_spec (T := T) id (buildLayout_of_witness hW)
  have hlay : layoutOfRun C program e = layoutOfA (T := T) id W.layout.logBytecode t.logMemorySize W.rows := by
    unfold layoutOfRun
    rw [hlb, hlm, hrows, hl, hbc]
  have htaus : (layoutOfRun C program e).taus = W.layout.tableLogHeights := by
    rw [hlay]
    exact congrArg ProverAsm.Model.Witness.Columns.StackLayout.taus (stackLayoutA_layoutOfA (T := T) id (buildLayout_of_witness hW))
  have hw1 := hw.trans (buildOf_eq C hm chunk program e _ _ _ htaus)
  obtain ⟨C1, hC1⟩ : ∃ C1 : Callees T, C1 = { C with build := buildA C.logMemLen chunk buildRunOf (haltFill y W) } := ⟨_, rfl⟩
  have b1 : C1.layoutOf = C.layoutOf := by rw [hC1]
  have b2 : C1.logBytecode = C.logBytecode := by rw [hC1]
  have b3 : C1.logMemLen = C.logMemLen := by rw [hC1]
  have b4 : C1.rowCounts = C.rowCounts := by rw [hC1]
  have b5 : C1.columns = C.columns := by rw [hC1]
  have b6 : C1.build = buildA C.logMemLen chunk buildRunOf (haltFill y W) := by rw [hC1]
  clear hC1
  obtain ⟨hcols, hstack, hq, hred⟩ := build_of C1 id (b1.trans hl) hchunk (b6.trans (by rw [b3])) (b5.trans hc) hW (by rw [b2]; exact hlb) (by rw [b3]; exact hlm)
    (by rw [b4]; exact hrows) hB
  have hb2 : C1.build program e (C1.layoutOf (C1.logBytecode program) (C1.logMemLen e.mem) (C1.rowCounts e.trace)) ⟨y.2.2.toList⟩ = w := by
    rw [b1, b2, b3, b4, b6]
    exact hw1.symm
  rw [hb2] at hcols hstack hq hred
  rw [b5] at hcols
  have hmu' : (layoutOfRun C program e).shape.mu = W.layout.stackLog := by rw [hlay]; exact hmu
  have hfits : LayoutFits C program e := by
    have hm : MuIsStackLog C program e x.prog t R.steps := by
      have hsmall : ∀ r ∈ ProverAsm.Model.End.countsOf R.steps, r ≤ 2 ^ 30 := fun r hr ↦ by
        simp only [ProverAsm.Model.End.countsOf, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Array.countP_le_size.trans R.size
      rw [R.rows] at hL
      obtain ⟨L2, hL2, hlog⟩ := ProverAsm.Model.End.buildLayout_some x.prog h.valid.1 hrr.memGe hrr.memLe hsmall
      obtain rfl : L2 = W.layout := Option.some.inj (hL2.symm.trans hL)
      exact hmu'.trans hlog
    exact (witness?_isSome_iff_fits h.valid.1 R hm).1 (by rw [hW]; rfl)
  have hle : W.layout.stackLog ≤ Whir.maxLogStack := hmu' ▸ hfits
  refine ⟨hfits, ⟨hlm, hrows, hcols, hstack, ladder_some (minLogStack_le hW) hle h.rate.1 h.rate.2, layoutAligned_of_witness hW, leavesSpec_of_witness hW,
    busFollowsSpec_of_witness hW, verifyBusBalance_forms_deg2 hW, tableFollowsSpec_of_witness hW, fun point descs B hB' ↦
    Whir.StackOpen.basisOf_projectSpec Whir.StackOpen.feedFinish_spec _ _ _ _ _ _ hB' _⟩, ⟨rfl, hred, ?_, hq⟩⟩
  show qKeccakOf w = C.writeCommitted (shape (W.rows.getD opKeccak 0)) y.2.2.toList
  rw [hwc]
  exact halt_column h R hq freshW

end

theorem runSupplied : RunSupplied := by
  intro v x program m y es t W h
  have R := ProverEnd.replayFactsOf h.executed
  exact run_core h R v.chunk_pos rfl rfl (halt_counts h R) rfl rfl ((haltWitness_eq v x program y es _).trans (witnessOfRun_eq v x program y es _)) rfl

/-- `start`'s program has the specification's stacked bytecode. -/
theorem start_stacked {x : Input} {program : ProverAsm.Model.Shim.Program} (hv : ValidInput x) (h : StartProgram x program) :
    shimStacked program = (bytecodeWords x.prog).toArray := by
  obtain ⟨A, pI, pH, pA, pNB, pNL, pS, pE, pV, o, henc, hmf, ⟨hI, hH, hA, hNB, hNL, hS, hE, hV⟩, q, hq, hs, hperm, rfl⟩ := h
  obtain ⟨p, hok, -, -, -, hb, -⟩ := ProverAsm.Model.Shim.start_okOr hv henc hmf hI hH hA hNB hNL hS hE hV
  have hpq : q = p := by
    unfold ProverAsm.Model.End.startRun at hq
    rcases hok o with ⟨o', h⟩ | h
    · rw [StateT.run'_eq] at hq
      simp only [StateT.run, h] at hq
      exact (Except.ok.inj hq).symm
    · rw [StateT.run'_eq] at hq
      simp only [StateT.run, h] at hq
      cases hq
  subst hpq
  exact hb

/-- Draft 4 from the other three. -/
theorem executedModelIsProver (h3 : RunSupplied) : ExecutedModelIsProver := by
  intro v x program m y es t W h
  obtain ⟨hf, hR, hB⟩ := h3 v x program m y es t W h
  unfold haltCallees at hf hR hB ⊢
  generalize ProverAsm.Model.KeccakGkr.Witness.colBuf (qKeccakOf (haltWitness v x program y es)) = c at hf hR hB ⊢
  rw [haltWitness_eq v x program y es c] at hR hB
  obtain ⟨hv, made, hser, hex, hW, hρ⟩ := h
  obtain ⟨hgood, henc, hwit, hmf, hctx, hexe⟩ := made.context hv
  have hnd : (program.decoded.witness.map (·.1)).Nodup := by rw [hwit]; exact hv.2.2.2.2
  obtain ⟨Cx, hC⟩ := ProverAsm.Model.Execute.ctxOf_ok ProverAsm.Model.Execute.gInj hgood henc program.decoded.witness
  obtain ⟨hP, hS, hmf'⟩ := ProverAsm.Model.Execute.planNew_rel ProverAsm.Model.Execute.gInj hgood henc hnd hC
  have hex' := hexe.trans (show Exec.execute x.prog x.input x.adv = .ok t from hex)
  have hstack : shimStacked program = (bytecodeWords x.prog).toArray := start_stacked hv made
  have hlogP : ProverAsm.Model.Shim.log2Strict program.decoded.prog.length = x.prog.logSize := by
    show program.decoded.prog.length.log2 = _
    rw [(prog_size hv made).2.1, Nat.log2_two_pow]
  let C0 := codeCallees (haltRun program y es) v.chunk v.threads v.nLanes v.chunkOf
  have hseg : SegExecutesAs C0 GPow (onePlan program) 1 program program.decoded.witness (x.input.word0, x.input.word1) :=
    ProverEnd.Beyond.segExecutesAs_of_serial hv made hser rfl
  have key := fun {M : Type → Type} [Monad M] (F : KeccakState → M KeccakState) ↦
    modelProve_eq_specProve_shim C0 (fun _ ↦ rfl) (modelsSupplied v (haltRun program y es) _) F hv.1 hC hP hS hmf' hnd hstack hlogP hseg hex' hW hρ
      (exec := serialExec program y es) rfl hf hR hB (ProverEnd.replayKeccaks_of_execute hex')
  obtain ⟨stats, hst⟩ := (key (M := Id) (fun s ↦ s)).1
  exact ⟨_, stats, hst, fun F ↦ (key F).2⟩

/-- Draft 4. -/
theorem executedModelIsProver_holds : ExecutedModelIsProver := executedModelIsProver runSupplied

end ProverFv.Drafts.C11Beyond

#print axioms ProverFv.Drafts.C11Beyond.runSupplied
#print axioms ProverFv.Drafts.C11Beyond.executedModelIsProver
#print axioms ProverFv.Drafts.C11Beyond.executedModelIsProver_holds
#print axioms ProverFv.Drafts.C11Beyond.segmentRunSupplied
#print axioms ProverFv.Drafts.C11Beyond.modelsSupplied
