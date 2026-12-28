module

public import ProverAsm.Contract.Prove.RunRows
public import ProverAsm.Contract.Prove.RunArgs
public import ProverAsm.Model.Segments.RunRecords
public import ProverAsm.Model.End.Replay
import ProverAsm.Heavy
import all Init.Data.Nat.Power2.Basic

/-!
# `RunRows` from the executor's run

`runRows_of_run`: a run of `execute_once` (`Model.Segments.RunSteps`, with segments or without them) of a program on which the statement's executor halts
gives the facts that the build asks of its arguments (`RunRows`), with one counter for each instruction, each below `counts`.

**Open.** `ReplayParts`: the loop of the statement's executor and the statement's replay take the same steps, on the final memory. It is on the specification
alone, and `lean_vm`'s soundness of the executor (`Exec.execute_sound`) has its parts, so its proof is `Proofs/prover_end`'s, as `ReplayFacts`' is.
-/

namespace ProverAsm.Contract.Prove

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Extraction LeanVM.Prover LeanVM.Protocol.Verifier
open ProverAsm.Contract.Layout
open ProverAsm.Model.End (ReplayFacts)
open ProverAsm.Model.Execute (GPowTable LawfulGPowTable Plan PlanRel StreamRel PartFacts loopParts Op Mem WalkState)
open ProverAsm.Model.Segments (SharedGPowTable LawfulSharedGPowTable RunSteps stepsTables runCounts toExecution startMem initMem run0)
open ProverAsm.Model.Trace (insAt gAt esCnt esBc)
open ProverAsm.Model.Witness.Columns (RunAgrees)
open ProverAsm.Model.Witness.Tables (Entry entriesOf keccakParts)

@[expose] public section

/-- **The steps of the statement's executor are the statement's replay's**: each part of its loop from the public input, against the step `steps` has at its
place, on the final memory of `t` (`PartFacts`). -/
def ReplayParts (prog : LeanIsaProgram) (pi : PublicInput) (adv : Exec.Advice) (t : Execution prog) (steps : Array Step) : Prop :=
  ∀ C sm parts, Exec.Ctx.of prog adv = .ok C →
    ((Exec.Mem.put ⟨#[], #[], #[], #[], max adv.mainFrame 2⟩ 0 pi.word0).bind (·.put 1 pi.word1)) = .ok sm →
    loopParts C Exec.maxSteps ⟨sm, Exec.Dlog.empty.grow (max (C.ops.size + 2) adv.mainFrame), 0, 0, adv.mainFrame, ∅, 0⟩ = .ok parts →
    List.Forall₂ (fun p st ↦ PartFacts prog C (powIndex t.logMemorySize) t.memory p.1 p.2 st) parts steps.toList

end

public section

/-- The memory's counts as the build's model reads them are the executor's, zero past the last page. -/
theorem imageOf_count (m : ProverAsm.Model.Execute.Memory) (i : Nat) :
    ((imageOf m).cell i).count = if i / ProverAsm.Model.Execute.page < m.pages then (m.cells i).count else 0 := by
  have hs : i >>> 16 = i / 2 ^ 16 := Nat.shiftRight_eq_div_pow i 16
  have ha : i &&& (2 ^ 16 - 1) = i % 2 ^ 16 := Nat.and_two_pow_sub_one_eq_mod i 16
  unfold ProverAsm.Model.Witness.Columns.Memory.cell ProverAsm.Model.Witness.Columns.Memory.page ProverAsm.Model.Witness.Columns.cellIn
  rw [show ProverAsm.Model.Witness.Columns.pageLog = 16 from rfl, hs, ha, show ProverAsm.Model.Execute.page = 2 ^ 16 from rfl]
  by_cases h : i / 2 ^ 16 < m.pages
  · simp only [imageOf, Array.getElem?_ofFn, h, ↓reduceDIte, ↓reduceIte, Array.getD_eq_getD_getElem?, Nat.mod_lt i (show 0 < 2 ^ 16 by decide),
      Option.getD_some]
    rw [Nat.div_add_mod]
  · simp only [imageOf, Array.getElem?_ofFn, h, ↓reduceDIte, ↓reduceIte]
    rfl

/-- The input state of a `KECCAK` row is its step's. -/
theorem inState_entry {κ : Nat} {img : MemoryImage κ} {memIdx : Std.HashMap UInt64 Nat} {es : Array Entry} {x : Nat} (hx : x < es.size)
    (hop : opTableIdx es[x].step.ins.opcode = 5) :
    inState (es.map (Entry.row memIdx img)) x = (keccakParts memIdx img es[x].step.fp es[x].step.ins).1 := by
  refine Vector.ext fun l hl ↦ ?_
  unfold inState
  rw [Vector.getElem_ofFn, ProverAsm.Model.Witness.Tables.cellAt_map, dite_eq_left hx]
  generalize es[x] = e at hop ⊢
  unfold Entry.row
  cases hc : e.step.ins with
  | keccak om otail ob8 ocap oout ox f =>
    rw [ProverAsm.Model.Witness.Tables.rowIn_keccak]
    generalize keccakParts memIdx img e.step.fp _ = P
    have hin : keccakIn = 18 := rfl
    rw [Array.getD_eq_getD_getElem?, hin]
    simp only [Array.append_assoc]
    rw [Array.getElem?_append_right (by simp), Array.getElem?_append_left (by simp; omega)]
    simp [laneK, Keccak.lane, hl]
  | _ => rw [hc] at hop; exact absurd hop (by simp [LeanIsaInstruction.opcode, opTableIdx])

section
variable {T : Type} [GPowTable T] [LawfulGPowTable T] [SharedGPowTable T] [LawfulSharedGPowTable T]

omit [LawfulGPowTable T] [SharedGPowTable T] [LawfulSharedGPowTable T] in
/-- The memory that `execute_once` starts from, in one pass. -/
theorem startMem_of {plan : Plan} {v0 v1 : E} {rm : Mem T} (h : ((initMem T plan).put 0 v0).bind (·.put 1 v1) = .ok rm) :
    startMem T plan (v0, v1) = .ok rm := by
  unfold startMem
  rcases h0 : (initMem T plan).put 0 v0 with e | m1
  · rw [h0] at h; cases h
  · rw [h0] at h
    have h1 : m1.put 1 v1 = .ok rm := h
    show Except.mapError _ (m1.put 1 v1) = _
    rw [h1]
    rfl

omit [LawfulGPowTable T] [SharedGPowTable T] [LawfulSharedGPowTable T] in
/-- **A walk's steps, and the cells that they read, are fewer than `2^32`.** -/
theorem walkEmits_small {plan : Plan} {prog : LeanIsaProgram} {m : Mem T} {es : List ProverAsm.Model.Trace.Emit}
    (hes : es = ProverAsm.Model.Execute.walkEmits plan prog .never #[] m (run0 plan)) : (es.map (·.cells.length)).sum < 2 ^ 32 ∧ es.length < 2 ^ 32 := by
  have hlenE := ProverAsm.Model.Execute.walkEmits_len plan prog .never #[] m (run0 plan) (Nat.zero_le _)
  rw [← hes] at hlenE
  obtain ⟨hle, h30⟩ := hlenE
  have h27 : es.length ≤ 2 ^ 27 := by
    have : ProverAsm.Model.Execute.maxSteps = 2 ^ 27 := by decide
    omega
  have hsum : (es.map (·.cells.length)).sum ≤ 30 * es.length := by
    have := List.sum_le_length_nsmul (es.map (·.cells.length)) 30 fun n hn ↦ by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hn
      exact h30 e he
    simpa [Nat.mul_comm] using this
  omega

/-- **No cell is read, and no instruction is run, `2^32` times** in a run of the executor. -/
theorem run_small {prog : LeanIsaProgram} {pi : PublicInput} {adv : Exec.Advice} (hlog : prog.logSize < 30) {C : Exec.Ctx}
    (hC : Exec.Ctx.of prog adv = .ok C) {names : Array String} {plan : Plan} (hP : PlanRel names plan C) (hstr : StreamRel names C plan.streams ∅)
    (hmf : plan.mainFrame = adv.mainFrame) {t : Execution prog} (hex : Exec.execute prog pi adv = .ok t) {threads : Nat} {segments : Bool}
    {y : WalkState T} {es : List ProverAsm.Model.Trace.Emit} (hrun : RunSteps T plan prog threads segments (pi.word0, pi.word1) y es) :
    (∀ c, esCnt es c < 2 ^ 32) ∧ es.length < 2 ^ 32 := by
  obtain ⟨⟨m, -, hes⟩, -⟩ := hrun.ends hlog hC hP hstr hmf hex
  obtain ⟨hR, hS⟩ := walkEmits_small hes
  exact ⟨fun c ↦ (ProverAsm.Model.Trace.esCnt_le es c).trans_lt hR, hS⟩

/-- **The steps of a run name instructions of the program and cells of the final memory.** -/
theorem cells_of_run {prog : LeanIsaProgram} {pi : PublicInput} {adv : Exec.Advice} (hlog : prog.logSize < 30) {C : Exec.Ctx}
    (hC : Exec.Ctx.of prog adv = .ok C) {names : Array String} {plan : Plan} (hP : PlanRel names plan C) (hstr : StreamRel names C plan.streams ∅)
    (hmf : plan.mainFrame = adv.mainFrame) {t : Execution prog} (hex : Exec.execute prog pi adv = .ok t) (R : ReplayFacts prog pi t)
    (hparts : ReplayParts prog pi adv t R.steps) {threads : Nat} {segments : Bool} {y : WalkState T} {es : List ProverAsm.Model.Trace.Emit}
    (hrun : RunSteps T plan prog threads segments (pi.word0, pi.word1) y es) :
    (∀ e ∈ es, e.pc.toNat < 2 ^ prog.logSize) ∧ ∀ e ∈ es, ∀ c ∈ e.cells, c < 2 ^ t.logMemorySize := by
  have hs : plan.prog.size = 2 ^ prog.logSize := hP.size.trans (ProverAsm.Model.Execute.Ctx.of_size hC)
  have hsz : plan.prog.size ≤ 2 ^ 29 := by
    rw [hs]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hpos : 0 < plan.prog.size := by rw [hs]; exact Nat.two_pow_pos _
  obtain ⟨⟨m, hm, hes⟩, -⟩ := hrun.ends hlog hC hP hstr hmf hex
  -- the steps
  obtain ⟨rm, sm, parts, h1, h2, h3, h4⟩ := ProverAsm.Model.Execute.executeOnce_emits (T := T) ProverAsm.Model.Execute.gInj
    (ProverAsm.Model.Execute.arms T) hC hP hstr hsz hpos hex
  obtain rfl : m = rm := by
    have := startMem_of (T := T) (plan := plan) (rm := rm) (v0 := pi.word0) (v1 := pi.word1) (by unfold initMem; rw [hmf]; exact h1)
    exact Except.ok.inj (hm.symm.trans this)
  have hM : List.Forall₂ (ProverAsm.Model.Trace.Matches (powIndex t.logMemorySize) t.memory prog (plan.prog.map Op.toTables)) R.steps.toList es := by
    rw [hes]
    unfold run0
    rw [hmf]
    exact h4 (hparts C sm parts hC h2 h3)
  have hcell : ∀ e ∈ es, ∀ c ∈ e.cells, c < 2 ^ t.logMemorySize := fun e he c hc ↦ by
    obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 he
    obtain ⟨hl, hg⟩ := List.forall₂_iff_get.1 hM
    have h1 := (hg n (by omega) hn).cells
    have h2 : some c ∈ (es.get ⟨n, hn⟩).cells.map some := List.mem_map_of_mem hc
    rw [← h1] at h2
    obtain ⟨k, -, hk⟩ := List.mem_map.1 h2
    obtain ⟨i, -, rfl⟩ := Option.map_eq_some_iff.1 hk
    exact i.isLt
  have hpcs : ∀ e ∈ es, e.pc.toNat < 2 ^ prog.logSize := fun e he ↦ by
    obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 he
    obtain ⟨hl, hg⟩ := List.forall₂_iff_get.1 hM
    exact (hg n (by omega) hn).pcLt
  exact ⟨hpcs, hcell⟩

/-- **The build's rows of a run of the executor.** -/
theorem runRows_of_run {prog : LeanIsaProgram} {pi : PublicInput} {adv : Exec.Advice} (hlog : prog.logSize < 30) {C : Exec.Ctx}
    (hC : Exec.Ctx.of prog adv = .ok C) {names : Array String} {plan : Plan} (hP : PlanRel names plan C) (hstr : StreamRel names C plan.streams ∅)
    (hmf : plan.mainFrame = adv.mainFrame) (hcode : ∀ i (h : i < 2 ^ prog.logSize) (h' : i < plan.prog.size), prog.instructions ⟨i, h⟩ = (plan.prog[i]).toIsa)
    {t : Execution prog} (hex : Exec.execute prog pi adv = .ok t) (R : ReplayFacts prog pi t) (hparts : ReplayParts prog pi adv t R.steps)
    {threads : Nat} {segments : Bool} {y : WalkState T} {es : List ProverAsm.Model.Trace.Emit}
    (hrun : RunSteps T plan prog threads segments (pi.word0, pi.word1) y es) {a : BuildArgs} (hmem : a.mem = imageOf (toExecution y).mem)
    (htr : a.trace = stepsTables es) (hbc : a.bytecodeCount = Array.ofFn fun i : Fin plan.prog.size ↦ y.2.1.bytecodeCount i)
    (hn : a.counts = runCounts plan.prog.size y) (hprog : a.prog = plan.prog.map Op.toTables) (hks : a.blocks = y.2.2) :
    RunRows prog t.memory R.steps a ∧ a.bytecodeCount.size = 2 ^ prog.logSize ∧ BytecodeCountsBelow a := by
  have hs : plan.prog.size = 2 ^ prog.logSize := hP.size.trans (ProverAsm.Model.Execute.Ctx.of_size hC)
  have hsz : plan.prog.size ≤ 2 ^ 29 := by
    rw [hs]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hpos : 0 < plan.prog.size := by rw [hs]; exact Nat.two_pow_pos _
  obtain ⟨⟨m, hm, hes⟩, hybc, hycnt, hL, hso, σ, hσ, hte⟩ := hrun.ends hlog hC hP hstr hmf hex
  have hins : ∀ i (h : i < plan.prog.size), insAt prog i = (plan.prog[i]).toIsa := fun i h ↦ by
    unfold insAt
    rw [dite_eq_left (hs ▸ h)]
    exact hcode i (hs ▸ h) h
  -- the final memory
  have hlen : (toExecution y).mem.len = 2 ^ t.logMemorySize := by
    rw [← hte]
    show y.1.used.nextPowerOfTwo = 2 ^ Nat.log2 σ.mem.used.nextPowerOfTwo
    obtain ⟨k, hk⟩ := Nat.isPowerOfTwo_nextPowerOfTwo σ.mem.used
    rw [hσ.1.mem.used, hk, Nat.log2_two_pow]
  have himg : ∀ i : Fin (2 ^ t.logMemorySize), t.memory i = σ.mem.peek i.val := by subst hte; exact fun _ ↦ rfl
  have hw : ∀ c (h : c < 2 ^ t.logMemorySize), (y.1.cells c).word = t.memory ⟨c, h⟩ := fun c h ↦ by
    rw [himg]; exact hσ.1.mem.word c
  have hcount : ∀ i, (a.mem.cell i).count = esCnt es i := fun i ↦ by
    rw [hmem, imageOf_count, ← hycnt]
    split
    · rfl
    · next h =>
      have hp := hσ.1.mem.pages
      have hu : y.1.used ≤ i := by
        have h' : (toExecution y).mem.pages ≤ i / ProverAsm.Model.Execute.page := Nat.le_of_not_lt h
        exact hp.trans ((Nat.mul_le_mul_right _ h').trans (Nat.div_mul_le_self _ _))
      show 0 = (y.1.cells i).count
      rw [hso.1 i hu]
      rfl
  -- the steps
  obtain ⟨rm, sm, parts, h1, h2, h3, h4⟩ := ProverAsm.Model.Execute.executeOnce_emits (T := T) ProverAsm.Model.Execute.gInj
    (ProverAsm.Model.Execute.arms T) hC hP hstr hsz hpos hex
  obtain rfl : m = rm := by
    have := startMem_of (T := T) (plan := plan) (rm := rm) (v0 := pi.word0) (v1 := pi.word1) (by unfold initMem; rw [hmf]; exact h1)
    exact Except.ok.inj (hm.symm.trans this)
  have hM : List.Forall₂ (ProverAsm.Model.Trace.Matches (powIndex t.logMemorySize) t.memory prog (plan.prog.map Op.toTables)) R.steps.toList es := by
    rw [hes]
    unfold run0
    rw [hmf]
    exact h4 (hparts C sm parts hC h2 h3)
  obtain ⟨hR, hS⟩ := walkEmits_small hes
  have hcell : ∀ e ∈ es, ∀ c ∈ e.cells, c < 2 ^ t.logMemorySize := fun e he c hc ↦ by
    obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 he
    obtain ⟨hl, hg⟩ := List.forall₂_iff_get.1 hM
    have h1 := (hg n (by omega) hn).cells
    have h2 : some c ∈ (es.get ⟨n, hn⟩).cells.map some := List.mem_map_of_mem hc
    rw [← h1] at h2
    obtain ⟨k, -, hk⟩ := List.mem_map.1 h2
    obtain ⟨i, -, rfl⟩ := Option.map_eq_some_iff.1 hk
    exact i.isLt
  have hpcs : ∀ e ∈ es, e.pc.toNat < 2 ^ prog.logSize := fun e he ↦ by
    obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 he
    obtain ⟨hl, hg⟩ := List.forall₂_iff_get.1 hM
    exact (hg n (by omega) hn).pcLt
  have hEc : ∀ c, esCnt es c < 2 ^ 32 := fun c ↦ (ProverAsm.Model.Trace.esCnt_le es c).trans_lt hR
  have hEb : ∀ i, esBc es i < 2 ^ 32 := fun i ↦ (List.countP_le_length).trans_lt hS
  -- the records
  obtain ⟨r1, -, -, -⟩ := ProverAsm.Model.Trace.record_entries (powIndex t.logMemorySize) t.memory prog (plan.prog.map Op.toTables) R.steps es hM hR hS
  obtain ⟨z1, z2, z3⟩ := ProverAsm.Model.Trace.record_zero es prog.logSize t.logMemorySize hpcs hcell hEc hEb
  have hz : ∀ n i, ((Array.replicate n (0 : UInt32)).getD i 0).toNat = 0 := fun n i ↦ by
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
    split <;> rfl
  obtain ⟨m1, m2⟩ := ProverAsm.Model.Trace.record_mem es ProverAsm.Model.Trace.RowSet.new (Array.replicate (2 ^ prog.logSize) 0)
    (Array.replicate (2 ^ t.logMemorySize) 0) (fun e he c hc ↦ by simpa using hcell e he c hc) fun c ↦ by rw [hz, Nat.zero_add]; exact hEc c
  obtain ⟨q1, -⟩ := ProverAsm.Model.Trace.rowsOf_eq (powIndex t.logMemorySize) t.memory prog (plan.prog.map Op.toTables) R.steps es hM hR hS
  generalize hrec : ProverAsm.Model.Trace.record es _ = s at r1 z1 z2 z3 m1 m2 q1
  have htr' : a.trace = s.rows.toTables := by rw [htr]; unfold stepsTables; rw [z1]
  have hbs : a.bytecodeCount.size = 2 ^ prog.logSize := by rw [hbc, Array.size_ofFn, hs]
  have hbg : ∀ i (h : i < a.bytecodeCount.size), a.bytecodeCount[i] = esBc es i := fun i h ↦ by
    simp only [hbc, Array.getElem_ofFn, ← hybc]
  have hbelow : BytecodeCountsBelow a := fun i h ↦ by
    rw [hbg i h, hn, ← hybc]
    have hi : i < plan.prog.size := by rw [hs, ← hbs]; exact h
    have hle : ∀ (l : List Nat) (b : Nat), b ≤ l.foldl max b ∧ ∀ v ∈ l, v ≤ l.foldl max b := by
      intro l
      induction l with
      | nil => simp
      | cons v l ih =>
        intro b
        obtain ⟨i1, i2⟩ := ih (max b v)
        refine ⟨(Nat.le_max_left _ _).trans i1, fun u hu ↦ ?_⟩
        rcases List.mem_cons.1 hu with rfl | hu
        · exact (Nat.le_max_right _ _).trans i1
        · exact i2 u hu
    have := (hle ((List.range plan.prog.size).map y.2.1.bytecodeCount) 0).2 _ (List.mem_map_of_mem (List.mem_range.2 hi))
    unfold runCounts
    omega
  -- the entries' `KECCAK` rows
  have hK := ProverAsm.Model.Segments.entries_steps (powIndex t.logMemorySize) t.memory prog.logSize R.steps (t := 5) (by decide)
  have hR5 : (rowsOf (powIndex t.logMemorySize) t.memory prog.logSize R.steps).tabs.getD 5 #[] =
      ((entriesOf (powIndex t.logMemorySize) t.memory prog.logSize R.steps).tabs.getD 5 #[]).map (Entry.row (powIndex t.logMemorySize) t.memory) := by
    rw [ProverAsm.Model.Witness.Tables.rowsOf_tabs]
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
    cases (entriesOf (powIndex t.logMemorySize) t.memory prog.logSize R.steps).tabs[5]? <;> simp
  have hop5 := ProverAsm.Model.Witness.Tables.entriesOf_opcode (powIndex t.logMemorySize) t.memory prog.logSize R.steps 5
  have hlanes : a.blocks.toList = (((entriesOf (powIndex t.logMemorySize) t.memory prog.logSize R.steps).tabs.getD 5 #[]).toList).map fun e ↦
      (keccakParts (powIndex t.logMemorySize) t.memory e.step.fp e.step.ins).1 := by
    rw [hks, hL.eq, ProverAsm.Model.Segments.lanes_steps (memIdx := powIndex t.logMemorySize) (img := t.memory) hw hs hins hM fun e he mo tail b8 cap out x flags hp ↦
      (hL.read e he mo tail b8 cap out x flags hp).imp_right fun h c hc ↦ (h c hc).2, ← hK, List.map_map]
    rfl
  have hkr : a.trace.keccak.size = ((entriesOf (powIndex t.logMemorySize) t.memory prog.logSize R.steps).tabs.getD 5 #[]).size := by
    rw [htr']
    obtain ⟨-, -, -, -, -, h5⟩ := r1
    have := h5.length_eq
    simpa [ProverAsm.Model.Trace.RowSet.toTables] using this
  generalize hE5 : (entriesOf (powIndex t.logMemorySize) t.memory prog.logSize R.steps).tabs.getD 5 #[] = E5 at hR5 hop5 hlanes hkr
  have hbsz : a.blocks.size = E5.size := by
    have := congrArg List.length hlanes
    simpa using this
  have hbnd := R.boundary
  unfold boundaryOK at hbnd
  split at hbnd
  case isFalse => cases hbnd
  rename_i hκ
  refine ⟨{
    logSize := hlog
    memGe := hκ.1
    memLe := hκ.2
    stepsLe := R.size
    size := by rw [hprog, Array.size_map, hs]
    code := fun n h ↦ ?_
    trace := ⟨s.rows, htr', by rw [hprog]; exact r1⟩
    agrees := {
      memLen := by show a.mem.len = _; rw [hmem]; exact hlen
      memWord := fun i ↦ ?_
      memCount := fun i hi ↦ ⟨?_, ?_⟩
      bcCount := fun i hi ↦ ?_
      keccakRows := by show a.trace.keccak.size = _; rw [hkr, hR5, Array.size_map]
      blocksSize := by show a.blocks.size = a.trace.keccak.size; rw [hbsz, hkr]
      blocks := fun x hx ↦ ?_ } }, hbs, hbelow⟩
  · have h' : n < plan.prog.size := by rw [hs]; exact h
    rw [hprog, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem h', Option.map_some, Option.getD_some,
      ProverAsm.Model.Execute.toTables_toIns, hins n h']
  · show (a.mem.cell i.val).word = _
    rw [hmem, imageOf_word, himg]
    exact hσ.1.mem.image_word i.val
  · show (a.mem.cell i).count < max (max _ _) a.counts
    rw [hcount, hn, ← hycnt]
    have := hso.2.1 i
    unfold runCounts
    exact lt_of_lt_of_le (Nat.lt_succ_of_le (this.trans (Nat.le_max_left _ _))) (Nat.le_max_right _ _)
  · show g ^ (a.mem.cell i).count = _
    have hi' : i < s.memCount.size := by rw [m1]; simpa using hi
    have h1 := m2 i
    rw [hz, Nat.zero_add] at h1
    rw [hcount, q1, ← h1]
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem hi', Option.map_some, Option.getD_some]
    rfl
  · rw [q1] at hi ⊢
    have hi1 : i < s.bytecodeCount.size := by simpa using hi
    have hi2 : i < a.bytecodeCount.size := by rw [hbs, ← z2]; exact hi1
    have e1 : a.run.bytecodeCount.getD i 0 = esBc es i := by
      show a.bytecodeCount.getD i 0 = _
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi2, Option.getD_some, hbg i hi2]
    refine ⟨?_, ?_⟩
    · rw [e1, ← hbg i hi2]
      exact lt_of_lt_of_le (hbelow i hi2) (Nat.le_max_right _ _)
    · rw [e1, ← z3 i]
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem hi1, Option.map_some, Option.getD_some]
      rfl
  · have hx' : x < E5.size := by rw [← hkr]; exact hx
    rw [hR5, inState_entry hx' (hop5 _ (Array.getElem_mem hx'))]
    show a.blocks.getD x zeroState = _
    have := congrArg (fun l : List KeccakState ↦ l[x]?) hlanes
    simp only [List.getElem?_map, Array.getElem?_toList, Array.getElem?_eq_getElem hx', Option.map_some] at this
    rw [Array.getD_eq_getD_getElem?, this, Option.getD_some]

end

end

#guard_axioms runRows_of_run

end ProverAsm.Contract.Prove
