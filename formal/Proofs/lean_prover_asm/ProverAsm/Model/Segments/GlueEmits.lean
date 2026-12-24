module

public import ProverAsm.Model.Segments.LoopsEmits
public import ProverAsm.Model.Segments.LoopsCounts
public import ProverAsm.Model.Segments.Glue

/-!
# `execute_once` with segments pushes the serial run's emits

`executeOnceSeg_emits`: where the statement's executor gives an execution, the run with segments
from the memory `execute_once` builds (`startMem`, `run0`) pushes the emits of the serial run from
it, `walkEmits` to `Stop::Never` (`loopsEmits_eq`), which are those `executeOnce_emits` matches
against the statement's steps. The rerun after a failed check is the serial walk itself.
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (WalkState Plan Run Mem GPowTable LawfulGPowTable ExecError
  StRelG MemRel PlanRel StreamRel maxCells walkEmits)

@[expose] public section

variable {T : Type} [GPowTable T] [LawfulGPowTable T] [SharedGPowTable T]
  [LawfulSharedGPowTable T]

omit [SharedGPowTable T] [LawfulSharedGPowTable T] in
/-- **`execute_once`'s start, tracked**: on a program of fewer than `2^30` instructions, from a plan
of its tabulated program, where `Exec.execute` gives an execution, the memory `execute_once`
builds and `run0` are related to a statement state whose run succeeds, with nothing past `used`
and serial counts and links. -/
theorem executeOnceSeg_start {prog : LeanIsaProgram} {pi : PublicInput} (hlog : prog.logSize < 30)
    {adv : Exec.Advice} {C : Exec.Ctx} (hC : Exec.Ctx.of prog adv = .ok C)
    {names : Array String} {plan : Plan} (hP : PlanRel names plan C)
    (hstr : StreamRel names C plan.streams ∅) (hmf : plan.mainFrame = adv.mainFrame)
    {e : LeanVM.Semantics.Execution prog} (hex : Exec.execute prog pi adv = .ok e)
    {m : Mem T} (hm : startMem T plan (pi.word0, pi.word1) = .ok m) :
    plan.prog.size ≤ 2 ^ 29 ∧ 0 < plan.prog.size ∧
      ∃ σ0, StRelG names C m (run0 plan) σ0 ∧ m.SerialOk ∧ (∃ σf, specRun C σ0 = .ok σf) ∧
        m.cnt = fun _ ↦ 0 := by
  have hs : plan.prog.size = 2 ^ prog.logSize := hP.size.trans (Execute.Ctx.of_size hC)
  have hsz : plan.prog.size ≤ 2 ^ 29 := by
    rw [hs]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hpos : 0 < plan.prog.size := by rw [hs]; exact Nat.two_pow_pos _
  have hm' : ¬ Exec.maxCells ≤ adv.mainFrame := by
    intro hm'
    unfold Exec.execute at hex
    simp only [hC, bind, Except.bind, hm', ↓reduceIte] at hex
    cases hex
  have hm2 : ¬ maxCells ≤ plan.mainFrame := hmf ▸ hm'
  have hN : max (plan.prog.size + 2) adv.mainFrame < Execute.maxIndex := by
    unfold Execute.maxIndex; unfold maxCells at hm2; omega
  have h0 := Execute.MemRel.init (GPowTable.new (max (plan.prog.size + 2) adv.mainFrame) : T)
    (n0 := max adv.mainFrame 2) (by omega)
  have hstart : startMem T plan (pi.word0, pi.word1) =
      ((((Mem.new (GPowTable.new (max (plan.prog.size + 2) adv.mainFrame) : T)).ensure
        (max adv.mainFrame 2 - 1)).put 0 pi.word0).mapError (⟨0, ·⟩)) >>=
        fun m ↦ (m.put 1 pi.word1).mapError (⟨0, ·⟩) := by
    rw [startMem, initMem, hmf]
  have hS := Execute.execute_bind (pi := pi) hC hm'
  set sp := ((Exec.Mem.put ⟨#[], #[], #[], #[], max adv.mainFrame 2⟩ 0 pi.word0).bind
    (·.put 1 pi.word1)).mapError (0, ·) with hsp
  have hE0 : ∀ e e', Execute.FaultMatch e e' → Execute.ExecErrMatch ⟨0, e⟩ (0, e') :=
    fun _ _ h ↦ Execute.execErrMatch_of h 0
  have hsim : Execute.SimW (fun _ ↦ False)
      (fun (rm : Mem T) sm ↦ MemRel rm sm ∧ LawfulGPowTable.Inv rm.g)
      (startMem T plan (pi.word0, pi.word1)) sp := by
    rw [hsp, Execute.mapError_bind, hstart]
    refine Execute.simG_bind'
      ((Execute.put_simE (Execute.memFacts T) h0).mapError hE0 fun _ h ↦ h) ?_
    rintro rm1 sm1 ⟨h1, hg1⟩
    refine ((Execute.put_simE (Execute.memFacts T) h1).mapError hE0 fun _ h ↦ h).mono
      (fun _ h ↦ h) ?_
    rintro rm2 sm2 ⟨h2, hg2⟩
    refine ⟨h2, ?_⟩
    rw [hg2, hg1, Execute.Mem.g_ensure]
    exact LawfulGPowTable.inv_new hN
  rcases hspe : sp with err | sm2
  · have hE : Exec.execute prog pi adv = .error err := by rw [hS, hspe]; rfl
    rw [hE] at hex; cases hex
  rw [hspe, hm] at hsim
  obtain ⟨rm2, hrm2, hrel2, hinv2⟩ := hsim
  cases hrm2
  have hdl : Execute.Dlog.Good (Exec.Dlog.empty.grow (max (C.ops.size + 2) adv.mainFrame)) :=
    Execute.Dlog.good_grow Execute.Dlog.good_empty
      (by have := hP.size; unfold maxCells at hm2; omega)
  set σ0 : Exec.St :=
    ⟨sm2, Exec.Dlog.empty.grow (max (C.ops.size + 2) adv.mainFrame), 0, 0, adv.mainFrame, ∅, 0⟩
  have hst : StRelG names C m (run0 plan) σ0 :=
    ⟨⟨hrel2, hdl, rfl, rfl, hmf, rfl, hstr, show 0 < maxCells from Nat.two_pow_pos 28,
      show adv.mainFrame ≤ maxCells by rw [← hmf]; omega⟩, hinv2⟩
  have hc2 : m.SerialOk := by
    rw [hstart] at hm
    rcases h1 : ((Mem.new (GPowTable.new (max (plan.prog.size + 2) adv.mainFrame) : T)).ensure
        (max adv.mainFrame 2 - 1)).put 0 pi.word0 with e | m1
    · rw [h1] at hm; cases hm
    · rw [h1] at hm
      change Except.mapError _ (m1.put 1 pi.word1) = Except.ok m at hm
      rcases h2 : m1.put 1 pi.word1 with e | m2
      · rw [h2] at hm; cases hm
      · rw [h2] at hm
        cases hm
        exact ((Mem.serialOk_new _).ensure _).put h1 |>.put h2
  have hrun : specRun C σ0 = Exec.loop C Exec.maxSteps σ0 := by
    show Exec.loop C (Execute.maxSteps - 0) σ0 = _
    rw [Nat.sub_zero, Execute.maxSteps_eq]
  have hE : Exec.execute prog pi adv = (specRun C σ0).bind fun s ↦
      let ⟨κ, img⟩ := s.mem.image
      pure ⟨κ, img, s.steps⟩ := by
    rw [hS, hspe, hrun]; rfl
  have hok : ∃ σf, specRun C σ0 = .ok σf := by
    rw [hE] at hex
    rcases hr : specRun C σ0 with err | σf
    · rw [hr] at hex; cases hex
    · exact ⟨σf, rfl⟩
  have hcnt : m.cnt = fun _ ↦ 0 := by
    rw [hstart] at hm
    rcases h1 : ((Mem.new (GPowTable.new (max (plan.prog.size + 2) adv.mainFrame) : T)).ensure
        (max adv.mainFrame 2 - 1)).put 0 pi.word0 with e | m1
    · rw [h1] at hm; cases hm
    · rw [h1] at hm
      change Except.mapError _ (m1.put 1 pi.word1) = Except.ok m at hm
      rcases h2 : m1.put 1 pi.word1 with e | m2
      · rw [h2] at hm; cases hm
      · rw [h2] at hm
        cases hm
        rw [Execute.Mem.cnt_put h2, Execute.Mem.cnt_put h1, Execute.Mem.cnt_ensure]
        rfl
  exact ⟨hsz, hpos, σ0, hst, hc2, hok, hcnt⟩

/-- **`execute_once` with segments pushes the serial run's emits.** On a program of fewer than
`2^30` instructions, from a plan of its tabulated program, where `Exec.execute` gives an execution:
the emits of a run with segments from the memory `execute_once` builds are the serial run's. -/
theorem executeOnceSeg_emits {prog : LeanIsaProgram} {pi : PublicInput} (hlog : prog.logSize < 30)
    {adv : Exec.Advice} {C : Exec.Ctx} (hC : Exec.Ctx.of prog adv = .ok C)
    {names : Array String} {plan : Plan} (hP : PlanRel names plan C)
    (hstr : StreamRel names C plan.streams ∅) (hmf : plan.mainFrame = adv.mainFrame)
    {e : LeanVM.Semantics.Execution prog} (hex : Exec.execute prog pi adv = .ok e)
    {m : Mem T} (hm : startMem T plan (pi.word0, pi.word1) = .ok m)
    {threads : Nat} {y : WalkState T} {es : List Trace.Emit}
    (h : LoopsEmits plan prog threads (m, run0 plan, #[]) y es) :
    es = walkEmits plan prog .never #[] m (run0 plan) := by
  obtain ⟨hsz, hpos, σ0, hst, hc2, hok, -⟩ := executeOnceSeg_start hlog hC hP hstr hmf hex hm
  exact loopsEmits_eq Execute.gInj (Execute.arms T) hP hsz hpos prog h hst hc2 hok (Nat.zero_le _)

/-- **`execute_once` with segments pushes the serial run's rows**, with their counts: as
`executeOnceSeg_emits`, the rows a run with segments leaves, after `finish`'s fixups and offsets
(`LoopsRows`), are `Trace.countRows` of the serial run's emits from zero counts, and the run's final
bytecode counts are the serial emits' (`Trace.esBc`). -/
theorem executeOnceSeg_rows {prog : LeanIsaProgram} {pi : PublicInput} (hlog : prog.logSize < 30)
    {adv : Exec.Advice} {C : Exec.Ctx} (hC : Exec.Ctx.of prog adv = .ok C)
    {names : Array String} {plan : Plan} (hP : PlanRel names plan C)
    (hstr : StreamRel names C plan.streams ∅) (hmf : plan.mainFrame = adv.mainFrame)
    {e : LeanVM.Semantics.Execution prog} (hex : Exec.execute prog pi adv = .ok e)
    {m : Mem T} (hm : startMem T plan (pi.word0, pi.word1) = .ok m)
    {threads : Nat} {y : WalkState T} {rows : List Trace.CountRow}
    (h : LoopsRows plan prog threads (m, run0 plan, #[]) y rows) :
    rows = Trace.countRows (walkEmits plan prog .never #[] m (run0 plan)) (fun _ ↦ 0)
      (fun _ ↦ 0) ∧
    y.2.1.bytecodeCount = Trace.esBc (walkEmits plan prog .never #[] m (run0 plan)) := by
  obtain ⟨hsz, hpos, σ0, hst, hc2, hok, hcnt⟩ := executeOnceSeg_start hlog hC hP hstr hmf hex hm
  obtain ⟨h1, h2, -⟩ :=
    loopsRows_eq Execute.gInj (Execute.arms T) hP hsz hpos prog h hst hc2 hok (Nat.zero_le _)
  refine ⟨by rw [h1, hcnt]; rfl, ?_⟩
  rw [h2]
  funext i
  exact Nat.zero_add _

/-- **The trace of a run with segments is `Trace.record`'s of the serial run**: as
`executeOnceSeg_rows`, where the serial emits' pcs lie below `2^logSize`, their cells below `2^κ`
and no count reaches `2^32`, the rows the run leaves pushed on empty rows (`pushRow`) are the rows
`Trace.record` makes of the serial emits from empty rows and zero counters of `2^logSize` and
`2^κ` entries (`OrchA.serialInit`), and its final bytecode counts are that record's. -/
theorem executeOnceSeg_record {prog : LeanIsaProgram} {pi : PublicInput}
    (hlog : prog.logSize < 30) {adv : Exec.Advice} {C : Exec.Ctx} (hC : Exec.Ctx.of prog adv = .ok C)
    {names : Array String} {plan : Plan} (hP : PlanRel names plan C)
    (hstr : StreamRel names C plan.streams ∅) (hmf : plan.mainFrame = adv.mainFrame)
    {e : LeanVM.Semantics.Execution prog} (hex : Exec.execute prog pi adv = .ok e)
    {m : Mem T} (hm : startMem T plan (pi.word0, pi.word1) = .ok m)
    {threads : Nat} {y : WalkState T} {rows : List Trace.CountRow}
    (h : LoopsRows plan prog threads (m, run0 plan, #[]) y rows) {logSize κ : Nat}
    (hpcs : ∀ e ∈ walkEmits plan prog .never #[] m (run0 plan), e.pc.toNat < 2 ^ logSize)
    (hcells : ∀ e ∈ walkEmits plan prog .never #[] m (run0 plan), ∀ c ∈ e.cells, c < 2 ^ κ)
    (hcnt : ∀ c, Trace.esCnt (walkEmits plan prog .never #[] m (run0 plan)) c < 2 ^ 32)
    (hbc : ∀ i, Trace.esBc (walkEmits plan prog .never #[] m (run0 plan)) i < 2 ^ 32) :
    (Trace.record (walkEmits plan prog .never #[] m (run0 plan))
        ⟨Trace.RowSet.new, Array.replicate (2 ^ logSize) 0, Array.replicate (2 ^ κ) 0⟩).rows =
      rows.foldl Trace.pushRow Trace.RowSet.new ∧
    (Trace.record (walkEmits plan prog .never #[] m (run0 plan))
        ⟨Trace.RowSet.new, Array.replicate (2 ^ logSize) 0,
          Array.replicate (2 ^ κ) 0⟩).bytecodeCount.size = 2 ^ logSize ∧
    ∀ i, ((Trace.record (walkEmits plan prog .never #[] m (run0 plan))
        ⟨Trace.RowSet.new, Array.replicate (2 ^ logSize) 0,
          Array.replicate (2 ^ κ) 0⟩).bytecodeCount.getD i 0).toNat = y.2.1.bytecodeCount i := by
  obtain ⟨h1, h2⟩ := executeOnceSeg_rows hlog hC hP hstr hmf hex hm h
  obtain ⟨r1, r2, r3⟩ := Trace.record_zero _ logSize κ hpcs hcells hcnt hbc
  exact ⟨by rw [r1, h1], r2, fun i ↦ by rw [r3 i, h2]⟩

end

end ProverAsm.Model.Segments
