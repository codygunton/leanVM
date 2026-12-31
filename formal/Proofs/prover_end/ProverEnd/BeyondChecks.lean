module

public import ProverEnd.Complete
public import ProverAsm.Model.End.Shim
public import ProverAsm.Contract.Prove.FaultRun
public import ProverX64V3Clmul.Execute.ExecOnce.OnceTotal
import ProverEnd.Replay
import ProverX64V3Clmul.Execute.ExecOnce.SerialRunOf
import LeanVM.Prover.ExecuteSound
import LeanVM.Prover.ExecuteComplete
import LeanVM.Prover.Witness
import LeanVM.Protocol.Extraction.Run
import ProverAsm.Model.Execute.Arms

/-!
# Checks of four premises of the prover model's end theorems

- `not_modelsA_unit`: `ModelsA` is false for the block type `Unit`.
- `modelComputesProve_honest`: `ModelComputesProve` is true of the specification's own script, so alone it says nothing of the prover's model.
- `valid_not_executed`: a valid completeness choice that `Exec.execute` returns for no advice.
- `segExecutesAs_of_serial`, `segExecutesAs_of_fails`: `SegExecutesAs` with one thread, from the serial run.
-/

namespace ProverEnd.Beyond

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier
open ProverAsm.Model.Orch (Callees Types)
open ProverAsm.Model.OrchA (ModelsA blockBal)

public section

/-- **`ModelsA` is false for a block type with one value**: `toBal (blk b)` is then the same for each block `b`. -/
theorem not_modelsA_unit {T : Types} (hT : ∀ a b : T.Block, a = b) (C : Callees T) (blk : ProverAsm.Model.Layout.Block → T.Block)
    (toBal : T.Block → ProverAsm.Model.Bus.Balance.Block) (stacked : T.Program → Array K) (leaves : ProverAsm.Model.OrchA.Leaves)
    (mle : Array K → List E → E) (threads nLanes : Nat) (chunkOf : Nat → Nat) :
    ¬ ModelsA C blk toBal stacked leaves mle threads nLanes chunkOf := fun h ↦ by
  have h0 := h.blocks ⟨0, 0, []⟩
  have h1 := h.blocks ⟨1, 0, []⟩
  rw [hT (blk ⟨0, 0, []⟩) (blk ⟨1, 0, []⟩), h1] at h0
  exact absurd (congrArg (·.kappa) h0) Nat.one_ne_zero

open Classical in
/-- The specification's own script of a choice. -/
noncomputable def honest (c : CompletenessChoice) : Script Unit :=
  match witness? c.program c.input c.execution with
  | some W => honestScript W c.ρ (publicInputDigest c.input)
  | none => .ret ()

/-- **`ModelComputesProve` holds of the specification's own script.** -/
theorem modelComputesProve_honest : ModelComputesProve honest := by
  intro c hc m _ F
  obtain ⟨W, hW⟩ := Option.isSome_iff_exists.1 ((isSome_witness?_iff c.program c.input c.execution).2 ⟨hc.1, hc.2.1⟩)
  unfold Prover.prove runModel honest
  simp only [hW, hc.2.2, and_self, ↓reduceIte]

/-! ## A valid choice that the executor never returns -/

/-- The program of one instruction, which halts at once. -/
def haltProgram : LeanIsaProgram := ⟨0, Nat.zero_le _, fun _ ↦ .xor 1 1 1⟩

/-- The public input zero. -/
def zeroInput : PublicInput := ⟨fun _ ↦ 0⟩

/-- Four memory cells: the public input, then two cells with `1`, which no step writes. -/
def strayExecution : Execution haltProgram := ⟨2, fun i ↦ if i.val < 2 then 0 else 1, 0⟩

theorem strayChoice_valid : CompletenessChoice.Valid ⟨haltProgram, zeroInput, strayExecution, 1⟩ := by
  refine ⟨⟨(LeanVM.Protocol.Halting.boundaryOK_iff _ _).1 (by decide +kernel), ?_⟩, ?_, le_rfl, by decide⟩
  · show some Registers.initial = some (Registers.final haltProgram)
    simp [Registers.initial, Registers.final, LeanIsaProgram.pcFinal, haltProgram, addressOfIndex]
  · simp [Execution.committedSize, Execution.opcodeCount, opcodeCountInRun, strayExecution, haltProgram, log2Ceil]
    decide

/-- **No advice makes `Exec.execute` return it**: the executor's memory is zero where nothing wrote. -/
theorem strayExecution_not_executed (adv : Exec.Advice) : Exec.execute haltProgram zeroInput adv ≠ .ok strayExecution := by
  intro h
  simp only [Exec.execute, Exec.bind_ok] at h
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨hsize, -⟩ := Exec.ctx_of_spec hC
  split_ifs at h with hmf
  · simp at h
  simp only [Exec.bind_ok] at h
  obtain ⟨mem, hmem, s, hloop, h⟩ := h
  rw [Exec.mapError_ok, Exec.exbind_ok] at hmem
  obtain ⟨m1, hm1, hmem⟩ := hmem
  -- the memory agrees with the zero memory
  have hw0 : zeroInput.word0 = 0 := rfl
  have hw1 : zeroInput.word1 = 0 := rfl
  have hA0 : Exec.Agree ⟨#[], #[], #[], #[], max adv.mainFrame 2⟩ (fun _ ↦ 0) :=
    ⟨⟨⟨fun c k h ↦ by simp [Exec.Mem.cellOf] at h, fun c h ↦ by simp [Exec.Mem.cellOf] at h⟩,
      fun c v h ↦ by simp [Exec.Mem.get] at h, fun c d k h ↦ by simp [Exec.Mem.cellOf] at h,
      fun c k h ↦ by simp [Exec.Mem.cellOf] at h, rfl,
      show max adv.mainFrame 2 ≤ Exec.maxCells by unfold Exec.maxCells at hmf ⊢; omega⟩,
      fun p hp ↦ by simp at hp⟩
  obtain ⟨m1', e1, hA1, -⟩ := hA0.put (c := 0) hw0.symm (by unfold Exec.maxCells; norm_num)
  obtain rfl : m1 = m1' := Except.ok.inj (hm1.symm.trans e1)
  obtain ⟨m2', e2, hA2, -⟩ := hA1.put (c := 1) hw1.symm (by unfold Exec.maxCells; norm_num)
  obtain rfl : mem = m2' := Except.ok.inj (hmem.symm.trans e2)
  -- the loop halts at once
  have hz : C.ops.size - 1 = 0 := by rw [hsize]; rfl
  rw [Exec.loop.eq_def] at hloop
  simp only [hz, and_self, ↓reduceIte, Exec.pure_ok] at hloop
  subst hloop
  simp only [Exec.pure_ok] at h
  have key : ∀ i, mem.peek i = 0 := fun i ↦ by
    unfold Exec.Mem.peek
    rcases hg : mem.get i with _ | v
    · rfl
    · exact (hA2.get i v hg).symm
  have all : ∀ (e : Execution haltProgram), (⟨mem.image.1, mem.image.2, 0⟩ : Execution haltProgram) = e → ∀ i, e.memory i = 0 := by
    rintro _ rfl i
    exact key _
  have := all strayExecution h ⟨2, by decide⟩
  exact absurd this (by decide +kernel)

/-- **A valid completeness choice need not come from the executor**, for any advice: `ModelComputesProve` speaks of it, and a theorem on `Exec.execute`'s results does not. -/
theorem valid_not_executed : ∃ c : CompletenessChoice, c.Valid ∧ ∀ adv, Exec.execute c.program c.input adv ≠ .ok c.execution :=
  ⟨_, strayChoice_valid, strayExecution_not_executed⟩

end

end ProverEnd.Beyond

/-! ## The run with one thread -/

namespace ProverAsm.Model.Segments

section
variable {S E C A G : Type} {I : Interp S E}

/-- The walk to the program's end, with its number of steps. -/
private inductive WalkN (I : Interp S E) : Nat → S → Except E (Bool × S) → Prop
  | halt {s : S} : I.head s = .ok true → WalkN I 0 s (.ok (false, s))
  | fault {s : S} {e : E} : I.head s = .error e → WalkN I 0 s (.error e)
  | fail {s : S} {e : E} : I.head s = .ok false → I.step s = .error e → WalkN I 0 s (.error e)
  | next {n : Nat} {s t : S} {r : Except E (Bool × S)} : I.head s = .ok false → I.step s = .ok t → WalkN I n t r → WalkN I (n + 1) s r

private theorem walkN_of {s : S} {w : Except E (Bool × S)} (h : Walk I .never s w) : ∃ n, WalkN I n s w := by
  induction h with
  | halt h => exact ⟨0, .halt h⟩
  | fault h => exact ⟨0, .fault h⟩
  | stopped _ h => cases h
  | fail h _ h' => exact ⟨0, .fail h h'⟩
  | next h _ h' _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, .next h h' hn⟩

/-- A walk to a stop is a start of the walk to the end. -/
private theorem WalkN.cut {n : Nat} {s : S} {w : Except E (Bool × S)} (h : WalkN I n s w) (stop : Stop) :
    (∃ e, Walk I stop s (.error e) ∧ w = .error e) ∨ (∃ t, Walk I stop s (.ok (false, t)) ∧ w = .ok (false, t)) ∨
      ∃ t k, Walk I stop s (.ok (true, t)) ∧ k ≤ n ∧ WalkN I k t w ∧ reached I stop t = true ∧ (reached I stop s = false → k < n) := by
  induction h with
  | halt h => exact .inr (.inl ⟨_, .halt h, rfl⟩)
  | fault h => exact .inl ⟨_, .fault h, rfl⟩
  | @fail s e h h' =>
    cases hr : reached I stop s with
    | true => exact .inr (.inr ⟨s, 0, .stopped h hr, le_rfl, .fail h h', hr, fun h0 ↦ by cases h0⟩)
    | false => exact .inl ⟨_, .fail h hr h', rfl⟩
  | @next n s t r h h' hw ih =>
    cases hr : reached I stop s with
    | true => exact .inr (.inr ⟨s, n + 1, .stopped h hr, le_rfl, .next h h' hw, hr, fun h0 ↦ by cases h0⟩)
    | false =>
      rcases ih with ⟨e, h1, h2⟩ | ⟨u, h1, h2⟩ | ⟨u, k, h1, h2, h3, h4, -⟩
      · exact .inl ⟨e, .next h hr h' h1, h2⟩
      · exact .inr (.inl ⟨u, .next h hr h' h1, h2⟩)
      · exact .inr (.inr ⟨u, k, .next h hr h' h1, by omega, h3, h4, fun _ ↦ by omega⟩)

/-- What a pass without a dispatch leaves of the walk `w`. -/
private def Left (I : Interp S E) (k : Nat) (w : Except E (Bool × S)) : Outcome S E → Prop
  | .err e => w = .error e
  | .brk u => w = .ok (false, u)
  | .cont u => ∃ j < k, WalkN I j u w
  | .abort => False

private theorem qualifies_one {p : Prediction A} {n nf0 heap0 maxCells : Nat} : qualifies p n nf0 heap0 (segmentCount n 1) maxCells = false := by
  have h : segmentCount n 1 ≤ 1 := Nat.min_le_right _ _
  have h2 : Nat.ble 2 (segmentCount n 1) = false := by
    rw [Bool.eq_false_iff]
    intro h3
    have := Nat.le_of_ble_eq_true h3
    omega
  simp only [qualifies, h2, Bool.false_and]

/-- **One thread dispatches no segment.** -/
private theorem prep_one {D : Driver S E C A} {k : Nat} {t : S} {w : Except E (Bool × S)} (h : WalkN D.toInterp k t w)
    (hr : reached D.toInterp .first t = true) : ∃ o, prep D 1 t (.exit o) ∧ Left D.toInterp k w o := by
  unfold reached at hr
  simp only [Bool.and_eq_true] at hr
  obtain ⟨hh, hr⟩ := hr
  rcases hm : D.mark (D.pc t) with _ | st
  · rw [hm] at hr; cases hr
  rw [hm] at hr
  have h0 : (D.cursors t)[st]? = some 0 := by simpa using hr
  have hn : reached D.toInterp (.at (D.pc t) st 1) t = false := by
    unfold reached
    simp [h0]
  unfold prep
  simp only [hm]
  rcases h.cut (.at (D.pc t) st 1) with ⟨e, h1, h2⟩ | ⟨u, h1, h2⟩ | ⟨u, j, h1, -, h3, -, h4⟩
  · exact ⟨.err e, ⟨_, h1, rfl⟩, h2⟩
  · exact ⟨.brk u, ⟨_, h1, rfl⟩, h2⟩
  have hj := h4 hn
  by_cases hl : low < (D.startOf u).fp - D.fp t
  · exact ⟨.cont u, ⟨_, h1, by simp only [hl, ↓reduceIte]⟩, j, hj, h3⟩
  rcases h3.cut (.at (D.pc t) st 2) with ⟨e, g1, g2⟩ | ⟨v, g1, g2⟩ | ⟨v, i, g1, g2, g3, -⟩
  · exact ⟨.err e, ⟨_, h1, by simp only [hl, ↓reduceIte]; exact ⟨_, g1, rfl⟩⟩, g2⟩
  · exact ⟨.brk v, ⟨_, h1, by simp only [hl, ↓reduceIte]; exact ⟨_, g1, rfl⟩⟩, g2⟩
  refine ⟨.cont v, ⟨_, h1, ?_⟩, i, by omega, g3⟩
  simp only [hl, ↓reduceIte]
  refine ⟨_, g1, ?_⟩
  dsimp only
  split
  · rfl
  · rw [qualifies_one]
    rfl

/-- **`segments::run` with one thread is the serial walk.** -/
public theorem loops_one {D : Driver S E C A} {M : SegMachine S E A G} {s : S} {w : Except E (Bool × S)} (h : Walk D.toInterp .never s w) :
    Loops D M 1 s (w.map fun y ↦ some y.2) := by
  obtain ⟨n, hn⟩ := walkN_of h
  clear h
  induction n using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    rcases hn.cut .first with ⟨e, h1, rfl⟩ | ⟨u, h1, rfl⟩ | ⟨u, k, h1, h2, h3, h4, -⟩
    · exact .fault h1
    · exact .done h1
    obtain ⟨o, ho, hl⟩ := prep_one h3 h4
    have hb : body D M 1 u o := ⟨_, ho, rfl⟩
    match o, hl, hb with
    | .err e, hl, hb => obtain rfl : w = _ := hl; exact .err h1 hb
    | .brk v, hl, hb => obtain rfl : w = _ := hl; exact .brk h1 hb
    | .cont v, ⟨j, hj, hw⟩, hb => exact .cont h1 hb (ih j (by omega) hw)

end

end ProverAsm.Model.Segments

namespace ProverEnd.Beyond

open LeanVM.Parameters LeanVM.Prover
open ProverAsm.Contract.Prove ProverAsm.Model.End ProverAsm.Model.ExecOrch ProverAsm.Model.Segments
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (ExecError WalkState maxCells)
open ProverAsm.Model.Trace (Emit)
open ProverX64V3Clmul.Execute.ExecOnce (serialExec)

variable {x : Input} {program : ProverAsm.Model.Shim.Program} {m : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} {Block : Type}
  {C : Callees (EntryTypes RunTrace Block)}

private theorem once_names (hv : ValidInput x) (hsp : ProverX64V3Clmul.Shim.StartProgram x program) : ProverAsm.Model.Execute.givenTwice program.decoded.witness = false := by
  obtain ⟨-, -, hwit, -⟩ := hsp.context hv
  exact ProverAsm.Model.Execute.givenTwice_eq_false (by rw [hwit]; exact hv.2.2.2.2)

public section

/-- **`SegExecutesAs` from the serial run**, for one thread: callees that return the published run of the serial walk run the model with segments. -/
theorem segExecutesAs_of_serial (hv : ValidInput x) (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (h : SerialRun x program m y es)
    (hC : C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok (serialExec program y es), ⟨y.2.2.toList⟩)) :
    SegExecutesAs C GPow (onePlan program) 1 program program.decoded.witness (x.input.word0, x.input.word1) := by
  refine ⟨.ok (toExecution y), ⟨.ok (some (toExecution y)), ?_, rfl⟩, _, hC⟩
  unfold ExecuteOnceSeg
  simp only [Nat.not_le.2 h.frame, once_names hv hsp, h.start, Bool.false_eq_true, ↓reduceIte]
  exact ⟨_, loops_one (D := execDriver (onePlan program)) h.walk, rfl⟩

/-- **`SegExecutesAs` where the serial run fails**, for one thread. -/
theorem segExecutesAs_of_fails {e : ExecError} (hv : ValidInput x) (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (h : RunFails x program e)
    (hC : (C.executeWith program program.decoded.witness (x.input.word0, x.input.word1)).1 = .error e) :
    SegExecutesAs C GPow (onePlan program) 1 program program.decoded.witness (x.input.word0, x.input.word1) := by
  refine ⟨.error e, ⟨.error e, ?_, rfl⟩, hC⟩
  unfold ExecuteOnceSeg
  rcases h with ⟨m, h⟩ | ⟨h, rfl⟩
  · simp only [Nat.not_le.2 h.frame, once_names hv hsp, h.start, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, loops_one (D := execDriver (onePlan program)) h.walk, rfl⟩
  · simp only [h, ↓reduceIte]

end

end ProverEnd.Beyond

#guard_axioms ProverEnd.Beyond.not_modelsA_unit
#guard_axioms ProverEnd.Beyond.modelComputesProve_honest
#guard_axioms ProverEnd.Beyond.valid_not_executed
#guard_axioms ProverEnd.Beyond.segExecutesAs_of_serial
#guard_axioms ProverEnd.Beyond.segExecutesAs_of_fails
