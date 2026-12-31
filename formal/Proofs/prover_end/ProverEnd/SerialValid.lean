module

public import ProverAsm.Contract.Prove.ReplayRowsOf
public import ProverEnd.SerialStep
public import ProverAsm.Model.Segments.Stale.Runs
public import Security.LeanVmSoundness
import ProverAsm.Model.Shim.AdviceCtx
import ProverAsm.Model.Execute.Arms
import LeanVM.Prover.ExecuteSound
import LeanVM.Semantics.Lemmas
import ProverAsm.Heavy

/-!
# A halting serial run gives a valid execution

**`serial_valid`**: where the serial walk of `execute_once` halts, with unwritten reads (status 17) or without them, the program has a valid execution on the public input, with the walk's number of steps. At each state that the walk passes, the execution has the same `pc` and `fp` after the same number of steps.

The statement's executor stops at a read of an unwritten cell. `execute_once` reads `0` there and writes it, so a later store of another word faults, and the last memory has one word for all accesses.

Premises: a valid input (`ValidInput`: the program's size and instructions, the hints' places and shapes, the streams' names), and a program that `start` returns for it (`StartProgram`: so the main frame and the length of each of the input's areas are below `2^32`). Nothing more is asked of the guest.

This is about the model of the walk (`SerialRun`), not about machine code. Nothing is said of a walk that faults or does not halt, nor of a run with segments. The theorem does not say that the execution's memory is the walk's last one.
-/

namespace ProverEnd

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Prove
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (WalkState gInj maxIndex)
open ProverAsm.Model.Segments (Reaches execInterp startMem run0)
open ProverAsm.Model.Segments.Stale (Good Wr Grows)
open ProverAsm.Model.Trace (Emit)

variable {x : Input} {program : ProverAsm.Model.Shim.Program} {m : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit}

/-- The start holds the public input. -/
private theorem start_holds {plan : ProverAsm.Model.Execute.Plan} {v0 v1 : E} (h : startMem GPow plan (v0, v1) = .ok m) : (Wr m 0 ∧ (m.cells 0).word = v0) ∧ Wr m 1 ∧ (m.cells 1).word = v1 := by
  unfold startMem at h
  rcases h0 : (ProverAsm.Model.Segments.initMem GPow plan).put 0 v0 with e | m1
  · rw [h0] at h; cases h
  rw [h0] at h
  change Except.mapError _ (m1.put 1 v1) = _ at h
  have h1 : m1.put 1 v1 = .ok m := ProverAsm.Model.Execute.mapError_eq_ok h
  have g0 : Good (ProverAsm.Model.Segments.initMem GPow plan) := (ProverAsm.Model.Segments.Stale.good_new _).ensure _
  have g1 := g0.put h0
  have p0 := (ProverAsm.Model.Segments.Stale.put_spec g0.within trivial h0).1
  have k0 := ProverAsm.Model.Segments.Stale.put_wr g1.within trivial h1 p0.1
  exact ⟨⟨k0.1, by rw [k0.2]; exact p0.2⟩, (ProverAsm.Model.Segments.Stale.put_spec g1.within trivial h1).1⟩

public section

/-- **The plan's instructions are the program's.** -/
theorem plan_match (hv : ValidInput x) (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (i : Nat) (hi : i < 2 ^ x.prog.logSize) :
    OpMatch (x.prog.instructions ⟨i, hi⟩) (onePlan program).prog[i]! := by
  obtain ⟨hgood, henc, hwit, -⟩ := hsp.context hv
  have hnd : (program.decoded.witness.map (·.1)).Nodup := by rw [hwit]; exact hv.2.2.2.2
  obtain ⟨C, hC⟩ := ProverAsm.Model.Execute.ctxOf_ok gInj hgood henc program.decoded.witness
  obtain ⟨hP, -⟩ := ProverAsm.Model.Execute.planNew_rel gInj hgood henc hnd hC
  obtain ⟨hsize, hdec⟩ := Exec.ctx_of_spec hC
  have h1 : i < C.ops.size := by rw [hsize]; exact hi
  have h2 : i < (onePlan program).prog.size := by rw [hP.size]; exact h1
  rw [getElem!_pos (onePlan program).prog i h2]
  exact ⟨_, hP.ops i h2, hdec i hi h1⟩

/-- **A halting serial run gives a valid execution**, with an unwritten read or not, with its number of steps and, at each state on the way, its `pc` and `fp`. -/
theorem serial_valid (hv : ValidInput x) (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (h : SerialRun x program m y es) :
    ∃ t : Execution x.prog, ValidExecution x.prog x.input t ∧ t.stepCount = y.2.1.steps ∧
      ∀ s, Reaches (execInterp (onePlan program)) (m, run0 (onePlan program), #[]) s → s.2.1.steps ≤ y.2.1.steps ∧ s.2.1.pc < 2 ^ x.prog.logSize ∧
        run x.prog t.memory s.2.1.steps ⟨addressOfIndex 0, 1⟩ = some ⟨addressOfIndex s.2.1.pc, addressOfIndex s.2.1.fp⟩ := by
  obtain ⟨e1, e2, h1⟩ := prog_size hv hsp
  have hsize : (onePlan program).prog.size = 2 ^ x.prog.logSize := e1.trans e2
  have hsz : (onePlan program).prog.size + 1 < maxIndex := by unfold maxIndex; omega
  obtain ⟨hG, hI, hR⟩ := ProverAsm.Model.Segments.Stale.start_good h1 h.frame h.start
  have hop := plan_match hv hsp
  have hy := ProverAsm.Model.Segments.walk_reaches h.walk
  have gy : Good y.1 := ProverAsm.Model.Segments.Stale.reaches_good hy hG
  obtain ⟨⟨w0, v0⟩, w1, v1⟩ := start_holds h.start
  obtain ⟨ly, -⟩ := reaches_run hsz hsize hop hy hG hI hR
  have hu2 : 2 ≤ y.1.used := by
    by_contra hn
    have h2 := (ly.keeps 1 w1).1
    rw [gy.ok.1 1 (by omega)] at h2
    cases h2
  have hu : y.1.used ≤ Exec.maxCells := (ProverAsm.Model.Segments.walk_end_bounds x.prog h1 h.frame h.start h.walk).1
  obtain ⟨-, hcov, hκ1, hκ28⟩ := Exec.image_log hu2 hu
  -- the last memory as an image
  let img : MemoryImage (Nat.log2 y.1.used.nextPowerOfTwo) := fun i ↦ (y.1.cells i).word
  have hF : Final y.1 img.read := ⟨gy, fun c hc ↦ MemoryImage.read_gpow (by omega) img ⟨c, lt_of_lt_of_le hc hcov⟩⟩
  have hinit : (⟨addressOfIndex 0, 1⟩ : Registers K) = ⟨g ^ 0, g ^ 0⟩ := by rw [show addressOfIndex 0 = g ^ 0 from rfl, pow_zero]
  have key : ∀ s, Reaches (execInterp (onePlan program)) (m, run0 (onePlan program), #[]) s → Reaches (execInterp (onePlan program)) s y →
      s.2.1.steps ≤ y.2.1.steps ∧ run x.prog img s.2.1.steps ⟨addressOfIndex 0, 1⟩ = some ⟨addressOfIndex s.2.1.pc, addressOfIndex s.2.1.fp⟩ := fun s hs hsy ↦ by
    obtain ⟨-, k, hk, hrun⟩ := reaches_run hsz hsize hop hs hG hI hR
    obtain ⟨h4, h5⟩ := ProverAsm.Model.Segments.Stale.reaches_table hsz hs hI hR
    obtain ⟨ls, k', hk', -⟩ := reaches_run hsz hsize hop hsy (ProverAsm.Model.Segments.Stale.reaches_good hs hG) h4 h5
    have hk : s.2.1.steps = 0 + k := hk
    rw [Nat.zero_add] at hk
    refine ⟨by omega, ?_⟩
    rw [hinit, hk]
    exact hrun y.1 img hF ls
  have hend := head_halt (ProverAsm.Model.Segments.Stale.WalkRows.halts h.walk h.rows).2
  have hlast := (key y hy (.refl y)).2
  have hfinal : run x.prog img y.2.1.steps ⟨addressOfIndex 0, 1⟩ = some (Registers.final x.prog) := by
    rw [hlast, hend.1, hend.2, hsize, show addressOfIndex 0 = g ^ 0 from rfl, pow_zero]
    rfl
  have hstates : ∀ s, Reaches (execInterp (onePlan program)) (m, run0 (onePlan program), #[]) s → s.2.1.steps ≤ y.2.1.steps ∧ s.2.1.pc < 2 ^ x.prog.logSize ∧
      run x.prog img s.2.1.steps ⟨addressOfIndex 0, 1⟩ = some ⟨addressOfIndex s.2.1.pc, addressOfIndex s.2.1.fp⟩ := fun s hs ↦ by
    have hsy : Reaches (execInterp (onePlan program)) s y := ProverAsm.Model.Segments.walk_reaches (ProverAsm.Model.Segments.Stale.Reaches.never hs h.walk)
    have hpos : 0 < (onePlan program).prog.size := by rw [hsize]; exact Nat.two_pow_pos _
    have hpc := reaches_pc hpos hsy (by rw [hend.1]; omega)
    rw [hsize] at hpc
    exact ⟨(key s hs hsy).1, hpc, (key s hs hsy).2⟩
  have h0 : img.read (addressOfIndex 0) = some x.input.word0 := (hF.get ly w0).trans (congrArg some v0)
  have h1 : img.read (addressOfIndex 1) = some x.input.word1 := (hF.get ly w1).trans (congrArg some v1)
  exact ⟨⟨_, img, y.2.1.steps⟩, ⟨⟨hκ1, le_trans hκ28 (by decide), h0, h1⟩, hfinal⟩, rfl, hstates⟩

end

end ProverEnd

#guard_axioms ProverEnd.plan_match
#guard_axioms ProverEnd.serial_valid
