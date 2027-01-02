module

public import ProverAsm.Witness.CallerProgram
public import ProverAsm.Witness.CallInput
public import ProverAsm.Model.End.Replay
public import ProverX64V3Clmul.Shim.SpelledOf
import ProverAsm.Model.End.WitnessFits
import ProverAsm.Model.Witness.Tables.Address
import Mathlib.Tactic.IntervalCases
import ProverAsm.Model.Execute.Decode
import ProverAsm.Model.Execute.GInj
import all Init.Data.Nat.Power2.Basic
import ProverAsm.Heavy

/-!
# A small valid input whose run has a step

`sInput`: two instructions, both `XOR`, a frame of three cells, and a public input of ones. The run has one step: it adds the two words of the public input into cell 2, and then it stands at the last instruction in `main`'s frame, where it halts.

- `valid_small`, `rate_small`: the input is valid, and so is its rate.
- `execution_small`: the specification's executor halts on it with the execution `sRun`: one step, and the `2 ^ 2` cells of memory `sVal`.
- `replay_small`: the replay of `sRun` has the one step `sStep`. `witness_small`: `sRun` has a witness, which is not evaluated.
- `sProgram`, `program_small`, `spelled_small`: its program as the C entry makes it.

`wInput` (`EntryLoaded.lean`) is the same with no step at all. These are values alone, with no memory of the machine and no thread.
-/

namespace ProverAsm.Witness.SmallInput

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverX64V3Clmul.Shim (ProgramOf Spelled)

@[expose] public section

/-- The program: two times `[2] = [0] + [1]`; the second is where it halts. -/
def sProg : LeanIsaProgram where
  logSize := 1
  logSize_le := by decide
  instructions _ := .xor (g ^ 0) (g ^ 1) (g ^ 2)

/-- **The input**: the program, a frame of three cells, no hint, no stream, a public input of ones, the rate `1/2`. -/
def sInput : ProverAsm.Statement.Input where
  prog := sProg
  adv := ⟨3, [], []⟩
  input := ⟨fun _ ↦ 1⟩
  rho := 1

/-- The cells of the memory after the run: the public input's two words and their sum. -/
def sVal : Nat → E
  | 0 => sInput.input.word0
  | 1 => sInput.input.word1
  | 2 => sInput.input.word0 + sInput.input.word1
  | _ => 0

/-- **The execution**: one step, four cells. -/
def sRun : Semantics.Execution sInput.prog := ⟨2, fun i ↦ sVal i.val, 1⟩

/-- The one step. -/
def sStep : Step := ⟨1, 1, 0, .xor (g ^ 0) (g ^ 1) (g ^ 2)⟩

/-- **The program of `sInput`** as the C entry makes it. -/
def sProgram : ProverAsm.Model.Shim.Program where
  decoded := ⟨[.xor 0 1 2, .xor 0 1 2], [], 3, [], (sInput.input.word0, sInput.input.word1)⟩
  stacked := ProverAsm.Model.Shim.stackBytecode [(ProverAsm.Model.Shim.encode (.xor 0 1 2)).getD [], (ProverAsm.Model.Shim.encode (.xor 0 1 2)).getD []]

end

public section

theorem decode_small (i : Fin (2 ^ sProg.logSize)) : Exec.decode (sProg.instructions i) = some (.xor 0 1 2) := by
  have h : ∀ n < 2 ^ 28, Exec.offOf (g ^ n) = some n := fun n hn ↦ ProverAsm.Model.Execute.offOf_pow ProverAsm.Model.Execute.gInj hn
  show Exec.decode (.xor (g ^ 0) (g ^ 1) (g ^ 2)) = _
  simp only [Exec.decode, h 0 (by decide), h 1 (by decide), h 2 (by decide)]
  rfl

/-- **The input is valid.** -/
theorem valid_small : ProverAsm.Statement.ValidInput sInput :=
  ⟨show 1 < 30 by decide, fun i ↦ by rw [show sInput.prog.instructions i = sProg.instructions i from rfl, decode_small i]; rfl,
    fun _ h ↦ absurd h List.not_mem_nil, List.nodup_nil, List.nodup_nil⟩

theorem rate_small : 1 ≤ sInput.rho ∧ sInput.rho ≤ 4 := ⟨Nat.le_refl 1, by decide⟩

theorem ctx_small : ∃ C, Exec.Ctx.of sInput.prog sInput.adv = .ok C ∧ C.ops = #[.xor 0 1 2, .xor 0 1 2] ∧ C.hints = #[[], []] := by
  have h : (List.finRange (2 ^ sInput.prog.logSize)).mapM (fun i ↦
      (Exec.decode (sInput.prog.instructions i)).elim (throw (i.val, Exec.Fault.badInstruction)) pure) =
      (.ok [.xor 0 1 2, .xor 0 1 2] : Except (Nat × Exec.Fault) (List Exec.Op)) := by
    have e : (fun i : Fin (2 ^ sInput.prog.logSize) ↦
        ((Exec.decode (sInput.prog.instructions i)).elim (throw (i.val, Exec.Fault.badInstruction)) pure :
          Except (Nat × Exec.Fault) Exec.Op)) = fun _ ↦ .ok (.xor 0 1 2) := funext fun i ↦ by
      rw [show sInput.prog.instructions i = sProg.instructions i from rfl, decode_small i]
      rfl
    rw [e]
    rfl
  unfold Exec.Ctx.of
  rw [h]
  exact ⟨_, rfl, rfl, rfl⟩

/-- The public input in the memory, and then the step's sum: three cells are used. -/
theorem mem_step (a b : E) : ∃ m m', ((Exec.Mem.mk #[] #[] #[] #[] 3).put 0 a).bind (·.put 1 b) = .ok m ∧ m.read 0 = .ok a ∧ m.read 1 = .ok b ∧ m.put 2 (a + b) = .ok m' ∧
    ((m'.ensure 0).ensure 1).used = 3 ∧ ((m'.ensure 0).ensure 1).peek 0 = a ∧ ((m'.ensure 0).ensure 1).peek 1 = b ∧ ((m'.ensure 0).ensure 1).peek 2 = a + b ∧ ((m'.ensure 0).ensure 1).peek 3 = 0 :=
  ⟨⟨#[.lit a, .lit b], #[], #[], #[], 3⟩, ⟨#[.lit a, .lit b, .lit (a + b), .free], #[], #[], #[], 3⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem image_eq {κ : Nat} (h : κ = 2) (f : MemoryImage κ) (hf : ∀ i : Fin (2 ^ κ), f i = sVal i.val) : (⟨κ, f⟩ : (κ : Nat) × MemoryImage κ) = ⟨2, fun i ↦ sVal i.val⟩ := by
  subst h
  exact congrArg _ (funext hf)

/-- The step from the start. -/
theorem step_step {C : Exec.Ctx} (ho : C.ops = #[.xor 0 1 2, .xor 0 1 2]) (hh : C.hints = #[[], []]) {m m' : Exec.Mem} {a b : E} (h0 : m.read 0 = .ok a) (h1 : m.read 1 = .ok b) (hp : m.put 2 (a + b) = .ok m')
    (dl : Exec.Dlog) (nf : Nat) (cu : Std.HashMap String Nat) :
    Exec.step C ⟨m, dl, 0, 0, nf, cu, 0⟩ = .ok ⟨(m'.ensure 0).ensure 1, dl, 1, 0, nf, cu, 1⟩ := by
  have c : ∀ n < 3, Exec.cellAt 0 n = .ok n := fun n hn ↦ by
    unfold Exec.cellAt
    rw [Nat.zero_add, ite_eq_left (show n < Exec.maxCells by unfold Exec.maxCells; omega)]
    rfl
  unfold Exec.step
  rw [ho, hh]
  show (Except.mapError _ (Exec.runOp C ⟨m, dl, 0, 0, nf, cu, 0⟩ (.xor 0 1 2))).bind _ = _
  unfold Exec.runOp Exec.St.withMem
  simp only [c 0 (by decide), c 1 (by decide), c 2 (by decide), h0, h1, hp, bind, Except.bind, pure, Except.pure, Except.mapError]

/-- **The executor halts on the input after one step**, with the execution `sRun`. -/
theorem execution_small : sInput.execution = .ok sRun := by
  obtain ⟨C, hC, ho, hh⟩ := ctx_small
  obtain ⟨m, m', hm, h0, h1, hp, hu, p0, p1, p2, p3⟩ := mem_step sInput.input.word0 sInput.input.word1
  unfold ProverAsm.Statement.Input.execution Exec.execute
  rw [hC]
  simp only [bind, Except.bind] at hm ⊢
  rw [ite_eq_right (show ¬ Exec.maxCells ≤ sInput.adv.mainFrame by decide)]
  simp only [pure, Except.pure]
  rw [show max sInput.adv.mainFrame 2 = 3 from rfl]
  simp only [hm, Except.mapError]
  obtain ⟨n, hn⟩ : ∃ n, Exec.maxSteps = n + 1 := ⟨Exec.maxSteps - 1, by decide⟩
  have hs : C.ops.size = 2 := by rw [ho]; rfl
  have hl : ∀ (d : Exec.Dlog) (nf : Nat), Exec.loop C Exec.maxSteps ⟨m, d, 0, 0, nf, ∅, 0⟩ = .ok ⟨(m'.ensure 0).ensure 1, d, 1, 0, nf, ∅, 1⟩ := fun d nf ↦ by
    rw [hn]
    unfold Exec.loop
    simp only [hs]
    rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    simp only [step_step ho hh h0 h1 hp, bind, Except.bind]
    exact CallInput.loop_end C n _ ⟨by rw [hs], rfl⟩
  rw [hl]
  have hi : ((m'.ensure 0).ensure 1).image = ⟨2, fun i ↦ sVal i.val⟩ := by
    have hk : Nat.log2 ((m'.ensure 0).ensure 1).used.nextPowerOfTwo = 2 := by rw [hu]; decide +kernel
    refine image_eq hk _ fun i ↦ ?_
    have h4 : i.val < 4 := Nat.lt_of_lt_of_eq i.isLt (congrArg (2 ^ ·) hk)
    show ((m'.ensure 0).ensure 1).peek i.val = _
    generalize i.val = j at h4
    interval_cases j
    · exact p0
    · exact p1
    · exact p2
    · exact p3
  show (match ((m'.ensure 0).ensure 1).image with | ⟨κ, img⟩ => (.ok ⟨κ, img, 1⟩ : Except (Nat × Exec.Fault) (Semantics.Execution sInput.prog))) = _
  rw [hi]
  rfl

/-! ## The witness -/

theorem pow_inj_small (κ : Nat) (hκ : κ ≤ 2) : ∀ t j, t < 2 ^ κ → j < 2 ^ κ → g ^ t = g ^ j → t = j := by
  have h : ∀ t < 4, ∀ j < 4, g ^ t = g ^ j → t = j := by decide +kernel
  intro t j ht hj
  have : 2 ^ κ ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) hκ
  exact h t (by omega) j (by omega)

/-- **The replay of the execution** has the one step. -/
def replay_small : ProverAsm.Model.End.ReplayFacts sInput.prog sInput.input sRun where
  steps := #[sStep]
  boundary := by
    have h : minLogMem ≤ sRun.logMemorySize ∧ sRun.logMemorySize ≤ maxLogMem := by decide
    unfold LeanVM.Extraction.boundaryOK
    rw [dite_eq_left h]
    exact Bool.and_eq_true_iff.2 ⟨decide_eq_true rfl, decide_eq_true rfl⟩
  replay := by
    have rd : ∀ k (hk : k < 4), readIn (LeanVM.Extraction.powIndex 2) sRun.memory (1 * g ^ k) = some (sVal k) := fun k hk ↦ by
      show (LeanVM.Extraction.gLogIn (LeanVM.Extraction.powIndex 2) 2 (1 * g ^ k)).map _ = _
      rw [one_mul, ProverAsm.Model.Witness.Tables.gLogIn_powIndex 2 k hk (pow_inj_small 2 (by decide))]
      rfl
    have code : LeanVM.Extraction.gLogIn (LeanVM.Extraction.powIndex 1) 1 1 = some ⟨0, by decide⟩ := by
      have := ProverAsm.Model.Witness.Tables.gLogIn_powIndex 1 0 (by decide) (pow_inj_small 1 (by decide))
      rwa [pow_zero] at this
    have h1 : Registers.initial ≠ Registers.final sInput.prog := by decide +kernel
    have h2 : Registers.next Registers.initial = Registers.final sInput.prog := by decide +kernel
    have ex : executeWith (readIn (LeanVM.Extraction.powIndex 2) sRun.memory) Registers.initial (.xor (g ^ 0) (g ^ 1) (g ^ 2)) = some (Registers.final sInput.prog) := by
      show ((readIn (LeanVM.Extraction.powIndex 2) sRun.memory (1 * g ^ 0)).bind fun vA ↦ (readIn (LeanVM.Extraction.powIndex 2) sRun.memory (1 * g ^ 1)).bind fun vB ↦
        (readIn (LeanVM.Extraction.powIndex 2) sRun.memory (1 * g ^ 2)).bind fun vC ↦ (guard (vC = vA + vB) : Option Unit).bind fun _ ↦ some (Registers.next Registers.initial)) = _
      rw [rd 0 (by decide), rd 1 (by decide), rd 2 (by decide), h2]
      show (guard (sVal 2 = sVal 0 + sVal 1) : Option Unit).bind (fun _ ↦ some (Registers.final sInput.prog)) = some (Registers.final sInput.prog)
      rw [show (guard (sVal 2 = sVal 0 + sVal 1) : Option Unit) = some () from ite_eq_left rfl]
      rfl
    have st : stepsFrom (LeanVM.Extraction.powIndex 2) (LeanVM.Extraction.powIndex 1) sInput.prog (Vector.ofFn sInput.prog.instructions) sRun.memory 1 Registers.initial #[] =
        some (#[sStep], Registers.final sInput.prog) := by
      unfold stepsFrom
      rw [ite_eq_right h1, show LeanVM.Extraction.gLogIn (LeanVM.Extraction.powIndex 1) sInput.prog.logSize Registers.initial.pc = some ⟨0, by decide⟩ from code]
      dsimp only
      have hc : (Vector.ofFn sInput.prog.instructions)[(⟨0, by decide⟩ : Fin (2 ^ sInput.prog.logSize))] = .xor (g ^ 0) (g ^ 1) (g ^ 2) := Vector.getElem_ofFn (f := sInput.prog.instructions) (i := 0) (by decide)
      rw [hc, ex]
      rfl
    unfold runSteps
    rw [show stepsFrom (LeanVM.Extraction.powIndex sRun.logMemorySize) (LeanVM.Extraction.powIndex sInput.prog.logSize) sInput.prog (Vector.ofFn sInput.prog.instructions) sRun.memory sRun.stepCount
      Registers.initial #[] = some (#[sStep], Registers.final sInput.prog) from st]
    exact ite_eq_left rfl
  size := by decide
  rows := rfl

/-- **The execution has a witness.** -/
theorem witness_small : ∃ W, witness? sInput.prog sInput.input sRun = some W :=
  Option.isSome_iff_exists.1 ((ProverAsm.Model.End.witness?_isSome_iff (show 1 < 30 by decide) replay_small.boundary replay_small.replay replay_small.size replay_small.rows).2 (by
    show (LeanVM.Protocol.Verifier.placementsOf (LeanVM.Protocol.Verifier.columnKappas 2 1 (ProverAsm.Model.End.heightsOf (ProverAsm.Model.End.countsOf #[sStep])))).2.1 ≤ 30
    rw [show ProverAsm.Model.End.heightsOf (ProverAsm.Model.End.countsOf #[sStep]) = [0, 0, 0, 0, 0, 9] by decide +kernel, ProverAsm.Model.End.placementsOf_stackLog, ProverAsm.Model.End.columnKappas_length,
      ProverAsm.Model.End.blockSum_eq]
    exact Nat.max_le.2 ⟨by decide, (ProverAsm.Model.End.log2Ceil_le_iff _ _).2 (by decide +kernel)⟩))

/-! ## The program is the input's -/

theorem program_small : ProgramOf sInput sProgram where
  prog := rfl
  fits := by
    intro o ho
    obtain rfl : o = .xor 0 1 2 := by simpa [sProgram] using ho
    exact ⟨by decide, by decide, by decide⟩
  hints := .refl _
  frame := rfl
  witness := rfl
  input := rfl
  stacked := rfl

theorem spelled_small : Spelled sInput :=
  ProverX64V3Clmul.Shim.spelled_of_program valid_small program_small (by decide) .nil (fun _ h ↦ absurd h List.not_mem_nil) (by constructor <;> decide) (by constructor <;> decide)

end

#guard_axioms valid_small
#guard_axioms execution_small
#guard_axioms replay_small
#guard_axioms witness_small
#guard_axioms spelled_small

end ProverAsm.Witness.SmallInput
