module

public import Security.LeanVmCompleteness
public import LeanVM.Prover.ExecuteSound
public import LeanVM.Prover.ExecuteMem
import LeanVM.Semantics.Lemmas

/-!
# A valid execution that no advice produces (regression)

`ValidExecution` is a relation on executions: the public input in cells `0` and `1`, and the run
reaching the final state in `stepCount` steps. It does not constrain a cell no step reads.
`Exec.execute` is a function of the advice, and its memory image is zero on every cell it never
writes (`Mem.image`, `Mem.peek`). So an execution can be valid without being one that
`Exec.execute` returns for any advice. This is a difference between the two notions of execution,
not a failure of the machine or of the prover. It is why the machine's completeness bridge
(`ProverEnd/Machine.lean`) starts from the execution `Exec.execute` gives an input and does not
assume an inverse of `Exec.execute` on arbitrary completeness choices.

* `onePc`: the program of one slot (`logSize = 0`), where the initial state is the final one;
* `padded input`: memory of `2^2` cells, the public input in cells `0` and `1`, `1` in cell `2`, no
  step;
* `validExecution_padded`, `valid_padded`: it is a valid execution, and a valid completeness choice
  at every rate in `1..=4`;
* `cell2_of_execute`: every execution `Exec.execute` gives `onePc` with a cell `2` has `0` there;
* `execute_ne_padded`: no advice gives `padded input`: a result with `κ ≠ 2` differs in its size,
  one with `κ = 2` holds `0 ≠ 1` in cell `2`.
-/

namespace ProverEnd.NoInverse

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover

@[expose] public section

/-- The program of one slot: `logSize = 0`, its one instruction `SET fp[0] = 0`. -/
def onePc : LeanIsaProgram :=
  ⟨0, Nat.zero_le _, fun _ ↦ .setConstant (addressOfIndex 0) 0⟩

/-- Four cells: the public input's words in cells `0` and `1`, `1` in cell `2`, `0` in cell `3`. -/
def paddedMemory (input : PublicInput) : MemoryImage 2 := fun i ↦
  if i.val = 0 then input.word0 else if i.val = 1 then input.word1 else if i.val = 2 then 1 else 0

/-- The execution of `onePc` with memory `paddedMemory input` and no step. -/
def padded (input : PublicInput) : Execution onePc :=
  ⟨2, paddedMemory input, 0⟩

/-- **`padded input` is a valid execution** of `onePc`: its memory holds the public input, and at
`logSize = 0` the initial state is the final one, reached in zero steps. -/
theorem validExecution_padded (input : PublicInput) :
    ValidExecution onePc input (padded input) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · show minLogMem ≤ 2
    decide
  · show 2 ≤ maxLogMem
    decide
  · exact MemoryImage.read_gpow (κ := 2) (by decide) (paddedMemory input) ⟨0, by decide⟩
  · exact MemoryImage.read_gpow (κ := 2) (by decide) (paddedMemory input) ⟨1, by decide⟩
  · show some Registers.initial = some (Registers.final onePc)
    simp [Registers.initial, Registers.final, LeanIsaProgram.pcFinal, onePc]

/-- `padded input` executes no instruction. -/
theorem opcodeCount_padded (input : PublicInput) (op : Opcode) :
    (padded input).opcodeCount op = 0 :=
  rfl

/-- **`padded input` is a valid completeness choice** at every rate in `1..=4`: a valid execution
whose committed size is far below `2^30`. -/
theorem valid_padded (input : PublicInput) {ρ : Nat} (hρ : 1 ≤ ρ ∧ ρ ≤ 4) :
    CompletenessChoice.Valid ⟨onePc, input, padded input, ρ⟩ := by
  have hc : (padded input).committedSize ≤ 2 ^ 30 := by
    simp only [Semantics.Execution.committedSize, opcodeCount_padded]
    simp [log2Ceil, bitLength, padded, onePc]
  exact ⟨validExecution_padded input, hc, hρ⟩

/-- Writing an unwritten cell `c` leaves every other cell as it was. -/
private theorem put_cellOf_ne {m m' : Exec.Mem} {c : ℕ} {v : E} (hc : m.cellOf c = .free)
    (e : m.put c v = .ok m') {c' : ℕ} (hne : c' ≠ c) : m'.cellOf c' = m.cellOf c' := by
  have hset : m' = (m.ensure c).setCell c (.lit v) := by
    simp only [Exec.Mem.put] at e
    have hfree : (m.ensure c).cells[c]?.getD .free = .free := hc
    generalize (m.ensure c).cells[c]? = x at e hfree
    cases x with
    | none => exact (Exec.pure_ok.1 e).symm
    | some x =>
      simp only [Option.getD_some] at hfree
      subst hfree
      exact (Exec.pure_ok.1 e).symm
  subst hset
  exact (Exec.Mem.cellOf_setCell _ _ _ _).trans (ite_eq_right hne)

/-- **Every execution `Exec.execute` gives `onePc` holds `0` in cell `2`**, if it has one: the run
stops at once (`pc = 0` is the last slot, `fp = 0`), the only writes are the public input's, to
cells `0` and `1`, and the image is zero on unwritten cells. -/
theorem cell2_of_execute {input : PublicInput} {adv : Exec.Advice} {t : Execution onePc}
    (h : Exec.execute onePc input adv = .ok t) (h2 : 2 < 2 ^ t.logMemorySize) :
    t.memory ⟨2, h2⟩ = 0 := by
  simp only [Exec.execute, Exec.bind_ok] at h
  obtain ⟨C, hC, h⟩ := h
  have h1 : C.ops.size = 1 := (Exec.ctx_of_spec hC).1
  split_ifs at h
  · simp [Exec.bind_ok] at h
  simp only [Exec.bind_ok] at h
  obtain ⟨mem, hmem, s, hloop, h⟩ := h
  simp only [Exec.pure_ok] at h
  subst h
  rw [Exec.mapError_ok, Exec.exbind_ok] at hmem
  obtain ⟨m1, hm1, hmem⟩ := hmem
  -- the loop stops at once: `pc = 0 = C.ops.size - 1` and `fp = 0`
  have hs : s.mem = mem := by
    unfold Exec.loop at hloop
    dsimp only at hloop
    split at hloop
    · exact congrArg Exec.St.mem (Exec.pure_ok.1 hloop).symm
    · rename_i hc
      exact absurd (by simp [h1]) hc
  -- cell `2` is never written
  have hm0 : ∀ c, Exec.Mem.cellOf ⟨#[], #[], #[], #[], max adv.mainFrame 2⟩ c = .free :=
    fun c ↦ by simp [Exec.Mem.cellOf]
  have hc1 : m1.cellOf 1 = .free := (put_cellOf_ne (hm0 0) hm1 (by decide)).trans (hm0 1)
  have hc2 : m1.cellOf 2 = .free := (put_cellOf_ne (hm0 0) hm1 (by decide)).trans (hm0 2)
  have hfree : mem.cellOf 2 = .free := (put_cellOf_ne hc1 hmem (by decide)).trans hc2
  show s.mem.peek 2 = 0
  rw [hs, Exec.Mem.peek, Exec.Mem.get_eq, hfree]
  rfl

/-- **No advice gives `padded input`**: `padded input` holds `1` in cell `2`, which every execution
`Exec.execute` gives `onePc` with `κ = 2` holds as `0` (`cell2_of_execute`); a result with `κ ≠ 2`
differs in its size. So `ValidExecution onePc input (padded input)` (`validExecution_padded`) and
`valid_padded` hold of an execution that is not `Exec.execute`'s for any advice. -/
theorem execute_ne_padded (input : PublicInput) (adv : Exec.Advice) :
    Exec.execute onePc input adv ≠ .ok (padded input) := by
  intro h
  have h2 : 2 < 2 ^ (padded input).logMemorySize := show 2 < 2 ^ 2 by decide
  have h0 : (padded input).memory ⟨2, h2⟩ = 0 := cell2_of_execute h h2
  exact one_ne_zero h0

end

end ProverEnd.NoInverse
