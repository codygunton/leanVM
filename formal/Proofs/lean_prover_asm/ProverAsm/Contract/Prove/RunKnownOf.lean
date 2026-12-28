module

public import ProverAsm.Contract.Prove.BuildArgsAt

/-!
# `RunKnown` from one argument of the build

`RunRows` and `RunCounters` speak of the program, the trace and what the build reads of the run (`BuildArgs.run`). They
do not speak of a place in memory.
So two arguments with these three equal have the same rows (`RunRows.congr`, `RunCounters.congr`), and `RunKnown`, which
asks both at every place of the run's heap, follows from one argument that holds the run's values (`runKnown_of_args`).

The premises of `runKnown_of_args` are facts of the executor's result: its rows are those of the steps, there is one
bytecode counter for each instruction, and each is below `counts`. Their writer is the proof of the execution's return.
-/

namespace ProverAsm.Contract.Prove

open ProverAsm.Contract.Layout EntryImage
open ProverAsm.Model.Orch (Execution Blocks)
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Extraction LeanVM.Prover

public section

variable {prog : LeanIsaProgram} {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {a b : BuildArgs}

/-- **The rows of a run do not depend on where its arguments are.** -/
theorem RunRows.congr (h : RunRows prog img steps a) (hp : b.prog = a.prog) (ht : b.trace = a.trace)
    (hr : b.run = a.run) : RunRows prog img steps b where
  logSize := h.logSize
  memGe := h.memGe
  memLe := h.memLe
  stepsLe := h.stepsLe
  size := by rw [hp]; exact h.size
  code := by rw [hp]; exact h.code
  trace := by rw [ht, hp]; exact h.trace
  agrees := by rw [hr]; exact h.agrees

/-- **The bytecode counters do not depend on it either.** -/
theorem RunCounters.congr {logSize : Nat} (h : RunCounters logSize a) (hc : b.bytecodeCount = a.bytecodeCount)
    (hn : b.counts = a.counts) : RunCounters logSize b where
  size := by rw [hc]; exact h.size
  below := by
    unfold BytecodeCountsBelow at *
    rw [hc, hn]
    exact h.below

/-- **`RunKnown` from the rows at one argument `a`** that holds the values of the run `e`, of the program and of the
lanes. -/
theorem runKnown_of_args {Block : Type} {e : Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)}
    {program : ProverAsm.Model.Shim.Program} {ks : Blocks} (h : RunRows prog img steps a)
    (hp : a.prog = (program.decoded.prog.map ProverAsm.Model.Execute.Op.toTables).toArray)
    (hm : a.mem = imageOf e.mem) (ht : a.trace = e.trace.rows) (hc : a.bytecodeCount = e.trace.bytecodeCount)
    (hn : a.counts = e.trace.counts) (hu : a.memUsed = e.memUsed) (hb : a.blocks = ks.lanes.toArray)
    (hs : a.bytecodeCount.size = a.prog.size) (hbelow : BytecodeCountsBelow a) : EntryImage.RunKnown e program ks := by
  refine ⟨prog, κ, img, steps, fun g buf cap L inputs ↦ ⟨h.congr hp.symm ht.symm ?_, ?_⟩⟩
  · simp only [BuildArgs.run, argsOf, hp, hm, ht, hc, hn, hu, hb]
  · exact RunCounters.congr ⟨hs.trans h.size, hbelow⟩ hc.symm hn.symm

end

#guard_axioms RunRows.congr
#guard_axioms RunCounters.congr
#guard_axioms runKnown_of_args

end ProverAsm.Contract.Prove
