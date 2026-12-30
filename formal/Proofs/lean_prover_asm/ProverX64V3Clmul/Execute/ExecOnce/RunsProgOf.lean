module

public import ProverX64V3Clmul.Execute.ExecOnce.OnceTotal
public import ProverAsm.Contract.Prove.Handoff.RunsProgAt
public import ProverAsm.Contract.Prove.ReplayRowsOf
public import ProverAsm.Contract.Prove.PagedRepr
import ProverAsm.Heavy

/-!
# The published run is a run of the input's program

`execute_once` publishes the serial run (`serialExec`), in memory with at least the serial run's pages (`withPages`, `P`): a dispatch reserves pages that no cell uses.
`cpu::prove`'s run is stated for callees whose `execute_with` returns that run (`callees_one`). For these callees:

- `serialExec_publishes`: the build's arguments hold what the serial run publishes, at every place of the heap;
- **`runsProg_of_serial`**: `RunsProgAt`, that what `execute_with` returns has the rows and the counters of the statement's execution (its memory, the steps of its replay), with
  fewer than `2^60` accesses.

**Premises on the statement alone**: its executor succeeds on the input (`hex`), and the facts on the replay of that execution (`ReplayFacts`, `ReplayParts`). They are lemmas of
`lean_vm`'s soundness, which this package cannot import beside its own model of the executor. `Proofs/prover_end` is their place.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff ProverAsm.Contract.Layout
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Model.End (EntryTypes ReplayFacts)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Trace (Emit)
open LeanVM.Semantics LeanVM.Prover

public section

variable {Block : Type} {x : Input} {program : ProverAsm.Model.Shim.Program} {m : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} {P : Nat}

/-- **The build's arguments of the published run hold what the serial run publishes.** -/
theorem serialExec_publishes (hP : y.1.pages ≤ P) (g : RunPtrs) (buf : BitVec 64) (cap : Nat) (L : ProverAsm.Model.Layout.LayoutRs) (inputs : BitVec 64 → Prop) :
    Publishes program y es P (argsOf (withPages (serialExec (Block := Block) program y es) P) g program ⟨y.2.2.toList⟩ buf cap L inputs) where
  pages := hP
  mem := rfl
  memUsed := rfl
  trace := rfl
  bytecodeCount := rfl
  counts := rfl
  prog := rfl
  blocks := Array.toArray_toList

private theorem le_foldl_max {l : List Nat} {b v : Nat} (h : v ∈ l) : v ≤ l.foldl max b := by
  have key : ∀ (l : List Nat) (b : Nat), b ≤ l.foldl max b := fun l ↦ by
    induction l with
    | nil => exact fun b ↦ le_refl b
    | cons u l ih => exact fun b ↦ (le_max_left b u).trans (ih _)
  induction l generalizing b with
  | nil => cases h
  | cons u l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact (le_max_right b v).trans (key l _)
    · exact ih h

/-- **`RunsProgAt` for the published run**, with the memory of the statement's execution `t` and the steps of its replay. `hC`: the callees' `execute_with` returns the serial run with `P` pages, as `callees_one` gives them. -/
theorem runsProg_of_serial {C : Callees (EntryTypes RunTrace Block)} (hv : ValidInput x) (hsp : ProverX64V3Clmul.Shim.StartProgram x program)
    (hser : SerialRun x program m y es) {t : Execution x.prog} (hex : Exec.execute x.prog x.input x.adv = .ok t) (R : ReplayFacts x.prog x.input t)
    (hparts : ReplayParts x.prog x.input x.adv t R.steps)
    (hP : y.1.pages ≤ P)
    (hC : C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok (withPages (serialExec program y es) P), ⟨y.2.2.toList⟩)) :
    RunsProgAt C x program t.memory R.steps := by
  intro e ks h
  obtain ⟨he, rfl⟩ := Prod.mk.inj (hC.symm.trans h)
  obtain rfl := Except.ok.inj he
  obtain ⟨-, hlen, -⟩ := prog_size hv hsp
  refine ⟨fun g buf cap L inputs ↦ ⟨rows_of_serial hv hsp hser (serialExec_publishes hP g buf cap L inputs) hex R hparts, ?_, ?_⟩, fun g buf cap L inputs ↦ ?_⟩
  · show (bcCounts program y).size = _
    rw [Array.size_ofFn, hlen]
  · intro i hi
    have h1 : (bcCounts program y)[i] ≤ (bcCounts program y).foldl max 0 := by
      rw [← Array.foldl_toList]
      exact le_foldl_max (Array.getElem_mem_toList hi)
    show (bcCounts program y)[i] < 1 + max ((bcCounts program y).foldl max 0) y.1.counts
    omega
  · exact (span_small hv hsp hser rfl rfl (by simp [argsOf])).trans_lt (by decide)

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.serialExec_publishes
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.runsProg_of_serial
