module

public import ProverAsm.Contract.Prove.RunRows
public import ProverAsm.Model.Witness.Columns.Witness
import Mathlib.Tactic.SplitIfs
import ProverAsm.Heavy

/-!
# The committed stack of the build is the reference witness's

`RunRows.reference`: the witness `w` that the model builds from the build's arguments, for the run `steps` of an execution `t`, against the witness `W` that `witness?` gives for `t`:
`W`'s stack is `w`'s with zeros behind it, and the layout has the same sizes.
-/

namespace ProverAsm.Contract.Prove

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Extraction LeanVM.Protocol.Verifier LeanVM.Prover
open ProverAsm.Contract.Layout
open ProverAsm.Model.Witness.Columns (StackLayout StackWitness)

public section

theorem layoutOf_rows (b l : Nat) (rows : Vector Nat 6) : (ProverAsm.Model.Layout.layoutOf b l rows).rows = rows := rfl

/-- **The build's stack and the reference witness's.** -/
theorem RunRows.reference {prog : LeanIsaProgram} {input : PublicInput} {t : Execution prog} {steps : Array Step} {a : BuildArgs} {W : LeanVM.Prover.Witness}
    (h : RunRows prog t.memory steps a) (hl : a.layout = ProverAsm.Model.Layout.layoutOf prog.logSize t.logMemorySize (rowCounts prog t.memory steps))
    (hr : runSteps (powIndex t.logMemorySize) (powIndex prog.logSize) prog t = some steps) (hW : witness? prog input t = some W) {chunk : Nat} {w : StackWitness}
    (hc : 0 < chunk) (hb : ProverAsm.Model.Witness.Columns.build chunk a.fill a.run a.stackLayout = some w) :
    W.stack = w.q ++ Array.replicate (2 ^ W.layout.stackLog - w.q.size) 0 ∧ w.q.size ≤ 2 ^ W.layout.stackLog ∧ a.layout.shape.mu = W.layout.stackLog ∧
      W.layout.logMemory = a.mem.len.log2 ∧ W.rows = a.layout.rows.toList := by
  unfold witness? at hW
  split_ifs at hW
  simp only [hr] at hW
  split_ifs at hW
  obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp hW
  obtain ⟨L', hL', hs, hbc⟩ := h.layout hl
  obtain rfl : L = L' := Option.some.inj (hL.symm.trans hL')
  obtain ⟨h1, h2⟩ := ProverAsm.Model.Witness.Columns.rowsOf_sizes (powIndex t.logMemorySize) t.memory prog.logSize steps
  obtain ⟨w', hw, -, hq, hz⟩ := ProverAsm.Model.Witness.Columns.build_eq t.memory _ _ L hL h1 (by rw [hbc]; exact h2) a.run h.agrees a.fill (h.fills hL hs) chunk hc
  rw [hs] at hb
  obtain rfl : w = w' := Option.some.inj (hb.symm.trans hw)
  obtain ⟨hk, -, -, -, -, -, hsl, hle, hlanes⟩ := ProverAsm.Model.Witness.Columns.layout_facts hL
  have hqle := (ProverAsm.Model.Witness.Columns.committed_bounds _ _ hsl hle).2
  rw [← hlanes, ← hz] at hqle
  refine ⟨hq, hqle, congrArg StackLayout.mu hs, ?_, ?_⟩
  · show L.logMemory = _
    rw [show a.mem.len = 2 ^ t.logMemorySize from h.agrees.memLen, Nat.log2_two_pow]
    exact hk
  · show (rowsOf _ _ _ _).tabs.toList.map (·.size) = _
    rw [hl, layoutOf_rows, rowCounts_toList]

end

#guard_axioms RunRows.reference

end ProverAsm.Contract.Prove
