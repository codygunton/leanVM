module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.BackQuot
public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.BackQPut
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `Xor`/`Mul` handler (x86-64): the back-solve

`backOk`: `BackOk` from its pieces, the tests (`testsOk`), the quotient (`quotOk`) and its put
(`qPutOk`), under the callees' contracts: `ExecError::new`, `Mem::grow`, `Mem::conflict`,
`Mem::spread`, and `F64::inv` with its stack within the callees' `S`.

The model facts the back-solve's cuts state are satisfiable (`atSolve_model_sat`,
`atQPut_model_sat`): a `Mem` with `ac` written, exactly one operand written, the known word not
zero (the quotient's put's branch), or zero (the error's).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Xor

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec)
open ProverAsm.Model.Execute (Mem Cell CellState)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters (E)

@[expose] public section

section
variable [Host]

/-- **The back-solve**: `BackOk` from the callees' contracts. -/
theorem backOk {K : MemWalkKit} {rt : Runtime} {S : Nat} (hS : ExecErrorNewAllocSpec rt S)
    (hg : MemGrowSpec rt S) (hC : MemConflictSpec rt S) (hSp : MemSpreadSpec rt S)
    (hbaby : BabyBlocksPos)
    (hInv : Spec (Kraken.Labels.label! invLabel) Field.Inv.InvPre Field.Inv.InvPost)
    (hIS : Field.Inv.invStack ≤ S) : BackOk K rt S :=
  backOk_of_pieces testsOk
    (solveOk_of_pieces (quotOk hS hg hbaby hInv hIS) (qPutOk hg hC hSp))

end

/-! ## The cuts' model facts, satisfied -/

/-- A `Mem` of three covered cells: `0` written with the word `w`, `1` unwritten, `2` written with
the word `1`. -/
def satMem (g : GPow) (w : E) : Mem GPow where
  cells i := if i = 0 then ⟨w, 0, .written⟩ else if i = 2 then ⟨1, 0, .written⟩ else
    ⟨0, 0, .unwritten⟩
  pages := 1
  used := 3
  counts := 0
  links := fun _ ↦ []
  unwrittenReads := #[]
  g := g

theorem satMem_written (g : GPow) (w : E) :
    (satMem g w).isWritten 2 = true ∧ (satMem g w).isWritten 0 ≠ (satMem g w).isWritten 1 := by
  refine ⟨rfl, ?_⟩
  show true ≠ false
  decide

theorem satMem_known (g : GPow) (w : E) : (satMem g w).word (knownOf (satMem g w) 0 1) = w := rfl

/-- **`AtSolve`'s and `AtQPut`'s model facts** (`aa = 0`, `ab = 1`, `ac = 2`): `ac` written,
exactly one operand written, the known word not zero; the quotient `1`. -/
theorem atQPut_model_sat (g : GPow) :
    let x := satMem g 1
    x.isWritten 2 = true ∧ x.isWritten 0 ≠ x.isWritten 1 ∧ x.word (knownOf x 0 1) ≠ 0 ∧
      quotOf x 0 1 2 = 1 ∧ unknownOf x 0 1 = 1 ∧ (x.ensure (unknownOf x 0 1)).used = 3 := by
  refine ⟨(satMem_written g 1).1, (satMem_written g 1).2, ?_, ?_, rfl, rfl⟩
  · rw [satMem_known]; exact one_ne_zero
  · show (1 : E) * (1 : E)⁻¹ = 1
    rw [inv_one, mul_one]

/-- **The zero's branch**: the same with the known word zero. -/
theorem atSolve_model_sat (g : GPow) :
    let x := satMem g 0
    x.isWritten 2 = true ∧ x.isWritten 0 ≠ x.isWritten 1 ∧ x.word (knownOf x 0 1) = 0 :=
  ⟨(satMem_written g 0).1, (satMem_written g 0).2, satMem_known g 0⟩

/-- **`F64::inv`'s stack** fits a callees' stack bound (`invStack ≤ S`). -/
theorem invStack_sat : Field.Inv.invStack ≤ 184 := by decide

end

#guard_axioms backOk
#guard_axioms atQPut_model_sat

end ProverX64V3Clmul.Execute.WalkMem.E3.Xor
