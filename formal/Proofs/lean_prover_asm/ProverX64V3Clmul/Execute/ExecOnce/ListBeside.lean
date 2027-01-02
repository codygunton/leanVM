module

public import ProverAsm.Contract.Prove.LayoutPlaced
public import ProverAsm.Runtime.X64.MaskedCall
public import ProverX64V3Clmul.Runtime.BodyOff
public import Bridge.ProverX64V3Clmul.Code.Pool.ParallelDrain
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
import ProverAsm.Heavy
public meta import ProverAsm.Runtime.X64.MaskedCall
public meta import ProverX64V3Clmul.Runtime.BodyOff
public meta import Bridge.ProverAsm.StatementX64.Functions
public meta import Bridge.ProverAsm.StatementX64.FunctionsMore

/-!
# The listed functions beside `prove_execution` and `drain` (x86-64)

**`list_beside`**, **`main_beside`**: each function of the two lists of placed functions, but `prove_execution` and `drain` themselves, has no instruction at an address of these two (`apart`, by the entry labels). So where data stands at such an address all the other functions are still placed.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.X64
open ProverX64V3Clmul.Prove (CpuProveExecution.code)

/-- `F` is beside the two functions. -/
private def beside (F : Program) : Bool := apart F CpuProveExecution.code && apart F ProverX64V3Clmul.Pool.ParallelDrain.code

private theorem dirs_ok : (proverDirs.zipIdx.all fun d ↦ d.1.zipIdx.all fun f ↦ d.2 == 8 && f.2 == 10 || d.2 == 9 && f.2 == 1 || beside f.1.2) = true := by heavy_decide

private theorem main_ok : (proverFunctionsMain.all fun f ↦ beside f.2) = true := by heavy_decide

public theorem list_beside {a b : Nat} {dir : List (String × Program)} {l : String} {F : Program} (ha : proverDirs[a]? = some dir) (hb : dir[b]? = some (l, F)) (h1 : (a, b) ≠ (8, 10)) (h2 : (a, b) ≠ (9, 1)) :
    apart F CpuProveExecution.code = true ∧ apart F ProverX64V3Clmul.Pool.ParallelDrain.code = true := by
  have h := List.all_eq_true.1 (List.all_eq_true.1 dirs_ok (dir, a) (List.mem_zipIdx_iff_getElem?.2 ha)) ((l, F), b) (List.mem_zipIdx_iff_getElem?.2 hb)
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (h | h) | h
  · exact absurd (Prod.ext h.1 h.2) h1
  · exact absurd (Prod.ext h.1 h.2) h2
  · exact Bool.and_eq_true_iff.1 h

public theorem main_beside {f : String × Program} (h : f ∈ proverFunctionsMain) : apart f.2 CpuProveExecution.code = true ∧ apart f.2 ProverX64V3Clmul.Pool.ParallelDrain.code = true :=
  Bool.and_eq_true_iff.1 (List.all_eq_true.1 main_ok f h)

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.list_beside
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.main_beside
