module

public import ProverAsm.Layout.FillJob.Jump.RowEnd
public import ProverAsm.Bus.X64.LayoutTables.Clmul.Exit
import ProverAsm.Heavy

/-!
# `JUMP`'s steps through `F64::inv` and `clmul`, from the placed code

The steps at a row's end (`step_cG8`, `step_cZ8`, `step_cM8`) take `F64::inv`'s contract as a hypothesis, the steps
at both tables' loads (`step_cT0` to `step_cT8`) `clmul`'s. `inv_steps_closed` and `clmul_steps_closed` take them
from the callees' placed code (`inv_tables_spec`, `clmul_spec`), in the form `jumpBlock_spec_of` asks (`StepOk` at
the cut's index).
-/

namespace ProverAsm.Layout.FillJob.Jump

open NativeRustcX64
open ProverAsm.Contract.Layout.FillJobJump (code)
open ProverAsm.Contract.Layout.F64Inv (InvTablesSpec inv_tables_spec)
open ProverAsm.Bus.X64.LayoutTables (ClmulSpec)
open ProverX64V3Clmul.Field.Inv (invStack)

public section

variable [Host] {k : Nat} {J : Job}

/-- **The steps at a row's end**, `F64::inv` (`ki`) and `frobenius` (`kF`) placed: the job's stack holds
`F64::inv`'s and a return address. -/
theorem inv_steps_closed {ki kF : Nat} (hp : Placed code k) (hJ : Start J)
    (hpi : Placed ProverX64V3Clmul.Field.F64Inv.code ki)
    (hpF : Placed ProverX64V3Clmul.Field.Gf264Frobenius.code kF) (hS : invStack + 8 ≤ J.S) :
    ∀ n ∈ [48, 49, 51], StepOk k J n := by
  have hinv : InvTablesSpec invStack := inv_tables_spec hpi hpF
  intro n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl
  · exact step_cG8 hp hJ hinv hS (Nat.le_refl _)
  · exact step_cZ8 hp hJ hinv hS (Nat.le_refl _)
  · exact step_cM8 hp hJ hinv hS (Nat.le_refl _)

/-- **The steps at both tables' loads**, `clmul` (`kM`) placed: the job's stack holds `clmul`'s 48 bytes and a
return address. -/
theorem clmul_steps_closed {kM : Nat} (hp : Placed code k) (hJ : Start J)
    (hpM : Placed ProverX64V3Clmul.Verifier.FieldClmul.code kM) (hS : 48 + 8 ≤ J.S) :
    ∀ n ∈ [10, 15, 20, 25, 30, 35, 40, 45, 50], StepOk k J n := by
  have hcl : ClmulSpec 48 := ProverAsm.Bus.X64.LayoutTables.Clmul.clmul_spec hpM (Nat.le_refl _)
  intro n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact step_cT0 hp hJ hcl hS
  · exact step_cT1 hp hJ hcl hS
  · exact step_cT2 hp hJ hcl hS
  · exact step_cT3 hp hJ hcl hS
  · exact step_cT4 hp hJ hcl hS
  · exact step_cT5 hp hJ hcl hS
  · exact step_cT6 hp hJ hcl hS
  · exact step_cT7 hp hJ hcl hS
  · exact step_cT8 hp hJ hcl hS

end

#guard_axioms inv_steps_closed
#guard_axioms clmul_steps_closed

end ProverAsm.Layout.FillJob.Jump
