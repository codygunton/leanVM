module

public import ProverX64V3Clmul.Execute.SegWalk.Kit.Walk
public import ProverX64V3Clmul.Execute.SegWalk.Jump.Lift
import ProverAsm.Heavy

/-!
# The program's length law of the worker's kit (x86-64)

`planLenLaw_workerKit`: `Jump.PlanLenLaw` of the worker's kit. The kit's shared data (`SharedAt`) has the law for one layout of the plan, and all layouts of one plan
in one memory have the same program's address, the plan's word `72`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Kit

open ProverAsm.Runtime
open ProverX64V3Clmul.Execute.SegWalk.Loop

public section

/-- **`JUMP`'s and `DEREF`'s law of the program's length**, for the worker's kit. -/
theorem planLenLaw_workerKit [Kraken.Labels] (reads : BitVec 64 → Prop)
    (E : DataMem → BitVec 64 × Nat → Option (Array (List LeanVM.Parameters.E)) → Prop) : Jump.PlanLenLaw (workerKit reads E) loopKit := by
  intro d pl ga plan g ph hS hP
  obtain ⟨⟨ph', hs, hle, hap⟩, -⟩ := hS
  have e : ph.program = ph'.program := BitVec.eq_of_toNat_eq (LoopEnv.wordAt_unique hP.program hs.now.1.program)
  exact ⟨hle, by rw [e]; exact hap⟩

end

#guard_axioms planLenLaw_workerKit

end ProverX64V3Clmul.Execute.SegWalk.Kit
