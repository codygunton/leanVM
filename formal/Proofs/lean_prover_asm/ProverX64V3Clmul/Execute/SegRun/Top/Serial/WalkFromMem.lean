module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Other
public import ProverX64V3Clmul.Execute.WalkMem.Contract
import ProverAsm.Heavy

/-!
# `segments::run`'s serial part (x86-64): its walks from `walk::<Mem>`'s contract

`walkFails_of_mem`: `WalkFails`, from each state and to each stop that `WalkIn` permits, where the model's walk may give an error.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.WalkMem

public section

variable [Host] {c : Ctx}

/-- **`walk::<Mem>` to any stop that its state permits**, from its contract. -/
theorem walkFails_of_mem (W : WalkMemSpec c.K c.rt c.S) : WalkFails c :=
  fun x stop hin σ es bl tb m hm ↦ W σ c.plan c.prog x es stop bl tb hin m hm

end

#guard_axioms walkFails_of_mem

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
