module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Other
public import ProverX64V3Clmul.Execute.WalkMem.ContractIn
import ProverAsm.Heavy

/-!
# `segments::run`'s serial part (x86-64): its walks from `walk::<Mem>`'s contract

`walkFails_of_mem`: `WalkFails`, from each state and to each stop that `WalkIn` permits, where the model's walk may give
an error; `walkFrom_of_mem`: where it gives none, a failed allocation is the only stop (`Lib.walk`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.WalkMem

public section

variable [Host] {c : Ctx}

/-- **`walk::<Mem>` to any stop that its state permits**, from its contract. -/
theorem walkFails_of_mem (W : WalkMemSpecIn c.K c.rt c.S) : WalkFails c :=
  fun x stop hin σ es bl tb m hm ↦ W σ c.plan c.prog x es stop bl tb hin m hm

/-- **Where the model's walk gives no error**, only a failed allocation stops it. -/
theorem walkFrom_of_mem (W : WalkMemSpecIn c.K c.rt c.S) (x : WalkState GPow) (stop : ProverAsm.Model.Execute.Stop) (hin : WalkIn stop x)
    (hw : ∃ r, ProverAsm.Model.Execute.walk c.plan stop x.2.2 x.1 x.2.1 = .ok r) : WalkFrom c x stop ProverX64V3Clmul.Runtime.AllocAbort :=
  fun σ es bl tb m hm ↦ (walkFails_of_mem W x stop hin σ es bl tb m hm).mono fun _ h ↦
    h.imp_right (·.abort fun ⟨_, he⟩ ↦ let ⟨_, hr⟩ := hw; nomatch hr.symm.trans he)

end

#guard_axioms walkFails_of_mem
#guard_axioms walkFrom_of_mem

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
