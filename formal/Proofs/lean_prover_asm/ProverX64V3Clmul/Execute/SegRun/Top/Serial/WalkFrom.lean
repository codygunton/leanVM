module

public import Elf.X64.Sym.Cfg.Call2
public import ProverX64V3Clmul.Execute.SegRun.Top.CtxDef
public import ProverX64V3Clmul.Execute.WalkMem.ContractIn

/-!
# `segments::run`'s calls of `walk::<Mem>` (x86-64): what the serial part asks of them

`WalkFrom`: one call, from a state to a stop; `WalkFails`: each call that `WalkIn` permits, with an error in the model.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Runtime (FailStop)

@[expose] public section

/-- **A call of `walk::<Mem>` from `x` to `stop`**, any runtime state, steps and memory: it returns with the contract's
postcondition, or its run stops in `Stp`. -/
def WalkFrom [Host] (c : Ctx) (x : WalkState GPow) (stop : ProverAsm.Model.Execute.Stop) (Stp : MachineState → Prop) : Prop :=
  ∀ σ es bl tb m, WalkMemPre c.K c.rt c.S σ c.plan c.prog x es stop bl tb m →
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      WalkMemPost c.K c.rt c.S σ c.plan c.prog x es stop bl m st.data) ∨ Stp st)
      ⟨m, Kraken.label! ProverX64V3Clmul.Execute.ExecuteMem.entryLabel⟩

/-- **`walk::<Mem>` to any stop that its state permits (`WalkIn`)**: it returns with its postcondition, or an allocation
fails, or the model's walk gives an error and the machine is at an allocation-failure entry (`FailStop`). -/
def WalkFails [Host] (c : Ctx) : Prop :=
  ∀ (x : WalkState GPow) stop, WalkIn stop x → WalkFrom c x stop (FailStop (∃ e, ProverAsm.Model.Execute.walk c.plan stop x.2.2 x.1 x.2.1 = .error e))

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
