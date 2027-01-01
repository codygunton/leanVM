module

public import ProverX64V3Clmul.Execute.WalkMem.Fails
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.Run

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): the modes' goal

`ModesPost`: where the modes end (`ModesOk`'s), the machine `x` at the dispatch: the bumps
(`5262`) in `AtTail` with `derefMode x` done, its error (`ModeErr`), or a stop.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes

open ProverX64V3Clmul.Runtime (AllocAbort FailStop)
open NativeRustcX64 ProverAsm.Runtime
open LeanVM.Semantics (DerefMode)
open ProverAsm.Model.Execute (Mem derefMode)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

variable [Host]

/-- **The modes' end**, the machine `x` at the dispatch, `a3` the third cell. -/
def ModesPost (c : Ctx) (k : Nat) (s0 : LS) (L : Nat) (m0 : MachineData) (o1 : Nat)
    (mode : DerefMode) (a2 a3 : Nat) (x : Mem GPow) (st : MachineState) : Prop :=
  (st.pc = Host.addrOf (k + 5262) ∧ ∃ s', AtTail c s0 L m0 o1 a2 a3 s' st.data ∧
    derefMode x s0.r a2 a3 mode = .ok s'.mem) ∨
  ModeErr c k s0 L m0 mode a2 a3 x st ∨ FailStop (ModeFails x s0.r a2 a3 mode ∧ c.Wide) st

/-- A stop is the modes' end. -/
theorem ModesPost.stop {c : Ctx} {k : Nat} {s0 : LS} {L : Nat} {m0 : MachineData} {o1 : Nat}
    {mode : DerefMode} {a2 a3 : Nat} {x : Mem GPow} :
    ∀ st, FailStop (ModeFails x s0.r a2 a3 mode ∧ c.Wide) st → Eventually (step1 Host.exe) (ModesPost c k s0 L m0 o1 mode a2 a3 x) st :=
  fun _ h ↦ .done _ (.inr (.inr h))

end

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes
