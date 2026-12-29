module

public import ProverAsm.Bus.X64.Balance.Steps.Base

/-!
# `prove_balance`'s part B into part C: `prove_products_with` (3466) returns to `cS`

`prove_products_with`'s call at 3466 returns to part C's start `cS` (3467, `Forms.Cuts`), which carries `PS X`:
the direction flag clear, the inputs as at the entry, the stack arguments' ghosts and the runtime at some `σ` with
the facts `X` of the part before. Part C reads `X` only through its hypothesis `hX : X → DecNeed` (BalanceC6's
`pdec_init`); part B supplies `X` from what it knows at `cS`, on the ghosts below 78 but 34 to 36 (`XGhost`).

`At2.psOfB`: a state at `cS` with part B's facts (`BaseB cS Q'`) is at `cS` with `PS X` once `Q'` gives `X` on the
runtime state of `BaseB`. A call step into `cS` lands in `BaseB cS Q'` as any of part B's calls, then this turns it
into part C's precondition.
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms

@[expose] public section

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData} {a : BalanceArgs}
  {k fsz : Nat} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}

/-- **Part B's facts at `cS` are part C's start** with the facts `X` that `Q'` gives on `BaseB`'s runtime state. -/
theorem At2.psOfB {Q' : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop} {X : XFacts}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 fsz Out H cS (BaseB rt S σ0 m0 a cS Q') g st
    (rtRel σ0.own))
    (hX : ∀ σ L, StateB rt σ0 m0 a σ L st.data → Q' σ L g st.data → X g σ st.data.dmem) :
    At2 k m0 fsz Out H cS (PS rt σ0 m0 a X) g st (rtRel σ0.own) := by
  obtain ⟨hdf, hargs, σ, L, hs, -, hq⟩ := hA.p
  exact { hA with p := ⟨hdf, hs.2.2.2.1, hargs, σ, hs.1, hX σ L hs hq⟩ }

end

end

end ProverAsm.Bus.X64.Balance.Steps
