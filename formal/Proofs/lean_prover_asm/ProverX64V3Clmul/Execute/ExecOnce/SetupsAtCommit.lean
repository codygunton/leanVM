module

public import ProverX64V3Clmul.Execute.ExecOnce.AtCommit
public import ProverAsm.Contract.Prove.SetupsSet
import ProverAsm.Contract.Prove.EntryRest
import ProverAsm.Heavy

/-!
# At 2658 `TOPOLOGY` is set, and with two threads or more `POOL` too (x86-64)

**Scope.** 2658 is the last place of `prove_execution` that these proofs reach: the build is at its end and the trace is dropped. A return with a proof, status 3 (the caller's buffer is too small) and status 19 (the grind fails)
come after it. The commitment and the proof between are not here, so nothing is said of these returns.

No premise is on the two setups at the call of Prove.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit.X64

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {H : BitVec 64 → Prop} {S k T : Nat} {tb pi pool wp : BitVec 64} {off : Nat} {x : ProverAsm.Statement.Input} {hold : List (BitVec 64 × Nat)} {a : BuildArgs}
  {m cut : MachineData} {σ : RtState} {sc : Scratches} {w : ProverAsm.Model.Witness.Columns.StackWitness} {st : MachineState}

/-- **`TOPOLOGY` is set at 2658**, and holds the number `T` of the pool's threads. -/
theorem AtCommit.topologyAt (h : AtCommit b H S k tb off x pi hold a m cut σ T pool wp sc w st) : TopologyAt T st.data.dmem := by
  obtain ⟨-, -, -, -, -, -, -, hP, -⟩ := h.packet
  exact hP.1.1

/-- **Both setups are done at 2658, with two threads or more.** With one thread no dispatch sets `POOL` up. -/
theorem AtCommit.setupsSet (h : AtCommit b H S k tb off x pi hold a m cut σ T pool wp sc w st) (hT : 2 ≤ T) : SetupsSet st.data.dmem := by
  refine ⟨⟨T, h.topologyAt⟩, ?_⟩
  obtain ⟨-, -, -, -, -, -, -, hP, -⟩ := h.packet
  exact ready_not_uninit hP hT

/-- **At 2658 there is one thread, or both setups are done.** -/
theorem AtCommit.one_or_setups (h : AtCommit b H S k tb off x pi hold a m cut σ T pool wp sc w st) : T ≤ 1 ∨ SetupsSet st.data.dmem :=
  (Nat.lt_or_ge 1 T).symm.imp_right h.setupsSet

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.AtCommit.topologyAt
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.AtCommit.setupsSet
