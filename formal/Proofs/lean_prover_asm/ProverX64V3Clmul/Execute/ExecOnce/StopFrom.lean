module

public import ProverX64V3Clmul.Shim.Contracts
public import ProverX64V3Clmul.Runtime.SetupStopIn

/-!
# The ends of the setups for a call of Prove

- `PoolStops b tb off`: the ends inside `POOL`'s setup that the trusted contract permits, for the run from Prove's entry `b`: one of the named ends of `PoolInitEnd`, of the
  call of the setup that the run came to (`PoolStopFrom`);
- `TopoStops b`: the ends of `TOPOLOGY`'s setup that the trusted contract permits (`TopologyInitEnd`), any stop entry among them;
- `StopFrom b tb off`: these and those. The end theorems have it where a stop may be one of a setup or of another part.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Runtime ProverX64V3Clmul.DispKit

@[expose] public section

variable [Host]

/-- **The named ends of `POOL`'s setup, for the run from Prove's entry `b`.** -/
abbrev PoolStops (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off : Nat) : MachineState → Prop := PoolStopFrom tb off ⟨b.m0, Host.addrOf b.k⟩

/-- **The named ends of `TOPOLOGY`'s setup, for a call of Prove `b`**: each stop entry is one. -/
abbrev TopoStops (b : ProverX64V3Clmul.Shim.Ctx) : MachineState → Prop := TopologyInitEnd AtStop b.rt

/-- **Any stop entry, or a named end of one of the two setups**, for the run from `s0`. -/
def StopOrPool (rt : Runtime) (tb : BitVec 64) (off : Nat) (s0 st : MachineState) : Prop := TopologyInitEnd AtStop rt st ∨ PoolStopFrom tb off s0 st

/-- **`StopOrPool` for the run from Prove's entry `b`.** -/
abbrev StopFrom (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off : Nat) : MachineState → Prop := StopOrPool b.rt tb off ⟨b.m0, Host.addrOf b.k⟩

/-- **A stop entry, a named end of `TOPOLOGY`'s setup, or one of `POOL`'s setup that a possible run from `s0` calls.** -/
def StopOrPoolEnd (rt : Runtime) (tb : BitVec 64) (off : Nat) (s0 st : MachineState) : Prop := TopologyInitEnd AtStop rt st ∨ PoolEndIn tb off s0 st

end

public section

variable [Host] {rt : Runtime} {tb : BitVec 64} {off : Nat} {s0 : MachineState}

theorem StopOrPool.of_stop (st : MachineState) (h : AtStop st) : StopOrPool rt tb off s0 st := .inl (.stop h)

theorem StopOrPool.of_topology (st : MachineState) (h : TopologyInitEnd AtStop rt st) : StopOrPool rt tb off s0 st := .inl h

theorem StopOrPool.of_pool (st : MachineState) (h : PoolStopFrom tb off s0 st) : StopOrPool rt tb off s0 st := .inr h

/-- The tied stop inside a setup is one of them. -/
theorem StopOrPoolEnd.of_setup {st : MachineState} (h : SetupStopIn rt tb off s0 st) : StopOrPoolEnd rt tb off s0 st := h.named.imp_left fun ⟨_, _, _, _, h⟩ ↦ h.1

/-- **From an earlier state of a possible run.** -/
theorem StopOrPoolEnd.from {s1 st : MachineState} (hr : Runs Host.exe s0 s1) (h : StopOrPoolEnd rt tb off s1 st) : StopOrPoolEnd rt tb off s0 st :=
  h.imp_right fun ⟨rt, S, σ, T, m, h1, h2, h3⟩ ↦ ⟨rt, S, σ, T, m, h1, hr.trans h2, h3⟩

end

end ProverX64V3Clmul.Execute.ExecOnce
