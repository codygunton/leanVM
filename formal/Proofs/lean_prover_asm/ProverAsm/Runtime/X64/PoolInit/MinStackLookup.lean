module

public import ProverAsm.Runtime.X64.PoolInit.TurnFirst
public import ProverAsm.Runtime.X64.Spawn.Getenv
import ProverAsm.Heavy

/-!
# C12.05: the lookup of `RUST_MIN_STACK`, from the C library's `getenv`

`turn_first` runs the first half of a spawn turn: with `MIN` zero (the first lookup) the code calls `getenv`'s closure at the
key `RUST_MIN_STACK`, with `MIN` cached it does not. `FirstHalf.getenv` is that closure's contract. Here it is derived from the
contract of the C library's `getenv` at the key (`GetenvUnsetSpec`, the one external premise: the variable is not set), through
the placed closure (`getenv0_unset`), with `48` bytes of stack for the closure's own frame.

`GetenvUnsetSpec` has the runtime's state and the key's separation from the runtime and the stack, which the C library's call needs.
That it is a premise can not be avoided: what `getenv` does is false of a host with an empty program (`MinStackAbsentCounter`).
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Topo ProverAsm.Runtime.Spawn

@[expose] public section

variable [Host] {k : Nat} {rt : Runtime} {Sc S0 : Nat} {σ σ1 : RtState} {c P tb p wp : BitVec 64} {off T i : Nat}
  {tbs : Nat → BitVec 64} {m : MachineData} {E : MachineState → Prop}

/-- **The first half of a turn, on the C library's `getenv`**: `turn_first` where the closure's contract (`H.getenv`) is
replaced by what the placed closure `kg` and the library's `getenv` at `RUST_MIN_STACK` give. -/
theorem minStack_lookup {kg : Nat} (hpg : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Getenv0.code kg)
    (hge : EnvLookup.Closure.GetenvUnsetSpec minStackKey rt S0) (hS : S0 + 48 ≤ Sc)
    (H : FirstHalf k rt Sc σ c P tb off T m p wp E) (h : ClosurePre rt Sc σ c P T m)
    (hs : SpawnReady Sc σ c P tb m) (hi1 : i + 1 < 2 ^ 64) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 126))
    (hi : SpawnInv rt Sc σ c P tb off T m p wp i σ1 tbs st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ E st' ∨ Prepared k rt Sc σ c P tb off T m p wp i tbs st') st :=
  turn_first { H with getenv := getenv0_unset hpg hge hS } h hs hi1 hpc hi

end

#guard_axioms minStack_lookup

end ProverAsm.Runtime.X64.PoolInit
