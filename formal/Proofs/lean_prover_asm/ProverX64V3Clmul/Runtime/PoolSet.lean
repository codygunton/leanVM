module

public import ProverX64V3Clmul.Runtime.OwnEnd
public import ProverX64V3Clmul.Runtime.SetupStopIn
public import ProverX64V3Clmul.Runtime.DispKit.InitStep
public import ProverX64V3Clmul.Runtime.SetupsFrom
public import ProverAsm.Contract.Prove.PoolOf
import ProverAsm.Heavy

/-!
# The addresses of the pools of one execution (x86-64)

`PoolOf W` says that the pool that is set up, if there is one, has its address in `W`. Here is the set for an execution `r`:

- **`PoolSetupOn r rt tb off a`**: `r` is at the entry of `POOL`'s setup with its precondition, and at a state that a possible run from there comes to, where this call has returned with its postcondition and the pool at `a`. It is one form for each
  of the three places that call the setup: `Plan::new`'s dispatch, the launch of the segments, and the build;
- **`PoolSet r rt tb off d`**: the address in `POOL` in the memory `d` where `r` starts, if it is set up there, or that of a setup on `r`;
- `poolOf_start`: `PoolOf` holds at the start for this set;
- **`PoolEnds.on`**: the setup's contract with its ends, or a state that `r` does not have, gives an address in the set.

**Not said**: that `r` itself runs from the call to the return. Both states are on `r`, and a possible run goes from one to the other. On another way of the machine, a state of the return that `r` also has is enough.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove.EntryImage

@[expose] public section

/-- **A setup of `POOL` on `r` gives the pool at `a`**: the call at `i`, its return at `j`. -/
def PoolSetupOn [Host] (r : Nat → MachineState) (rt : Runtime) (tb : BitVec 64) (off : Nat) (a : BitVec 64) : Prop :=
  ∃ (i j S T : Nat) (σ σ' : RtState) (wp : BitVec 64), rt.budget ≤ S ∧ (r i).pc = Kraken.label! poolInitLabel ∧ PoolInitPre rt S σ T tb off (r i).data ∧ Runs Host.exe (r i) (r j) ∧
    (r j).pc = retOf (r i).data ∧ rspOf (r j).data = rspOf (r i).data + 8#64 ∧ PoolInitPost rt S off σ T (r i).data (r j).data σ' a wp

/-- **The addresses of the pools of `r`**, which starts with the memory `d`. -/
def PoolSet [Host] (r : Nat → MachineState) (rt : Runtime) (tb : BitVec 64) (off : Nat) (d : DataMem) (a : BitVec 64) : Prop :=
  (WordAt d (addrOf poolLabel) 8 a.toNat ∧ WordAt d (addrOf poolLabel + 8#64) 4 0) ∨ PoolSetupOn r rt tb off a

end

public section

variable [Host] {r : Nat → MachineState} {rt : Runtime} {tb : BitVec 64} {off : Nat} {d : DataMem} {E : MachineState → Prop}

theorem poolOf_start : PoolOf (PoolSet r rt tb off d) d := fun _ h1 h2 ↦ .inl ⟨h1, h2⟩

/-- **A setup that ends on `r` gives an address of the set.** -/
theorem PoolEnds.on (h : PoolEnds (OrOff E r) rt tb off) : PoolEndsOf (PoolSet r rt tb off d) (OrOff E r) rt tb off where
  run {S} hS hs hc σ T m hm := by
    by_cases hon : ∃ i, r i = ⟨m, Kraken.label! poolInitLabel⟩
    swap
    · exact .done _ (.inr (.inr fun i hi ↦ hon ⟨i, hi⟩))
    obtain ⟨i, hi⟩ := hon
    refine (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) (h.run hS hs hc σ T m hm)).mono fun st ⟨h1, hr⟩ ↦ ?_
    rcases h1 with ⟨h1, h2, ⟨σ', p, wp, h3⟩, h4⟩ | h1
    swap
    · exact .inr h1
    by_cases hq : ∃ j, r j = st
    · obtain ⟨j, rfl⟩ := hq
      exact .inl ⟨h1, h2, ⟨σ', p, wp, h3, .inr ⟨i, j, S, T, σ, σ', wp, hS, by rw [hi], by rw [hi]; exact hm, by rw [hi]; exact hr, by rw [hi]; exact h1, by rw [hi]; exact h2, by rw [hi]; exact h3⟩⟩, h4⟩
    · exact .inr (.inr fun j hj ↦ hq ⟨j, hj⟩)

end

end ProverX64V3Clmul.DispKit

#guard_axioms ProverX64V3Clmul.DispKit.poolOf_start
#guard_axioms ProverX64V3Clmul.DispKit.PoolEnds.on
