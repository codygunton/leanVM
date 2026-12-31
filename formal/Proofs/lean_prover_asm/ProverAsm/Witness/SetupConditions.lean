module

public import ProverAsm.Witness.PoolLibrary
public import ProverX64V3Clmul.Runtime.ColdSetups
public import ProverX64V3Clmul.Runtime.SetupStopIn
import ProverX64V3Clmul.Runtime.SetupNarrow
import ProverAsm.Heavy

/-!
# The conditions of the two setups in a process with no pool, and their named ends (x86-64)

A first call of the prover sets up `TOPOLOGY` and `POOL`. The trusted contracts let each setup stop at any stop entry. `SetupConditions` lists what the named ends take, in two groups:

- `SetupSystem`, **the system**, on the possible runs from `s0`: fewer than `2 ^ 56` processors, thread ids left, a thread's attributes taken, no range of `2 ^ 61` bytes of memory, no range of `2 ^ 56` CPUs in the kernel's list;
- `SetupParts`, **the code and the library** of the two setups.

**`SetupConditions.ends`**: with them a setup that a run from `s0` calls stops only at an end with a name:

- `TOPOLOGY`'s at a `TopoEnd`: a call in the setup's code, std's inlined code too, for a failed allocation, for a kernel that gives no random bytes, or for a line of `/proc/self/cgroup` with an empty path, on which Rust's standard library panics;
- `POOL`'s at a `PoolSetupEnd`: a failed allocation, a refused thread, or an end of a new thread's own start, in `W`.

`namedSetupStop_of` gives these ends for a stop inside a setup.

`StopConditions` shows that the conditions hold together on a model host, for the runs from the entry of each setup. Those runs stop at their first allocation.

**Not shown**: a real process that meets the conditions; a run that completes a setup with them; a run from the entry of Prove with them.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.Topo ProverAsm.Runtime.Spawn ProverAsm.Runtime.X64.PoolInit
open ProverAsm.Witness.ColdCall (PoolLibrary)

@[expose] public section

/-- **The conditions on the system**, on the possible runs from `s0`. -/
structure SetupSystem [Host] (s0 : MachineState) : Prop where
  /-- Fewer than `2 ^ 56` processors. -/
  processors : ProcessorsFew s0
  /-- The thread ids of std are not used up. -/
  ids : IdsLeft s0
  /-- The C library takes a thread's attributes. -/
  attrs : AttrsTaken s0
  /-- No range of `2 ^ 61` bytes of data memory. -/
  memory : SmallMemory s0
  /-- No range of `2 ^ 56` CPUs in the kernel's list. -/
  cpus : SmallCpuRanges s0

/-- **The code and the library of the two setups**, with the library's stack in the runtime's budget. `kl`: the place of the closure that makes the threads. `W`: the ends of a new thread's own start. -/
structure SetupParts [Host] (rt : Runtime) (tb : BitVec 64) (off kl : Nat) (W : MachineState → Prop) : Prop where
  /-- `TOPOLOGY`'s setup: its placed code. -/
  code : SetupCode
  /-- `TOPOLOGY` is not at the address 0. -/
  topology : addrOf topologyLabel ≠ 0
  /-- `TOPOLOGY`'s setup: the C library and the kernel. -/
  libc : ∃ (R : Retries rt) (M : MountInfo rt) (Sc : Nat) (e : BitVec 64), SetupLibc R M Sc tb e ∧ 2400 + Sc ≤ rt.budget
  /-- `POOL`'s setup: its placed code, its stacks and the library. -/
  pool : ∃ (Sp S0 k0 k1 St lib : Nat) (A : Attrs) (K : PthreadKeys), PoolLibrary rt Sp S0 k0 k1 kl St lib tb off A K W

/-- **The conditions of the two setups**, for the runs from `s0`. -/
structure SetupConditions [Host] (rt : Runtime) (tb : BitVec 64) (off kl : Nat) (W : MachineState → Prop) (s0 : MachineState) : Prop where
  system : SetupSystem s0
  parts : SetupParts rt tb off kl W

/-- **A stop inside a setup that the run from `s0` calls, at an end with a name.** -/
abbrev NamedSetupStop [Host] (rt : Runtime) (tb : BitVec 64) (off kl : Nat) (W : MachineState → Prop) (s0 st : MachineState) : Prop :=
  SetupStopOf TopoEnd (PoolSetupEnd kl W s0) rt tb off s0 st

end

public section

variable [Host] {rt : Runtime} {tb : BitVec 64} {off kl : Nat} {W : MachineState → Prop} {s0 st : MachineState}

/-- **The two setups end by name on the runs from `s0`.** The ends of the setups at a state that no such run reaches are any. -/
theorem SetupConditions.ends (h : SetupConditions rt tb off kl W s0) : SetupsEnd (OrUnmet TopoEnd s0) (OrUnmet (PoolSetupEnd kl W s0) s0) rt tb off := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, hC, ht, ⟨R, M, Sc, e, hL, hS⟩, ⟨Sp, S0, k0, k1, St, lib, A, K, P⟩⟩ := h
  refine setupsEnd_of hL.df (fun σ m hm ↦ ?_) (poolSetup_ends h1 h2 h3 P.budget P.entry P.once P.loop P.pool P.spawn P.stack P.stack' P.malloc P.realloc P.memalign P.memcpy P.cxa P.tls P.plt)
  refine ((topology_init_ends hC hL hS ht).init σ m hm).mono fun st h ↦ h.imp_right fun ⟨h0, h⟩ ↦ ⟨h0, ?_⟩
  by_cases hr : Runs Host.exe s0 st
  · exact .inl (h.real (h4 st hr) (h5 st hr))
  · exact .inr hr

/-- **A stop inside a setup is at a state of a run from `s0`**, so it is at an end with a name. -/
theorem namedSetupStop_of (h : SetupStopOf (OrUnmet TopoEnd s0) (OrUnmet (PoolSetupEnd kl W s0) s0) rt tb off s0 st) : NamedSetupStop rt tb off kl W s0 st :=
  h.imp (fun ⟨S, h1, h2, σ, h⟩ ↦ ⟨S, h1, h2, σ, h.met (.refl s0)⟩) fun ⟨S, h1, h2, σ, T, h⟩ ↦ ⟨S, h1, h2, σ, T, h.met (.refl s0)⟩

end

end ProverX64V3Clmul.DispKit

#guard_axioms ProverX64V3Clmul.DispKit.SetupConditions.ends
#guard_axioms ProverX64V3Clmul.DispKit.namedSetupStop_of
