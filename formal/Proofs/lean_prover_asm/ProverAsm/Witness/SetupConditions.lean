module

public import ProverAsm.Witness.PoolLibrary
public import ProverX64V3Clmul.Runtime.ColdSetups
public import ProverX64V3Clmul.Runtime.SetupStopIn
import ProverAsm.Runtime.X64.Reach
import ProverX64V3Clmul.Runtime.SetupNarrow
import ProverAsm.Heavy

/-!
# The conditions of the two setups in a process with no pool, and their named ends (x86-64)

A first call of the prover sets up `TOPOLOGY` and `POOL`. The trusted contracts give `TOPOLOGY`'s setup the ends of `TopologyInitEnd`, any stop entry among them, and `POOL`'s seven named ends (`PoolInitEnd`). `SetupConditions` lists what the named ends take, in two groups:

- `SetupSystem`, **the system**, on the possible runs from each entry of a setup that a run from `s0` comes to. For `TOPOLOGY`'s entry: no range of `2 ^ 61` bytes of memory, no range of `2 ^ 56` CPUs in the kernel's list. For `POOL`'s entry: fewer than
  `2 ^ 56` processors, thread ids left, a thread's attributes taken. Nothing is asked of the states before a setup, nor of a run that calls none (`SetupSystem.of_runs`: the same conditions on all runs from `s0` give it);
- `SetupParts`, **the code and the library** of the two setups.

**`SetupConditions.ends`**: with them a setup that a run from `s0` calls stops only at an end with a name:

- `TOPOLOGY`'s at a `TopoEnd`: a call in the setup's code, std's inlined code too, for a failed allocation, for a kernel that gives no random bytes, or for a line of `/proc/self/cgroup` with an empty path, on which Rust's standard library panics. Or at an end that is no stop (`TopologyInitEnd`): a request to the system that gets no answer, or for ever one that asks for the same request again; a search of the mounts that reads for ever; or a cgroup mount whose path has no name;
- `POOL`'s at a `PoolSetupEnd`: a failed allocation, a refused thread, an end of a new thread's own start, in `W`, or no memory for a destructor's record.

`namedSetupStop_of` gives these ends for a stop inside a setup.

`StopConditions` shows that the conditions hold together on a model host, for the runs from the entry of each setup. Those runs stop at their first allocation.

**Not shown**: a real process that meets the conditions; a run that completes a setup with them; a run from the entry of Prove with them.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.Topo ProverAsm.Runtime.Spawn ProverAsm.Runtime.X64.PoolInit
open ProverAsm.Witness.ColdCall (PoolLibrary)

@[expose] public section

/-- **The conditions on the system for `TOPOLOGY`'s setup**, on the possible runs from its entry `e`. -/
structure TopologySystem [Host] (e : MachineState) : Prop where
  /-- No range of `2 ^ 61` bytes of data memory. -/
  memory : SmallMemory e
  /-- No range of `2 ^ 56` CPUs in the kernel's list. -/
  cpus : SmallCpuRanges e

/-- **The conditions on the system for `POOL`'s setup**, on the possible runs from its entry `e`. -/
structure PoolSystem [Host] (e : MachineState) : Prop where
  /-- Fewer than `2 ^ 56` processors. -/
  processors : ProcessorsFew e
  /-- The thread ids of std are not used up. -/
  ids : IdsLeft e
  /-- The C library takes a thread's attributes. -/
  attrs : AttrsTaken e

/-- **The conditions on the system**, at each entry of a setup that a possible run from `s0` comes to. -/
structure SetupSystem [Host] (s0 : MachineState) : Prop where
  topology : ∀ m, Runs Host.exe s0 ⟨m, Kraken.label! topologyInitLabel⟩ → TopologySystem ⟨m, Kraken.label! topologyInitLabel⟩
  pool : ∀ m, Runs Host.exe s0 ⟨m, Kraken.label! poolInitLabel⟩ → PoolSystem ⟨m, Kraken.label! poolInitLabel⟩

/-- **The code and the library of the two setups**, with the library's stack in the runtime's budget. `kl`: the place of the closure that makes the threads. `W`: the ends of a new thread's own start. -/
structure SetupParts [Host] (rt : Runtime) (tb : BitVec 64) (off kl : Nat) (W : MachineState → Prop) : Prop where
  /-- `TOPOLOGY`'s setup: its placed code. -/
  code : SetupCode
  /-- `TOPOLOGY` is not at the address 0. -/
  topology : addrOf topologyLabel ≠ 0
  /-- `TOPOLOGY`'s setup: the C library and the kernel. -/
  libc : ∃ (Sc : Nat) (e : BitVec 64), SetupLibc rt Sc tb e ∧ 2400 + Sc ≤ rt.budget
  /-- `POOL`'s setup: its placed code, its stacks and the library. -/
  pool : ∃ (Sp S0 k0 k1 St lib : Nat) (A : Attrs) (K : PthreadKeys), PoolLibrary rt Sp S0 k0 k1 kl St lib tb off A K W

/-- **The conditions of the two setups**, for the setups that the runs from `s0` call. -/
structure SetupConditions [Host] (rt : Runtime) (tb : BitVec 64) (off kl : Nat) (W : MachineState → Prop) (s0 : MachineState) : Prop where
  system : SetupSystem s0
  parts : SetupParts rt tb off kl W

/-- **A stop inside a setup that the run from `s0` calls, at an end with a name.** -/
abbrev NamedSetupStop [Host] (rt : Runtime) (tb : BitVec 64) (off kl : Nat) (W : MachineState → Prop) (s0 st : MachineState) : Prop :=
  SetupStopOf (TopologyInitEnd TopoEnd) (PoolSetupEnd kl W s0) rt tb off s0 st

end

public section

variable [Host] {rt : Runtime} {tb : BitVec 64} {off kl : Nat} {W : MachineState → Prop} {s0 st : MachineState}

/-- **The conditions on all runs from `s0` give those at the setups' entries.** -/
theorem SetupSystem.of_runs (h1 : ProcessorsFew s0) (h2 : IdsLeft s0) (h3 : AttrsTaken s0) (h4 : SmallMemory s0) (h5 : SmallCpuRanges s0) : SetupSystem s0 where
  topology _ hr := ⟨fun st h ↦ h4 st (hr.trans h), fun st h ↦ h5 st (hr.trans h)⟩
  pool _ hr := ⟨fun st T h ↦ h1 st T (hr.trans h), fun st h ↦ h2 st (hr.trans h), fun e st ↦
    ⟨fun ⟨c, h, g⟩ ↦ (h3 e st).1 ⟨c, hr.trans h, g⟩, fun ⟨c, h, g⟩ ↦ (h3 e st).2.1 ⟨c, hr.trans h, g⟩, fun ⟨c, h, g⟩ ↦ (h3 e st).2.2 ⟨c, hr.trans h, g⟩⟩⟩

/-- **The conditions hold from each later state of the run.** -/
theorem SetupSystem.later {s1 : MachineState} (h : SetupSystem s0) (hr : Runs Host.exe s0 s1) : SetupSystem s1 :=
  ⟨fun m h1 ↦ h.topology m (hr.trans h1), fun m h1 ↦ h.pool m (hr.trans h1)⟩

/-- A named end of `POOL`'s setup on the runs from a later state is one on the runs from `s0`. -/
theorem PoolSetupEnd.earlier {s1 : MachineState} (h : PoolSetupEnd kl W s1 st) (hr : Runs Host.exe s0 s1) : PoolSetupEnd kl W s0 st :=
  h.imp_right (.imp (.imp (.imp_right fun ⟨c, h1, h2⟩ ↦ ⟨c, hr.trans h1, h2⟩) (.imp_right fun ⟨c, h1, h2⟩ ↦ ⟨c, hr.trans h1, h2⟩))
    (.imp_right fun ⟨c, h1, h2⟩ ↦ ⟨c, (ProverAsm.Runtime.Runs.reaches hr).trans h1, h2⟩))

/-- **The two setups end by name on the runs from `s0`.** The ends of a setup at an entry or at a state that no such run comes to are any. -/
theorem SetupConditions.ends (h : SetupConditions rt tb off kl W s0) : SetupsEnd (OrUnmet (TopologyInitEnd TopoEnd) s0) (OrUnmet (PoolSetupEnd kl W s0) s0) rt tb off := by
  obtain ⟨⟨ht0, hp0⟩, hC, ht, ⟨Sc, e, hL, hS⟩, ⟨Sp, S0, k0, k1, St, lib, A, K, P⟩⟩ := h
  constructor
  · intro S Rd hb hRd _ _ σ m hm
    by_cases hr : Runs Host.exe s0 ⟨m, Kraken.label! topologyInitLabel⟩
    · have H := topoSetupStops_df ((topology_init_ends hC hL hS ht).up hb) σ m
        ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1, hRd σ m hm⟩
      refine (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) H).mono fun st ⟨h, h1⟩ ↦ h.imp_right fun h ↦ .inl ?_
      exact h.imp (·.real ((ht0 m hr).memory st h1) ((ht0 m hr).cpus st h1))
    · exact .done _ (.inr (.inr hr))
  · intro S hb _ _ σ T m hm
    by_cases hr : Runs Host.exe s0 ⟨m, Kraken.label! poolInitLabel⟩
    · obtain ⟨h1, h2, h3⟩ := hp0 m hr
      have H := (poolSetup_ends h1 h2 h3 P.budget P.entry P.once P.loop P.pool P.spawn P.stack P.stack' P.malloc P.realloc P.memalign P.memcpy P.cxa P.tls P.plt).up hb σ T m hm
      exact (eventually_tied H).mono fun _ h ↦ h.imp_right fun h ↦ .inl (h.earlier hr)
    · exact .done _ (.inr (.inr hr))

/-- **A stop inside a setup is at a state of a run from `s0`**, so it is at an end with a name. -/
theorem namedSetupStop_of (h : SetupStopOf (OrUnmet (TopologyInitEnd TopoEnd) s0) (OrUnmet (PoolSetupEnd kl W s0) s0) rt tb off s0 st) : NamedSetupStop rt tb off kl W s0 st :=
  h.imp (fun ⟨S, h1, h2, σ, h⟩ ↦ ⟨S, h1, h2, σ, h.met (.refl s0)⟩) fun ⟨S, h1, h2, σ, T, h⟩ ↦ ⟨S, h1, h2, σ, T, h.met (.refl s0)⟩

end

end ProverX64V3Clmul.DispKit

#guard_axioms ProverX64V3Clmul.DispKit.SetupSystem.of_runs
#guard_axioms ProverX64V3Clmul.DispKit.SetupConditions.ends
#guard_axioms ProverX64V3Clmul.DispKit.namedSetupStop_of
