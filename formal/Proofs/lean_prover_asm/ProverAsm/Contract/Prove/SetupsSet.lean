module

public import Bridge.ProverAsm.Statement.Runtime.Pool

/-!
# The two process-wide cells that are set up once, as facts on a memory (x86-64)

- **`TopologySet d`**: `TOPOLOGY` holds a number of threads, so no later call detects the processors;
- **`SetupsSet d`**: `TOPOLOGY` and `POOL` are both set up. A caller gives both with one field.

`POOL`'s cell is set up where the word at `POOL + 8` is not 3; with 3 nobody has set it up (`PoolUninit`). A process with one thread may never set `POOL` up, so `SetupsSet` is more than a finished setup of the threads.

**Not said**: that some caller of `cpu::prove` meets either of them. They are premises on the state at its entry.
-/

namespace ProverAsm.Contract.Prove

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- **`TOPOLOGY` is set**: it holds the count of threads of some detection. -/
def TopologySet [Kraken.Labels] (d : DataMem) : Prop := ∃ T, TopologyAt T d

/-- **`TOPOLOGY` and `POOL` are set up.** -/
structure SetupsSet [Kraken.Labels] (d : DataMem) : Prop where
  /-- The number of threads is there. -/
  topo : TopologySet d
  /-- The pool's cell has no first setup before it. -/
  pool : ¬ PoolUninit d

end

end ProverAsm.Contract.Prove
