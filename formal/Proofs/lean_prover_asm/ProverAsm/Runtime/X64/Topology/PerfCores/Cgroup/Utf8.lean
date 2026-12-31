module

public import ProverAsm.Runtime.X64.Topology.PerfCores.Cgroup.Calls
public import ProverX64V3Clmul.Shim.Start.Callees.FromUtf8.Spec

/-!
# `perf_cores`: `from_utf8` meets `Utf8TagSpec`

`ProverX64V3Clmul/Shim/Start/Callees/FromUtf8/` proves the function; this is its contract as the cgroup's lines take it.
-/

namespace ProverAsm.Runtime.Topo.PerfCores

open NativeRustcX64

public section

/-- **`core::str::from_utf8`**, placed at `k`, writes the tag `0` or `1`. -/
theorem utf8_tag_spec [Host] {S k : Nat} (hp : NativeRustcX64.Placed ProverX64V3Clmul.Isa.ConvertsFromUtf8.code k) : Utf8TagSpec S :=
  fun bs ↦ ProverX64V3Clmul.Shim.Start.FromUtf8.fromUtf8_tag hp bs

#guard_axioms utf8_tag_spec

end

end ProverAsm.Runtime.Topo.PerfCores
