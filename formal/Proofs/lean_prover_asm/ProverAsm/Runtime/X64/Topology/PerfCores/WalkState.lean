module

public import ProverAsm.Runtime.X64.Topology.HashSet.State
public import Bridge.Elf.X64.Basic
public import Bridge.ProverAsm.Statement.Runtime.Libc
public import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores

/-!
# `perf_cores`: the symbolic states of the walks between calls

Region 0 is the frame, `832` bytes below the entry's RSP and the return address, with RSP `8` above its base.
-/

namespace ProverAsm.Runtime.Topo.PerfCores

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime.Topo.HashSet (wst)

@[expose] public section

/-- A walk that calls through one GOT slot. -/
def slotS (l : Label) : SState :=
  wst [840, 8] [1] [(.rsp, .ptr 0 8)] [(gotLabel l, 1)] [⟨1, 0, 8, .label l⟩]

/-- A walk on the frame. -/
def frameS : SState := wst [840] [] [(.rsp, .ptr 0 8)]

end

end ProverAsm.Runtime.Topo.PerfCores
