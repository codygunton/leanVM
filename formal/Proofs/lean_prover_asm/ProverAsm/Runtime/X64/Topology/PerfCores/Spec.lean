module

public import ProverAsm.Runtime.X64.Topology.RandomKeys
public import ProverAsm.Heavy
public import ProverAsm.Runtime.X64.Topology.PerfCores.Cgroup.Lines
public import ProverAsm.Runtime.X64.Topology.PerfCores.Cgroup.Read
public import ProverAsm.Runtime.X64.Topology.PerfCores.Proof
public import ProverAsm.Runtime.X64.Topology.PerfCores.Quota2.Entry
public import ProverAsm.Runtime.X64.Topology.PerfCores.Siblings.Loop
public import ProverAsm.Runtime.X64.Topology.PerfCores.Status.Keys
public import ProverAsm.Runtime.X64.Topology.PerfCores.Status0

/-!
# `perf_cores`: its contract (x86-64)

`perf_cores_spec`: `PerfCoresIn TopoStop` from the contracts of the functions it calls (`CoreDeps`).
-/

namespace ProverAsm.Runtime.Topo.PerfCores

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Pool.TopologyPerfCores (code)

/-- **What `perf_cores` calls**, each with `S` bytes of stack: the callees of the quota's segment (`quota`) and of the
siblings' (`calls`), and the others. `errno` is at `e`. -/
public structure CoreDeps [Host] (rt : Runtime) (S : Nat) (tb e : BitVec 64) : Prop where
  quota : QuotaDeps rt S tb
  calls : Siblings.Calls rt S tb
  errno : ErrnoLocationSpec rt S e
  sysconf : SysconfSpec rt S
  affinity : SchedGetaffinitySpec rt S
  tls : TlsGetAddrSpec rt S tb
  plt : PltJmp "__tls_get_addr"
  realloc : ReallocSpec rt S
  keys : RandomKeysSpec rt S
  capacity : BufferCapacitySpec rt S tb
  toEnd : Read.ToEndSpec rt S
  utf8 : Utf8TagSpec S
  reserve : ReserveUsizeSpec rt S

/-- **`perf_cores`**, from its callees' contracts. -/
public theorem perf_cores_spec [Host] {rt : Runtime} {S S' k : Nat} {tb e : BitVec 64} (hp : NativeRustcX64.Placed code k)
    (hd : CoreDeps rt S' tb e) (h24 : 24 ≤ S') (hS : fsz + S' ≤ S) : PerfCoresIn TopoStop rt S tb :=
  have c := hd.calls
  have q := hd.quota
  perf_cores_of_segments hp c.free q.close hd.errno hd.sysconf hd.affinity hd.reserve hS
    { read := Cgroup.read_seg hp q.close hd.toEnd q.malloc hd.realloc hd.capacity q.openC hS
      fold := Cgroup.fold_seg hp ⟨c.df, c.bcmp, hd.utf8, c.free, c.alloc, c.memcpy⟩ h24 hS
      quota := quota_seg hp q hS
      status := Status0.status_seg hp c.read hS
      key := Status.key_seg hp c.df c.bcmp hd.tls hd.plt hd.keys c.trim hS
      siblings := Siblings.siblings_run hp c hS }

#guard_axioms perf_cores_spec

end ProverAsm.Runtime.Topo.PerfCores
