module

public import ProverAsm.Runtime.LibcWitness.Threads.Cold
public import ProverAsm.Runtime.X64.PoolInit.Library
public import ProverAsm.Witness.ColdLib
import ProverAsm.Runtime.LibcWitness.Common
import ProverAsm.Runtime.LibcWitness.TwoEnd
import ProverAsm.Witness.ColdLibFacts
import ProverAsm.Witness.ColdLibHolds
import ProverAsm.Heavy

/-!
# What `POOL`'s setup takes of its code and of the library, on one host (x86-64)

`PoolLibrary` lists the premises on `POOL`'s setup that `publication_ends_known` and `coldPool_ends` share: the placed code, the stacks, and the contracts of what it calls. **`pool_library`**: they hold together on `ColdLib.host2`. There `pthread_create` makes no thread.
-/

namespace ProverAsm.Witness.ColdCall

open NativeRustcX64 NativeRustc.ElfWitness ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Runtime.LibcWitness.Threads
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime.Spawn
open ProverAsm.Runtime.X64.PoolInit
open ProverAsm.Witness.ColdLib

public section

attribute [local instance high] instLabelsOfHost

/-- **The code, the stacks and the library of `POOL`'s setup.** -/
structure PoolLibrary [Host] (rt : Runtime) (Sp S0 k0 k1 kl St lib : Nat) (tb : BitVec 64) (off : Nat) (At : Attrs) (Ks : PthreadKeys) (W : MachineState → Prop) : Prop where
  budget : initStack Sp ≤ rt.budget
  entry : Placed ProverX64V3Clmul.Pool.ParallelPoolClosure0.code k0
  once : Placed ProverX64V3Clmul.Isa.OnceCall.code k1
  loop : LoopPlaced kl
  pool : addrOf poolLabel ≠ 0
  spawn : SpawnExternal rt Sp S0 off At Ks St lib W
  stack : S0 + 400 ≤ Sp
  stack' : 416 ≤ Sp
  malloc : MallocSpec rt S0
  realloc : ReallocSpec rt S0
  memalign : PosixMemalignSpec rt Sp
  memcpy : MemcpySpec rt S0
  cxa : CxaThreadAtexitSpec rt S0
  tls : TlsGetAddrSpec rt Sp tb
  plt : PltJmp "__tls_get_addr"

attribute [local instance high] host2

/-- **They hold together**, with no premise. -/
theorem pool_library {Sl : Nat} (hs : Sl ≤ 400) (off : Nat) : ∃ Sp k0 k1 kl St, PoolLibrary (wrt (Sl + 1312)) Sp Sl k0 k1 kl St 0 (BitVec.ofNat 64 tlsBase) off refAttrs noKeys StartRefused := by
  obtain ⟨Sp, B, St, h1, h2, h3, -, h5, h6, h7⟩ := budgets_fit (Sl := Sl) (lib := 0) (by omega)
  subst h6
  obtain ⟨kl, hp⟩ := cold_placed
  obtain ⟨_, hlib⟩ := libc_in
  obtain ⟨_, hmc⟩ := memcpy_in
  obtain ⟨_, hms⟩ := memset_in
  obtain ⟨k0, e0⟩ := hp.setup.entry
  obtain ⟨k1, e1⟩ := hp.setup.once
  have C := cContracts (B := Sl + 1312) (S := Sl) hlib Place.All.lib_flags hmc hms
  have D := cContracts (B := Sl + 1312) (S := Sp) hlib Place.All.lib_flags hmc hms
  exact ⟨Sp, k0, k1, kl, St, h3, e0, e1, hp.setup.loop, pool_ne2, (cold_contracts_at hp current2 topology_wrap2 pool_ne2 h1 h2 h3 h5 rfl h7 off).1, h1, h2, C.malloc, C.realloc, D.memalign, C.memcpy, C.cxa, D.tls, C.plt⟩

end

#guard_axioms pool_library

end ProverAsm.Witness.ColdCall
