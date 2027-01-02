module

public import ProverAsm.Runtime.LibcWitness.Setup
public import ProverAsm.Runtime.LibcWitness.Dispatch
public import ProverAsm.Runtime.LibcWitness.OnceCall
public import ProverAsm.Runtime.LibcWitness.AnyHost
public import Bridge.ProverAsm.Statement.Runtime

/-!
# The runtime's contracts hold together on the witness host

`contracts_hold`: on `host`, with the witness's runtime `wrt B`, the thread block `tlsBase` and its `WORKER_ID` word, every stack
budget `S ≥ B` and `SCRATCH` at `@DTPOFF` `0` (where the pool's setup puts the late workers'), all clauses of
`ProverAsm.Runtime.Contracts` hold, the pool's contract on the machine (`DrainSpecMachine`) for every job among them.
`runtimeContracts_hold`: so does what the end statements take, `RuntimeContracts`.
-/

@[expose] public section

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime

attribute [local instance] ProverAsm.Runtime.LibcWitness.host

/-- The library has no vector instruction and no `cld` or `std`. -/
theorem libc_flags : libc.all noZmmsDf = true := by decide +kernel

/-- **The witness host's library**, for the runtime `wrt B`. -/
theorem host_lib (B : Nat) : ∃ Op, LibOk (wrt B) (BitVec.ofNat 64 tlsBase) Op := by
  obtain ⟨k, hp⟩ := host_libc
  obtain ⟨_, hmc⟩ := host_memcpy
  obtain ⟨_, hms⟩ := host_memset
  have hmemcpy : Spec (Kraken.label! "memcpy") MemcpyPre MemcpyPost := Mem.Memcpy.memcpy_spec hmc
  have hmemset : Spec (Kraken.label! "memset") MemsetPre MemsetPost := Mem.Memset.memset_spec hms
  exact ⟨fun o ↦ Opened k o.m o.m1, {
    own := fun σ σ' d ⟨_, h⟩ ⟨_, h'⟩ q => (h.own_iff h' q).1
    memcpy := fun _ => memcpy_contract host_dfKept hmemcpy
    memmove := fun _ => memmove_spec hp host_dfKept
    memset := fun _ => memset_contract host_dfKept hmemset
    bcmp := fun _ => .of_kept host_dfKept (bcmp_spec hp)
    calloc := fun _ => calloc_spec hp host_dfKept hmemset (hR := host_refuses)
    tls := fun _ => tlsGetAddr_spec hp host_dfKept _
    plt := tlsGetAddr_plt hp
    cxa := fun _ => cxaThreadAtexit_spec hp host_dfKept
    memalign := fun _ => posixMemalign_spec hp host_dfKept (hR := host_refuses)
    malloc := fun _ => malloc_spec hp host_dfKept (hR := host_refuses)
    free := fun _ => free_spec hp host_dfKept
    realloc := fun _ => realloc_spec hp host_dfKept hmemcpy (hR := host_refuses)
    futexWake := fun _ => futexWake_spec hp host_dfKept
    onceBegin := fun _ => once_begin hp host_dfKept
    onceEnd := fun ho h _ _ _ => once_end_in hp ho h
    onceDone := fun _ => once_done_ret hp host_dfKept }⟩

/-- `WORKER_ID`'s word in the dispatcher's block of thread-local storage. -/
abbrev widCell : BitVec 64 := BitVec.ofNat 64 tlsBase + addrOf workerIdDtpoffLabel

/-- **The runtime's contracts hold on the witness host.** -/
theorem contracts_hold {B S : Nat} (hB : B ≤ S) :
    Contracts (wrt B) S (BitVec.ofNat 64 tlsBase) widCell 0 := by
  obtain ⟨_, hp⟩ := host_libc
  obtain ⟨_, hmc⟩ := host_memcpy
  obtain ⟨_, hms⟩ := host_memset
  have hmemcpy : Spec (Kraken.label! "memcpy") MemcpyPre MemcpyPost := Mem.Memcpy.memcpy_spec hmc
  have hmemset : Spec (Kraken.label! "memset") MemsetPre MemsetPost := Mem.Memset.memset_spec hms
  obtain ⟨_, hL⟩ := host_lib B
  exact ⟨⟨hB, host_current.symm, fun _ => trivial⟩, rfl, memcpy_contract host_dfKept hmemcpy, memmove_spec hp host_dfKept,
    memset_contract host_dfKept hmemset, bcmp_spec hp, malloc_spec hp host_dfKept (hR := host_refuses),
    calloc_spec hp host_dfKept hmemset (hR := host_refuses), realloc_spec hp host_dfKept hmemcpy (hR := host_refuses),
    posixMemalign_spec hp host_dfKept (hR := host_refuses), free_spec hp host_dfKept, futexWake_spec hp host_dfKept,
    tlsGetAddr_spec hp host_dfKept (wrt B), tlsGetAddr_plt hp, log10_spec hp (wrt B), (cxaThreadAtexit_spec hp host_dfKept).spec,
    topologyInit_spec hp, poolInit_spec hp (hR := host_refuses),
    drain_spec hp libc_flags hL, onceCall_spec hp host_dfKept⟩

/-- **What the end statements take holds on the witness host**, for every stack `Sw` of the workers. -/
theorem runtimeContracts_hold {B S : Nat} (hB : B ≤ S) (Sw : Nat) :
    RuntimeContracts (wrt B) S Sw (BitVec.ofNat 64 tlsBase) widCell 0 := by
  obtain ⟨_, hp⟩ := host_libc
  obtain ⟨_, hL⟩ := host_lib B
  exact ⟨contracts_hold hB, fun _ _ _ => drain_spec hp libc_flags hL, fun _ => onceCall_spec hp host_dfKept⟩

#guard_axioms contracts_hold
#guard_axioms runtimeContracts_hold

end ProverAsm.Runtime.LibcWitness

end
