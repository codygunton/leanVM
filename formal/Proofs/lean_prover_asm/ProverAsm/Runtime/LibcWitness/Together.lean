module

public import ProverAsm.Runtime.LibcWitness.Setup
public import ProverAsm.Runtime.LibcWitness.States
public import ProverAsm.Runtime.LibcWitness.Dispatch
public import ProverAsm.Runtime.LibcWitness.OnceCall
public import ProverAsm.Runtime.LibcWitness.EnvVar
public import Bridge.ProverAsm.Statement.Runtime

/-!
# The runtime's contracts hold together on the witness host

`contracts_hold`: on `host`, with the witness's runtime `wrt B`, the thread block `tlsBase` and its `WORKER_ID`
word, every stack budget `S ≥ B` and every `@DTPOFF` of `SCRATCH`, the clauses of `ProverAsm.Runtime.Contracts`
hold, CONDITIONAL on one of them: `drain`'s (`hd : DrainSpec`).
`runtimeContracts_hold`: so does what the end statements take, `RuntimeContracts`, on the same condition. `rtPre_inhabited`:
the runtime's precondition holds of a concrete state (`σ0`, `m0`), so the contracts that take it are not vacuous: the
witness's invariant is not `False`.

OPEN: `drain`'s contract on this host. PoolWitness proved it for the machine of v3-rc12; producer of today's form: F1Stack.
Until then these theorems do not show that the contracts hold together.
-/

@[expose] public section

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime

/-- `memcpy`'s contract with the scratch stack and the direction flag, from rustc's `memcpy`. -/
theorem memcpy_contract [Host] (hdf : DfKept) {S : Nat}
    (h : Spec (Kraken.label! "memcpy") MemcpyPre MemcpyPost) : MemcpySpec S :=
  spec_df' hdf (fun _ h => h.2.2) fun m hm => Eventually.mono (h m hm.1) fun _ ⟨h1, h2, h3⟩ =>
    ⟨h1, h2, upToScratch_of h3 h3.2.2.2.2⟩

/-- `memset`'s contract with the scratch stack and the direction flag, from rustc's `memset`. -/
theorem memset_contract [Host] (hdf : DfKept) {S : Nat}
    (h : Spec (Kraken.label! "memset") MemsetPre MemsetPost) : MemsetSpec S :=
  spec_df' hdf (fun _ h => h.2.2) fun m hm => Eventually.mono (h m hm.1) fun _ ⟨h1, h2, h3⟩ =>
    ⟨h1, h2, upToScratch_of h3 h3.2.2.2.2⟩

/-- `WORKER_ID`'s word in the dispatcher's block of thread-local storage. -/
abbrev widCell : BitVec 64 := BitVec.ofNat 64 tlsBase + addrOf workerIdDtpoffLabel

theorem host_startOff : StartOff := fun l hl q h1 h2 => by
  obtain ⟨a, ha1, ha2, ha⟩ := host_startStatics l hl
  rw [ha, inRange_iff (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat] at h1
  rw [host_wid, show wtls 0 + 0x80#64 = 0x30000080#64 by decide, inRange_iff (by decide), BitVec.toNat_ofNat] at h2
  omega

/-- **The runtime's contracts hold on the witness host.** -/
theorem contracts_hold {B S : Nat} (hB : B ≤ S) (off : Nat)
    (hd : DrainSpec (wrt B) S widCell off) :
    Contracts (wrt B) S (BitVec.ofNat 64 tlsBase) widCell off := by
  obtain ⟨_, hp⟩ := host_libc
  obtain ⟨_, hmc⟩ := host_memcpy
  obtain ⟨_, hms⟩ := host_memset
  have hmemcpy : Spec (Kraken.label! "memcpy") MemcpyPre MemcpyPost := Mem.Memcpy.memcpy_spec hmc
  have hmemset : Spec (Kraken.label! "memset") MemsetPre MemsetPost := Mem.Memset.memset_spec hms
  exact ⟨hB, rfl, memcpy_contract host_dfKept hmemcpy, memmove_spec hp host_dfKept,
    memset_contract host_dfKept hmemset, bcmp_spec hp, malloc_spec hp host_dfKept,
    calloc_spec hp host_dfKept hmemset, realloc_spec hp host_dfKept hmemcpy,
    posixMemalign_spec hp host_dfKept, free_spec hp host_dfKept, futexWake_spec hp host_dfKept,
    tlsGetAddr_spec hp host_dfKept (wrt B), tlsGetAddr_plt hp, log10_spec hp, cxaThreadAtexit_spec hp host_dfKept,
    topologyInit_spec hp host_topo, poolInit_spec hp host_topo host_pool host_panic host_startOff,
    hd, onceCall_spec hp host_dfKept, envVarDbgProf_spec hp host_dfKept⟩

/-- **What the end statements take holds on the witness host**, for every stack `Sw` of the workers. -/
theorem runtimeContracts_hold {B S : Nat} (hB : B ≤ S) (Sw off : Nat)
    (hd : ∀ S, B ≤ S → DrainSpec (wrt B) S widCell off) :
    RuntimeContracts (wrt B) S Sw (BitVec.ofNat 64 tlsBase) widCell off := by
  obtain ⟨_, hp⟩ := host_libc
  exact ⟨contracts_hold hB off (hd S hB), fun S' h _ => hd S' (le_trans hB h), fun _ => onceCall_spec hp host_dfKept⟩

#guard_axioms contracts_hold
#guard_axioms runtimeContracts_hold

end ProverAsm.Runtime.LibcWitness

end
