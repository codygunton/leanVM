module

public import Bridge.ProverX64V3Clmul.Code.Isa.RawVecInnerFinishGrow
public import Bridge.ProverX64V3Clmul.Code.Runtime.CStringFromVec
public import Bridge.ProverX64V3Clmul.Code.Runtime.SpawnHooksDrop
public import Bridge.ProverX64V3Clmul.Code.Runtime.ThreadNew
public import ProverAsm.Runtime.X64.Spawn.NameFormat
import ProverAsm.Runtime.Mono
import ProverAsm.Runtime.X64.Spawn.CStrFromVec
import ProverAsm.Runtime.X64.Spawn.GrowBytes
import ProverAsm.Runtime.X64.Spawn.HooksDrop
import ProverAsm.Runtime.X64.Spawn.Register
import ProverAsm.Runtime.X64.Spawn.ThreadNew
import ProverAsm.Heavy

/-!
# The functions that a turn of the pool's thread loop calls (x86-64)

`spawnFns`: the pinned functions that every turn needs meet their contracts at one stack bound, from the placed code and the
C library's contracts for `malloc`, `realloc`, `memcpy` and `__cxa_thread_atexit_impl`. They end in the return or at a
failed allocation, and at no other stop.

`getenv`'s closure is apart (`getenv0_unset` in `Getenv.lean`): it has an open premise about the process's environment. The
calls that a turn makes itself of the C library, `pthread_create` among them, are not here.
-/

namespace ProverAsm.Runtime.Spawn

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.X64

@[expose] public section

/-- **The code of the functions that a turn calls**, besides `format!`'s (`FmtPlaced`), each somewhere in the host's
program. -/
structure SpawnPlaced [Host] : Prop where
  new : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Runtime.ThreadNew.code k
  cstr : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Runtime.CStringFromVec.code k
  grow : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Isa.RawVecInnerFinishGrow.code k
  register : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code k
  drop : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Runtime.SpawnHooksDrop.code k

/-- **Their contracts**, with `S` bytes of stack for each. -/
structure SpawnFns [Host] (rt : Runtime) (S : Nat) : Prop where
  name : NameFormatSpec rt S
  new : ThreadNewSpec rt S
  register : RegisterDtorSpec rt S
  drop : HooksDropSpec rt S

end

public section

/-- **The functions that a turn calls meet their contracts**, `S0` bytes of stack left to the C library. -/
theorem spawnFns [Host] {rt : Runtime} {S S0 : Nat} (hP : SpawnPlaced) (hF : Fmt.FmtPlaced) (hS : S0 + 400 ≤ S)
    (hS' : 416 ≤ S) (hmal : MallocSpec rt S0) (hre : ReallocSpec rt S0) (hmc : MemcpySpec rt S0)
    (hcxa : CxaThreadAtexitSpec rt S0) : SpawnFns rt S := by
  obtain ⟨_, hn⟩ := hP.new
  obtain ⟨_, hc⟩ := hP.cstr
  obtain ⟨_, hw⟩ := hP.grow
  obtain ⟨_, hr⟩ := hP.register
  obtain ⟨_, hd⟩ := hP.drop
  obtain ⟨S1, rfl⟩ : ∃ S1, S = S1 + 56 := ⟨S - 56, by omega⟩
  have grow : GrowBytesSpec rt (48 + S0) := GrowBytes.grow_bytes_spec (tr := step1 Host.exe) hw hmal hre (Nat.le_refl _)
  have cstr : CStrFromVecSpec rt (64 + (48 + S0)) :=
    CStrFromVec.cstr_from_vec_spec (tr := step1 Host.exe) hc (hre.up (by omega)) grow (Nat.le_refl _)
  exact {
    name := name_format_spec hF hmal hre hmc hS hS'
    new := ThreadNew.thread_new_spec hn cstr (hmal.up (by omega)) (by omega)
    register := register_dtor_spec hr (hcxa.up (by omega))
    drop := HooksDrop.hooks_drop_spec (tr := step1 Host.exe) hd (by omega) }

/-- **The contracts with any set `E` of stops that holds a failed allocation**: `AtStop`, or a list of named stops. `SpawnHooks::drop` does
not stop, and `register` ends in each set that has the ends of its call (`RegisterDtorSpec`). -/
theorem SpawnFns.stops [Host] {rt : Runtime} {S : Nat} {E : MachineState → Prop} (h : SpawnFns rt S)
    (hE : ∀ st, AllocStop st → E st) :
    (∀ σ i a, Fmt.SpecOr (step1 Host.exe) E (Kraken.label! fmtInnerLabel) (NameFormatPre rt S σ i a)
        (NameFormatPost rt S σ)) ∧
      ∀ σ p cap n, Fmt.SpecOr (step1 Host.exe) E (Kraken.label! threadNewLabel) (ThreadNewPre rt S σ p cap n)
        (ThreadNewPost rt S σ p cap n) :=
  ⟨fun σ i a ↦ (h.name σ i a).weaken hE, fun σ p cap n ↦ (h.new σ p cap n).weaken hE⟩

/-- With `AtStop` they are the statement's `SpecOrStop`. -/
example [Host] {rt : Runtime} {S : Nat} (h : SpawnFns rt S) (σ : RtState) (p : BitVec 64) (cap n : Nat) :
    SpecOrStop (Kraken.label! threadNewLabel) (ThreadNewPre rt S σ p cap n) (ThreadNewPost rt S σ p cap n) :=
  (h.stops fun _ ↦ AllocStop.atStop).2 σ p cap n

#guard_axioms spawnFns

end

end ProverAsm.Runtime.Spawn
