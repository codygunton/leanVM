module

public import ProverX64V3Clmul.Runtime.RefusalCause
import ProverAsm.Heavy

/-!
# `POOL`'s setup where the numbers of threads and of thread ids are not used up (x86-64)

Two ends of `POOL`'s setup need a number that no real system has: the capacity overflow, from `threadCap` threads on, and `ThreadId::new::exhausted`, with std's counter at `2 ^ 64 - 1`. Two premises on the possible runs from `s0` take them away:

- `FewThreads s0` (`FewThreads.lean`): on what the system answers for the number of processors;
- **`IdsLeft s0`**: in no state of a possible run from `s0` has the counter its last value.

`IdsLeft` has two parts, `idsLeft_of_draws`: the counter's value `c` at the entry, and the number `N` of ids that each possible run draws (`DrawsAtMost`), with `c + N < 2 ^ 64 - 1`. At the first call of a process `c` is `0`
(`counter_of_loaded`, from the file). At a later call `c` is what the threads before have drawn.

- `RoomEnd`: the ends of `KnownEnd` but the used up ids;
- **`poolInitIn_room`**: `POOL`'s setup with the two premises.

**Open**: `FewThreads` and `DrawsAtMost`. In the pinned text four places write the counter; each adds one, and a thread passes there once, for its own id or for that of a thread that it makes. No theorem says so: the contracts of the setup's turns, of the
C library and of `cpu::prove`'s callees do not give the counter's value. The other premises are those of `poolInitIn_known`.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Spawn ProverAsm.Runtime.X64.PoolInit
open ProverX64V3Clmul.Runtime (AllocAbort)

@[expose] public section

variable [Host]

/-- **In no state of a possible run from `s0` are std's thread ids used up**: the counter is not `2 ^ 64 - 1`. -/
def IdsLeft (s0 : MachineState) : Prop := ∀ st, Runs Host.exe s0 st → ¬ WordAt st.data.dmem (addrOf threadIdCounterLabel) 8 18446744073709551615

/-- **Each possible run from `s0` raises the counter by at most `N`.** -/
def DrawsAtMost (N : Nat) (s0 : MachineState) : Prop :=
  ∀ st c v, Runs Host.exe s0 st → WordAt s0.data.dmem (addrOf threadIdCounterLabel) 8 c → WordAt st.data.dmem (addrOf threadIdCounterLabel) 8 v → v ≤ c + N

/-- **The ends of the setup on the possible runs from `s0`, with few threads and ids left**: `KnownEnd` without `IdsUsedUp`. -/
def RoomEnd (k : Nat) (W : MachineState → Prop) (s0 st : MachineState) : Prop := AllocAbort st ∨ ThreadRefused k s0 st ∨ AttrRefused k s0 st ∨ W st ∨ DtorEnd s0 st

end

public section

variable [Host] {k : Nat} {s0 st : MachineState} {W : MachineState → Prop}

/-- **From the counter at the entry and the ids that each possible run draws.** -/
theorem idsLeft_of_draws {c N : Nat} (h0 : WordAt s0.data.dmem (addrOf threadIdCounterLabel) 8 c) (hN : DrawsAtMost N s0) (hc : c + N < 18446744073709551615) : IdsLeft s0 :=
  fun st hr h ↦ Nat.not_le.mpr hc (hN st c _ hr h0 h)

/-- An end of the run with ids left. -/
theorem KnownEnd.room (hids : IdsLeft s0) (hr : Runs Host.exe s0 st) (h : KnownEnd k W s0 st) : RoomEnd k W s0 st :=
  h.imp_right (.imp_right (.imp_right fun h ↦ h.resolve_left fun h ↦ hids st hr h.2.2))

/-- They are ends of `KnownEnd`. -/
theorem RoomEnd.known (h : RoomEnd k W s0 st) : KnownEnd k W s0 st := h.imp_right (.imp_right (.imp_right .inr))

variable {rt : Runtime} {tb : BitVec 64} {off Sc S0 k0 k1 : Nat} {A : Attrs} {K : PthreadKeys} {Sw lib : Nat}

/-- **`POOL`'s setup on the possible runs from `s0`, with few threads and ids left**: it returns, or it is at an end of `RoomEnd`. Beside `hids`, the premises are those of `poolInitIn_known`. -/
theorem poolInitIn_room (hfew : FewThreads s0) (hids : IdsLeft s0) (hb : initStack Sc ≤ rt.budget) (hp0 : NativeRustcX64.Placed ProverX64V3Clmul.Pool.ParallelPoolClosure0.code k0)
    (hp1 : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code k1) (hp : LoopPlaced k) (hP : addrOf poolLabel ≠ 0) (H : SpawnExternal rt Sc S0 off A K Sw lib W)
    (hS : S0 + 400 ≤ Sc) (hS' : 416 ≤ Sc) (hmal : MallocSpec rt S0) (hre : ReallocSpec rt S0) (hpos : PosixMemalignSpec rt Sc) (hmc : MemcpySpec rt S0) (hcxa : CxaThreadAtexitSpec rt S0)
    (htls : TlsGetAddrSpec rt Sc tb) (hplt : PltJmp "__tls_get_addr") : PoolInitIn (OrUnmet (RoomEnd k W s0) s0) rt rt.budget tb off := fun σ T m hm ↦
  (poolInitIn_known hfew hb hp0 hp1 hp hP H hS hS' hmal hre hpos hmc hcxa htls hplt σ T m hm).mono fun st h ↦ h.imp_right fun h ↦
    (Classical.em (Runs Host.exe s0 st)).elim (fun hr ↦ .inl ((h.resolve_right fun hn ↦ hn hr).room hids hr)) .inr

end

end ProverX64V3Clmul.DispKit

#guard_axioms ProverX64V3Clmul.DispKit.idsLeft_of_draws
#guard_axioms ProverX64V3Clmul.DispKit.RoomEnd.known
#guard_axioms ProverX64V3Clmul.DispKit.poolInitIn_room
