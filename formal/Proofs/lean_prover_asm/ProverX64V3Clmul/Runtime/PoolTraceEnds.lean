module

public import ProverX64V3Clmul.Runtime.OwnEnd
public import ProverX64V3Clmul.Runtime.PoolTrace
import ProverAsm.Heavy

/-!
# `POOL`'s setup as an end of a walk, in one given execution (x86-64)

`OwnEnd` (`OwnEnd.lean`) is an end of a callee that the given execution `t` calls. **`SetupEndOn`** is its case for `POOL`'s setup with named ends:

- `own`: the end is the setup's own entry, at a place `p` of `t`, with its precondition and few threads, from there `t` never returns from the setup, and it comes to `KnownEndAt`: a refusal has the refused call, its return with an error and the stop in `t`, in this order, after `p`;
- `other`: `t` is at one of the setup's ends (`FewEnd`), and a possible run comes to this state from an entry of the setup on `t`, inside the call: it has not returned on this way. But the call that `t` made at this entry has returned. So it is not said how `t` came to this state. This case is open: nothing here excludes it.

**`poolInitIn_on`**: the setup's contract with the ends `OrOff (SetupEndOn ..) t`: these, or a state that is at no place of `t`.

**Open**: the case `other`, and the premises of `poolInit_along`; the bound on the threads is asked at each entry of the setup on `t`.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Spawn ProverAsm.Runtime.X64.PoolInit

@[expose] public section

variable [Host]

/-- **An end of `POOL`'s setup on the execution `t`**, in the state `q`: at the entry of a call that ends in `t`, or at an end of the setup where the known call has returned. The ghosts: the runtime's state and the number of threads. -/
def SetupEndOn (k : Nat) (W : MachineState → Prop) (rt : Runtime) (tb : BitVec 64) (off : Nat) (t : Nat → MachineState) : MachineState → Prop :=
  OwnEnd t (Kraken.label! poolInitLabel) (fun (g : RtState × Nat) m ↦ PoolInitPre rt rt.budget g.1 g.2 tb off m ∧ g.2 < threadCap)
    (fun g m m' ↦ (∃ σ' p wp, PoolInitPost rt rt.budget off g.1 g.2 m m' σ' p wp) ∧ m'.df = false) (fun p _ n ↦ KnownEndAt k W t p n) fun _ ↦ FewEnd k W

end

public section

variable [Host] {k : Nat} {t : Nat → MachineState} {W E : MachineState → Prop} {rt : Runtime} {tb : BitVec 64} {off Sc S0 k0 k1 : Nat} {A : Attrs} {K : PthreadKeys} {Sw lib : Nat}

/-- **`POOL`'s setup with its ends in the execution `t`.** -/
theorem poolInitIn_on (ht : Trace t) (hbase : (t 0).data.fsBase = Host.tp) (hfew : ∀ p T, (t p).pc = Kraken.label! poolInitLabel → TopologyAt T (t p).data.dmem → T < threadCap)
    (hb : initStack Sc ≤ rt.budget) (hp0 : NativeRustcX64.Placed ProverX64V3Clmul.Pool.ParallelPoolClosure0.code k0)
    (hp1 : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code k1) (hp : LoopPlaced k) (hP : addrOf poolLabel ≠ 0) (H : SpawnExternal rt Sc S0 off A K Sw lib W)
    (hS : S0 + 400 ≤ Sc) (hS' : 416 ≤ Sc) (hmal : MallocSpec rt S0) (hre : ReallocSpec rt S0) (hpos : PosixMemalignSpec rt Sc) (hmc : MemcpySpec rt S0) (hcxa : CxaThreadAtexitSpec rt S0)
    (htls : TlsGetAddrSpec rt Sc tb) (hplt : PltJmp "__tls_get_addr") : PoolInitIn (OrOff (SetupEndOn k W rt tb off t) t) rt rt.budget tb off := fun σ T m hm ↦ by
  by_cases h : ∃ p, t p = ⟨m, Kraken.label! poolInitLabel⟩
  swap
  · exact .done _ (.inr (.inr fun i hi ↦ h ⟨i, hi⟩))
  obtain ⟨p, h⟩ := h
  have hT : T < threadCap := hfew p T (h ▸ rfl) (h ▸ hm.2.2.2.2.1)
  refine callOrStop_own (P := fun (g : RtState × Nat) m ↦ PoolInitPre rt rt.budget g.1 g.2 tb off m ∧ g.2 < threadCap)
    (Q := fun g m m' ↦ (∃ σ' p wp, PoolInitPost rt rt.budget off g.1 g.2 m m' σ' p wp) ∧ m'.df = false) (F := fun p _ n ↦ KnownEndAt k W t p n) (E := fun _ ↦ FewEnd k W) (fun g m hm ↦ ?_) (fun p g hent hret ↦ ?_) (σ, T) m ⟨hm, hT⟩
  · exact (poolInit_few hp0 hp1 hp hP H hS hS' hmal hre hpos hmc hcxa htls hplt hm.2 g.1 m (hm.1.down hb)).mono fun _ h ↦ h.imp_left fun ⟨a, b, c, d⟩ ↦ ⟨a, b, PoolInitPost.up hb hm.1 c, d⟩
  · obtain ⟨n, h1, h2⟩ := poolInit_along ht hbase hent.1 hent.2.1 hent.2.2 hb hp0 hp1 hp hP H hS hS' hmal hre hpos hmc hcxa htls hplt
    exact ⟨n, h1, h2.resolve_left (hret n h1)⟩

end

end ProverX64V3Clmul.DispKit

#guard_axioms ProverX64V3Clmul.DispKit.poolInitIn_on
