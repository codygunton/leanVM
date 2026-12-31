module

public import ProverAsm.Runtime.X64.PoolInit.TurnPool
public import ProverX64V3Clmul.Runtime.AllocAbort
public import Bridge.ProverX64V3Clmul.Code.Isa.OnceCall
public import ProverX64V3Clmul.Runtime.DispKit.InitInvDef
import ProverAsm.Runtime.Mono
import ProverAsm.Runtime.X64.OnceCall
import ProverAsm.Runtime.X64.OnceRuns

/-!
# The pool's setup with named ends (x86-64)

`poolInitIn_named`: at every thread count the pinned setup returns, or its run reaches a state of `PoolEnd`:

- a failed allocation (`AllocAbort`);
- a refusal of the C library that the thread loop has seen (`TurnRefused`), which need not be a stop entry: the clean up and
  the message after it are pinned code of which nothing is said here;
- an end of a worker's own start, in `W`. The theorems exclude only what `W` excludes. The narrow set is `StartRefused`
  (`poolInitIn_start`): `pthread_setspecific` or `pthread_key_create` refused;
- the capacity overflow (`CapacityEnd`), only with a count of `threadCap` threads or more in `TOPOLOGY`.

`poolInit_few`: with fewer than `threadCap` threads the last is no end. The setup's contract says of the count `T` only
`T < 2 ^ 64`, so the bound is a clause of the call.

No other panic of the closure's code or of the loop's is an end, in particular not the one on an empty slot. For that `POOL` must
not be at the address `0` (`hP`), a fact of the linked image.

**Open**: the premises `SpawnExternal` (`TurnPool.lean`), `hP`, and in `poolInit_few` the bound. No premise about the code after
a refusal.
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Spawn
open ProverX64V3Clmul.Runtime (AllocAbort AllocAbort.of_alloc AllocAbort.of_raw)
open ProverX64V3Clmul.DispKit (PoolInitIn)

@[expose] public section

/-- **The capacity overflow with too many threads**: `TOPOLOGY` holds a count of at least `threadCap`. -/
def CapacityEnd [Kraken.Labels] (st : MachineState) : Prop :=
  st.pc = Kraken.label! capacityOverflowLabel ∧ ∃ T, threadCap ≤ T ∧ TopologyAt T st.data.dmem

/-- **The named ends of a setup with few threads**, its closure at `k`: a failed allocation, a refusal, or an end of a worker's
start, in `W`. -/
def FewEnd [Host] (k : Nat) (W : MachineState → Prop) (st : MachineState) : Prop :=
  AllocAbort st ∨ TurnRefused k st ∨ W st

/-- **The named ends of the setup.** -/
def PoolEnd [Host] (k : Nat) (W : MachineState → Prop) (st : MachineState) : Prop := FewEnd k W st ∨ CapacityEnd st

end

public section

variable [Host] {rt : Runtime} {Sc S0 k k0 k1 : Nat} {tb : BitVec 64} {off : Nat} {A : Attrs} {K : PthreadKeys} {Sw lib : Nat}
  {E W : MachineState → Prop}

/-- A failed allocation. -/
theorem allocAbort_of_stop {st : MachineState} (h : AllocStop st) : AllocAbort st :=
  h.elim .of_alloc fun h ↦ .of_raw h.1 h.2

/-- **The pinned `Once::call` for any set of ends.** -/
theorem onceCallOr_of_placed {S : Nat} (hp : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code k1) : OnceCallOr rt S E := by
  intro σ f P Q hcl m hPm
  have key := OnceWalk.onceCallState_spec (rt := rt) (S := S) hp E σ f P (fun m m1 m2 ↦ OnceReturn σ m m1 m2 ∧ Q m m1 m2)
    (fun m hP m1 hcb ↦ (hcl m hP m1 hcb.1).mono fun st hst ↦ hst.imp_left fun ⟨h1, h2, hret, hQ⟩ ↦
      ⟨h1, h2, ⟨0, hret.1, hret.2.1, fun p hp ↦ hret.2.2.1 p (hp.imp_left (·.1)), OnceWalk.state_kept hcb hret, hret.2.2.2⟩,
        hret, hQ⟩) m hPm
  refine key.mono fun st hst ↦ hst.imp_left fun ⟨h1, h2, hsv, hdf, hw3, hw0, hhk⟩ ↦ ⟨h1, h2, hsv, hdf, fun h3 ↦ ?_, hw0, hhk⟩
  obtain ⟨m1, m2, w, hcb, hsr, ⟨hret, hQ⟩, hk, hw, hs⟩ := hw3 h3
  obtain rfl : w = 0 := hsr.2.2.2.1.2.symm.trans (OnceWalk.state_kept hcb hret).2
  exact ⟨m1, m2, hcb.1, hret, hQ, hk, hw, hs⟩

/-- **The pinned `Once::call` with what follows its closure and itself.** -/
theorem onceCallThen_of_placed {S : Nat} (hp : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code k1) : OnceCallThen rt S E := by
  intro σ f Q m hpre hcl hX
  refine OnceWalk.onceCallCont_spec hp E σ f m hpre (fun v h1 h2 ⟨hsv, hdf, hw3, hw0, hhk⟩ ↦ hX v ⟨h1, h2, hsv, hdf, fun h ↦ ?_, hw0, hhk⟩) fun m1 hcb hback ↦
    hcl m1 hcb.1 fun st ⟨h1, h2, hret, hQ⟩ ↦ hback st h1 h2 ⟨0, hret.1, hret.2.1, fun p hp ↦ hret.2.2.1 p (hp.imp_left (·.1)), OnceWalk.state_kept hcb hret, hret.2.2.2⟩ E
      fun v g1 g2 ⟨hsv, hdf, hw3, hw0, hhk⟩ ↦ hX v ⟨g1, g2, hsv, hdf, fun h ↦ ?_, hw0, hhk⟩
  · obtain ⟨_, _, _, -, -, h, -⟩ := hw3 h
    exact h.elim
  · obtain ⟨a, c, w, hcb', hsr, ⟨ha, hc⟩, hk, hw, hs⟩ := hw3 h
    subst ha hc
    obtain rfl : w = 0 := hsr.2.2.2.1.2.symm.trans (OnceWalk.state_kept hcb' hret).2
    exact ⟨_, _, hcb'.1, hret, hQ, hk, hw, hs⟩

/-- **The setup at `T` threads, its ends in any `E`** with a failed allocation, a refusal, an end of a worker's start, and the
capacity overflow if `T` is that large. -/
theorem poolInit_named_or (hp0 : NativeRustcX64.Placed ProverX64V3Clmul.Pool.ParallelPoolClosure0.code k0)
    (hp1 : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code k1) (hp : LoopPlaced k) (hP : addrOf poolLabel ≠ 0)
    (H : SpawnExternal rt Sc S0 off A K Sw lib W) (hS : S0 + 400 ≤ Sc) (hS' : 416 ≤ Sc) (hmal : MallocSpec rt S0)
    (hre : ReallocSpec rt S0) (hpos : PosixMemalignSpec rt Sc) (hmc : MemcpySpec rt S0) (hcxa : CxaThreadAtexitSpec rt S0)
    (htls : TlsGetAddrSpec rt Sc tb) (hplt : PltJmp "__tls_get_addr") (hE : ∀ st, FewEnd k W st → E st) (T : Nat)
    (hcap : threadCap ≤ T → ∀ st, CapacityEnd st → E st) (σ : RtState) :
    Fmt.SpecOr (step1 Host.exe) E (Kraken.label! poolInitLabel) (PoolInitPre rt (initStack Sc) σ T tb off)
      (fun m m' ↦ (∃ σ' p wp, Runtime.PoolInitPost rt (initStack Sc) off σ T m m' σ' p wp) ∧ m'.df = false) := by
  intro m h
  obtain rfl : σ.tls 0 = tb := h.2.1
  refine poolInit_or hp0 hp.closure (onceCallOr_of_placed hp1) (hmal.up (S' := Sc) (by omega)) hpos htls hplt
    { alloc := fun st h ↦ hE st (.inl (allocAbort_of_stop h)), empty := fun h ↦ absurd h hP
      cap := fun hT st h1 h2 ↦ hcap hT st ⟨h1, T, hT, h2⟩ } (fun hT2 ↦ ?_) σ m h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h15, -⟩ := h
  have hturn := spawnTurn_named hp H hS hS' hmal hre hmc hcxa (h15 hT2).1 (tb := σ.tls 0)
  exact fun σ1 c P T' m1 p wp a b i c1 c2 σ2 tbs st c3 c4 ↦ (hturn σ1 c P T' m1 p wp a b i c1 c2 σ2 tbs st c3 c4).mono fun _ h' ↦
    h'.imp_right fun h' ↦ hE _ (h'.imp_left allocAbort_of_stop)

/-- **`POOL`'s setup returns or is at a named end**, at every thread count. -/
theorem poolInitIn_named (hp0 : NativeRustcX64.Placed ProverX64V3Clmul.Pool.ParallelPoolClosure0.code k0)
    (hp1 : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code k1) (hp : LoopPlaced k) (hP : addrOf poolLabel ≠ 0)
    (H : SpawnExternal rt Sc S0 off A K Sw lib W) (hS : S0 + 400 ≤ Sc) (hS' : 416 ≤ Sc) (hmal : MallocSpec rt S0)
    (hre : ReallocSpec rt S0) (hpos : PosixMemalignSpec rt Sc) (hmc : MemcpySpec rt S0) (hcxa : CxaThreadAtexitSpec rt S0)
    (htls : TlsGetAddrSpec rt Sc tb) (hplt : PltJmp "__tls_get_addr") : PoolInitIn (PoolEnd k W) rt (initStack Sc) tb off :=
  fun σ T ↦ poolInit_named_or hp0 hp1 hp hP H hS hS' hmal hre hpos hmc hcxa htls hplt (fun _ ↦ .inl) T (fun _ _ ↦ .inr) σ

/-- **`POOL`'s setup returns or is at a named end**, those of a worker's start being the two refusals of the C library. -/
theorem poolInitIn_start (hp0 : NativeRustcX64.Placed ProverX64V3Clmul.Pool.ParallelPoolClosure0.code k0)
    (hp1 : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code k1) (hp : LoopPlaced k) (hP : addrOf poolLabel ≠ 0)
    (H : SpawnExternal rt Sc S0 off A K Sw lib StartRefused) (hS : S0 + 400 ≤ Sc) (hS' : 416 ≤ Sc) (hmal : MallocSpec rt S0)
    (hre : ReallocSpec rt S0) (hpos : PosixMemalignSpec rt Sc) (hmc : MemcpySpec rt S0) (hcxa : CxaThreadAtexitSpec rt S0)
    (htls : TlsGetAddrSpec rt Sc tb) (hplt : PltJmp "__tls_get_addr") :
    PoolInitIn (PoolEnd k StartRefused) rt (initStack Sc) tb off :=
  poolInitIn_named hp0 hp1 hp hP H hS hS' hmal hre hpos hmc hcxa htls hplt

/-- **With fewer than `threadCap` threads** the ends are a failed allocation, a refusal and an end of a worker's start: no capacity
overflow and no panic of the setup's own code. -/
theorem poolInit_few (hp0 : NativeRustcX64.Placed ProverX64V3Clmul.Pool.ParallelPoolClosure0.code k0)
    (hp1 : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code k1) (hp : LoopPlaced k) (hP : addrOf poolLabel ≠ 0)
    (H : SpawnExternal rt Sc S0 off A K Sw lib W) (hS : S0 + 400 ≤ Sc) (hS' : 416 ≤ Sc) (hmal : MallocSpec rt S0)
    (hre : ReallocSpec rt S0) (hpos : PosixMemalignSpec rt Sc) (hmc : MemcpySpec rt S0) (hcxa : CxaThreadAtexitSpec rt S0)
    (htls : TlsGetAddrSpec rt Sc tb) (hplt : PltJmp "__tls_get_addr") {T : Nat} (hT : T < threadCap) (σ : RtState) :
    Fmt.SpecOr (step1 Host.exe) (FewEnd k W) (Kraken.label! poolInitLabel) (PoolInitPre rt (initStack Sc) σ T tb off)
      (fun m m' ↦ (∃ σ' p wp, Runtime.PoolInitPost rt (initStack Sc) off σ T m m' σ' p wp) ∧ m'.df = false) :=
  poolInit_named_or hp0 hp1 hp hP H hS hS' hmal hre hpos hmc hcxa htls hplt (fun _ ↦ id) T (fun h ↦ absurd h (Nat.not_le.mpr hT)) σ

end

#guard_axioms poolInitIn_named
#guard_axioms poolInitIn_start
#guard_axioms poolInit_few

end ProverAsm.Runtime.X64.PoolInit
