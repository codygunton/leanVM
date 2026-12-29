module

public import ProverAsm.Contract.Prove.WarmFacts
public import ProverAsm.Contract.Prove.ToExecution
public import ProverAsm.Contract.Prove.ReadyNames
import ProverAsm.Heavy

/-!
# The two facts on `cpu::prove`'s run to directive 118

- `PoolFacts`: `At118.tls_fixed` and `At118.thread_off` at a state, for each choice of the pool's names that meets `PoolReady` there. A state fixes the
  names (`poolFacts_names`), so a caller that has the pool ready by other means can use them.
- `sharedEntry_to_118`: from `prove_execution`'s entry in `cpu::prove`'s run (`SharedEntry`, the body of the `AtExecution` that
  `prove_to_execution` ends in) to 118 with `PoolFacts`.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout ProverAsm.Contract.Bus.Callees
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End (HeapBlock)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverX64V3Clmul.Shim.ProveExec (hF LayoutPre HeadRepr)
open LeanVM LeanVM.Prover

@[expose] public section

/-- **Where the pool's threads are**, at the state `m` with the runtime at `σ`, for each choice of the pool's names. -/
def PoolFacts [Kraken.Labels] (σ : RtState) (off : Nat) (m : MachineData) : Prop :=
  ∀ T pool wp cell (sc : Scratches), sc.off = off → PoolReady σ T pool wp cell sc m.dmem →
    (∀ i < T, ∀ q, TlsByte sc i q → ¬ InRegions proveImage.fixed q) ∧
    (2 ≤ T → ProverAsm.Runtime.WordAt m.dmem (onceAddr wp 0) 4 0 →
      RegionsApart [(threadOf m.dmem wp 0, threadBytes)] (buildReads proveBuildLoc m))

end

public section

/-- **The facts at one choice of the names are the facts at each.** -/
theorem poolFacts_names [Kraken.Labels] {σ : RtState} {cell : BitVec 64} {off T : Nat} {m : MachineData} {pool wp : BitVec 64} {sc : Scratches}
    (ho : sc.off = off) (hP : PoolReady σ T pool wp cell sc m.dmem) (h1 : ∀ i < T, ∀ q, TlsByte sc i q → ¬ InRegions proveImage.fixed q)
    (h2 : 2 ≤ T → ProverAsm.Runtime.WordAt m.dmem (onceAddr wp 0) 4 0 →
      RegionsApart [(threadOf m.dmem wp 0, threadBytes)] (buildReads proveBuildLoc m)) : PoolFacts σ off m := by
  intro T' pool' wp' cell' sc' ho' hP'
  obtain rfl := topologyAt_unique hP.1.1 hP'.1.1
  refine ⟨fun i hi q hq ↦ h1 i hi q ?_, fun hT ↦ ?_⟩
  · have e : sc'.tbs i = sc.tbs i := (hP'.1.2.2.2.1 i hi).2.2.2.2.1.symm.trans (hP.1.2.2.2.1 i hi).2.2.2.2.1
    unfold TlsByte ThreadWord at hq ⊢
    rwa [e, ho', ← ho] at hq
  · have a := (hP.1.2.1 hT).pool
    have a' := (hP'.1.2.1 hT).pool
    obtain rfl : pool' = pool := BitVec.eq_of_toNat_eq (a'.1.2.symm.trans a.1.2)
    obtain rfl : wp' = wp := BitVec.eq_of_toNat_eq (a'.2.2.2.2.2.2.2.1.2.symm.trans a.2.2.2.2.2.2.2.1.2)
    exact h2 hT

/-- **From `prove_execution`'s entry in `cpu::prove`'s run to directive 118**, for a pool that is set up at the entry: the state there has `PoolFacts`.
`prove_to_execution` ends in `h` (the body of `AtExecution`) and `hsh`; the other premises are `front_run`'s, at the same entry. -/
theorem sharedEntry_to_118 [Host] {Trace Block : Type} {C : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes Trace Block)}
    {XR : ExecRepr Trace Block} {rt : Runtime} {tb cell : BitVec 64} {off So S k k2 Sf Sl ρ : Nat} {σs σ0 σ : RtState} {ms m0 mx : MachineData}
    {H0 H : BitVec 64 → Prop} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock}
    {e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes Trace Block)} {ks : ProverAsm.Model.Orch.Blocks}
    (h : SharedEntry XR rt tb cell off σs ms (fun p ↦ callMine So m0 p ∨ HeldMem σ0 H0 p) σ0 m0 (S + hF.P + 8) σ H x program bl e ks ebl kbl ρ mx)
    (hsh : SharedCall shimRepr tb cell off σs ms H0 So σ0 program bl m0) (hpool : ¬ PoolUninit mx.dmem)
    (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) (hp2 : Placed ProverX64V3Clmul.Shim.Drop.Trace.code1.code k2)
    (hdk : NativeRustcX64.DfKept) (hSf : Sf + 48 ≤ S) (hfree : FreeSpec rt Sf) (hX : HeadRepr XR) (hSl : Sl ≤ S) (hlo : LayoutOfFormatSpec rt Sl)
    (hL : LayoutPre (S + hF.P + 8) σ mx) (hM : LateCaller σ mx) :
    ∃ T pool wp sc, WarmBase σ mx tb off (S + hF.P + 8) 0 (fun _ ↦ False) 0 0 T pool wp cell sc ∧
      Eventually (step1 Host.exe) (fun st ↦
        (st.pc = Host.addrOf (k + 118) ∧ ∃ d σ1,
          At118 rt (warmHold σ tb T pool wp sc mx.dmem) mx (S + 8) σ T pool wp cell tb sc mx d σ1 st.data ∧ PoolFacts σ1 off st.data) ∨
        FrontErr (warmHold σ tb T pool wp sc mx.dmem) C rt S k σ x program e ks ebl kbl ρ mx st ∨ AtStop st) ⟨mx, Host.addrOf k⟩ := by
  obtain ⟨T, pool, wp, sc, W, hT, hH⟩ := warmBase_entry h hsh.image hsh.writes hsh.hole hpool
  refine ⟨T, pool, wp, sc, W, (front_run (C := C) W hT hH.1.1.1.2.2.1 hp hp2 hdk hSf hfree hX hSl hlo hH hL hM).mono
    fun st hs ↦ hs.imp_left fun ⟨hpc, d, σ1, h1⟩ ↦ ⟨hpc, d, σ1, h1, ?_⟩⟩
  exact poolFacts_names W.offEq h1.warm.ready W.tls_fixed (h1.thread_off W hX hH)

end

#guard_axioms poolFacts_names
#guard_axioms sharedEntry_to_118

end ProverAsm.Contract.Prove.EntryImage
