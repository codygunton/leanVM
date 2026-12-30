module

public import ProverAsm.Runtime.LibcWitness.Pinned.WithPool
public import ProverAsm.Witness.WarmProve
import ProverAsm.Heavy

/-!
# The premise of a second call, with the runtime's contracts

`WarmProve` has one state `mW` with all clauses of `WarmPre` but `RuntimeContracts`. Here the runtime is that of a
process that has its pool (`pooled`): the state meets its invariant, because worker `1` exists, and
`runtime_withPool` gives its contracts. So `warm_pre` is the whole `WarmPre`, from the contract of `TOPOLOGY`'s setup.

**What this shows, and what it does not.** It is conditional: IF the contract of `TOPOLOGY`'s setup holds at the stack
that `warm_pre` names, the premises of a second call hold together: warm calls only. No witness of it is supplied here. The
contract of `POOL`'s setup is empty for this runtime, so this is no witness for a first call. It does not say that a run
goes from a first entry to `mW`, nor that the second call returns: an end theorem says only that it returns with the
right bytes or stops. The proof of `drain`'s contract here is for one thread, and in `mW` the pool has a second thread
that has not started.
-/

namespace ProverAsm.Witness.WarmProve

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul
open ProverAsm.Runtime.LibcWitness (wrt libcOf Names tlsBase cContracts runtime_withPool)
open ProverAsm.Runtime.LibcWitness.Two (End σ2 tbE pE wE)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.EntryProve
open ProverAsm.Witness.EntryLoaded (argR stackE wInput retE)

public section

theorem worker_exists : σ2.tls 1 ≠ 0 := show tbE 1 ≠ 0 by decide

variable [Host] [End] {G C : Label → Nat}

/-- **The premise of a second call holds**, with the pool set up with two threads, for the runtime of a process that has
its pool, if its contracts hold. -/
theorem warm_pre_of (hF : HostFacts G C) (hT : ThreadFacts C) {Sw : Nat} (hf : RuntimeFits (wrt 64) 64)
    (hc : RuntimeContracts (pooled (wrt 64)) 64 Sw tbP cellW (C scratchDtpoffLabel))
    (hc0 : LibcWitness.CContracts (wrt 64) 64 tbP) :
    WarmPre proveImageAll 64 Sw stackE 1 wInput argR 0#64 0 (mW G C) retE (pooled (wrt 64)) σ2 tbP cellW
      (C scratchDtpoffLabel) (memW G C) (.warm 2 pE wE (scW C)) :=
  let h := warm_clauses hF hT hf hc0
  { entry := ⟨h.input, h.output, h.stack, h.align, h.df, h.ret,
      ⟨pooled (wrt 64), σ2, tbP, cellW, _, hc, h.pre.withPool worker_exists, rfl⟩, h.areas, h.outp, h.buffer, h.hole⟩
    contracts := hc
    image := h.image
    ready := h.ready
    safe := h.safe
    apart := h.apart
    pool := h.pool
    poolMem := h.poolMem }

/-- **The premise of a second call holds beside the pinned code**, from the contract of `TOPOLOGY`'s setup. Warm calls
only: the contract of `POOL`'s setup is empty for this runtime. -/
theorem warm_pre (hF : HostFacts G C) (hT : ThreadFacts C) {k kc ks ko kd : Nat} {N : Names}
    (hp : NativeRustcX64.Placed (libcOf N) k) (hno : (libcOf N).all noZmmsDf = true)
    (hc : NativeRustcX64.Placed Common.Memcpy.code kc) (hs : NativeRustcX64.Placed Common.Memset.code ks)
    (ho : NativeRustcX64.Placed Isa.OnceCall.code ko) (hd : NativeRustcX64.Placed Pool.ParallelDrain.code kd)
    (htn : NoWrap (addrOf topologyLabel) topoBytes) (hf : RuntimeFits (wrt 64) 64)
    (hS : TopologyInitSpec (wrt 64) 64 tbP) (Sw : Nat)
    (hplt : PltJmp "__tls_get_addr" := by library_stub) :
    WarmPre proveImageAll 64 Sw stackE 1 wInput argR 0#64 0 (mW G C) retE (pooled (wrt 64)) σ2 tbP cellW
      (C scratchDtpoffLabel) (memW G C) (.warm 2 pE wE (scW C)) :=
  warm_pre_of hF hT hf (runtime_withPool hp hno hc hs ho hd htn hf hS Sw) (cContracts hp hno hc hs)

end

#guard_axioms warm_pre

end ProverAsm.Witness.WarmProve
