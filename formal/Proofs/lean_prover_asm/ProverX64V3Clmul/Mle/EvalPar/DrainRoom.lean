module

public import ProverAsm.Runtime.LibcWitness.DispatchRoom
public import ProverX64V3Clmul.Pool.MleEvalPar.Job
public import ProverX64V3Clmul.Pool.MleEvalPar.Local
import ProverAsm.Heavy

/-!
# `mle_eval_par`'s dispatch on a host of the witness's library, with the room of the heap

`mleDrain_host`: on a host that places the library, the dispatch of `mle_eval_par` meets `MleDrain` at each runtime
whose
invariant names the dispatcher's block of thread-local storage. Its claims allocate nothing, so the runtime can say how
much room the heap has. `drain` is the library's stand-in there: one claim of all tasks on the caller's thread.
-/

namespace ProverX64V3Clmul.Mle.EvalPar

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverX64V3Clmul.Pool.MleEvalPar

public section

/-- **`MleDrain` on a host of the library**, from the placed trampoline and row evaluation. -/
theorem mleDrain_host [Host] {k kt kE S S' : Nat} {lt lo lp : Option String}
    (hp : NativeRustcX64.Placed (libcOf { topology := lt, once := lo, pool := lp }) k)
    (hno : (libcOf { topology := lt, once := lo, pool := lp }).all noZmmsDf = true) (hfx : ∀ S, FutexWakeSpec S)
    (hpT : NativeRustcX64.Placed ProverX64V3Clmul.Pool.Closure0Closure1.code kt)
    (hpE : NativeRustcX64.Placed ProverX64V3Clmul.Field.MleEvalParClosure0.code kE) {rt : Runtime} {tb : BitVec 64}
    (htb : ∀ σ d, rt.Inv σ d → σ.tls 0 = tb) (htls : TlsGetAddrSpec rt S' tb) (hplt : PltJmp "__tls_get_addr")
    (hS' : 24 ≤ S') (hS : S' + 152 ≤ S) (cell : BitVec 64) (off : Nat) : MleDrain rt S cell off :=
  fun y σ tbs lines vt wp o m slot priv out J₀ I stop hrows hA hinv hcell hJ hnw => by
  have hT : 0 < y.T := by have := hA.there.two; omega
  have e : tbs 0 = tb := (hA.tls 0 hT).2.2.2.2.1.symm.trans (htb _ _ hA.rtAt.1)
  refine dispatch_live hp hno hfx hA hrows
    (mle_jobSpec_live hpT htls hplt (by rw [← e]; exact hA.cellEq.symm) (by rw [hA.cellEq]; exact hnw 0 hT)
      (fun i hi => (hcell i hi).1) hS hpE hS' rfl)
    (fun _ h => mleJ_split h) (mle_folds hinv.ok hcell fun _ => mleR_notSlot hinv) hJ hinv

end

#guard_axioms ProverX64V3Clmul.Mle.EvalPar.mleDrain_host

end ProverX64V3Clmul.Mle.EvalPar
