module

import ProverAsm.Heavy
public import ProverX64V3Clmul.Mle.FillTab.Inline
public import ProverX64V3Clmul.Mle.FillTab.PoolJoin

/-!
# `fill_eq_table`'s contract from its parts (x86-64)

`fill_spec`: by strong induction on `r`'s length, the entry (`head`), `low` (`low_spec`), `high` and
the recursive call (`high_spec`), the rows (`rows_spec`), `IN_TASK` (`task_spec`), and the inline
path (`inline_path`) or the pool's path (`pool_path`), give `FillTabSpec`.
-/

namespace ProverX64V3Clmul.Mle.FillTab

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Runtime
  ProverX64V3Clmul.Field.MultilinearFillEqTable

public section

variable [Host] {k kf kt : Nat} {rt : Runtime} {Sc : Nat} {X : Disp}

/-- **`fill_eq_table`'s contract**, under the callees' contracts: `malloc`, `free`,
`__tls_get_addr`, the futex wake (`Sw` bytes of stack), the pool's `drain` (`Sd` bytes, stopping only
on an allocation failure: `DrainStopsAlloc`, TEMPORARY until decision 14(c) restates the pool's
contracts) and the dispatch's trampoline. `hT32`, fewer than `2^32` threads, is TEMPORARY:
`TopologyAt`'s `T < 2 ^ 32` (b-topo32 3e6cc7daff); at that merge it is deleted, `rows_spec` taking
it from `TopologyAt.lt`. -/
theorem fill_spec (hp : Placed code k)
    (hpF : Placed Field.MultilinearFillEqDoubling.code kf)
    (hpT : Placed ProverX64V3Clmul.Pool.Closure0Closure02.code kt) (hdk : DfKept)
    (hmal : MallocSpec rt Sc) (hfree : FreeSpec rt Sc) (htls : TlsGetAddrSpec rt Sc X.tb)
    (hplt : Kraken.label! "__tls_get_addr@PLT" = Kraken.label! "__tls_get_addr")
    {Sd Sw : Nat} (hd : DrainStopsAlloc rt Sd X.cell X.off) (hSd : Sd + drainFrame ≤ Sc)
    (h24 : 24 ≤ Sd) (hwake : FutexWakeSpec Sw) (hSw : Sw ≤ Sc) (hT32 : X.T < 2 ^ 32) :
    FillTabSpec rt Sc X := by
  intro S σ lines r
  induction hn : r.length using Nat.strong_induction_on generalizing S σ lines r with
  | _ n ih =>
  intro m0 hpre
  have ih' : ∀ S' σ' lines' (r' : List E), r'.length < r.length →
      ProverAsm.Statement.SpecOrAlloc (Kraken.label! entryLabel) (FillTabPre rt S' Sc σ' X lines' r')
        (FillTabPost rt S' σ' X lines' r') := fun S' σ' lines' r' hlt ↦
    ih r'.length (hn ▸ hlt) S' σ' lines' r' rfl
  exact head hp hpF hdk hpre fun st h ↦
    low_spec hp hpF hdk hmal hpre h fun st σc lo h ↦
      high_spec hp hmal hpre ih' h fun st σc linesc hi h ↦
        rows_spec hp htls hT32 hplt hpre h fun st σc linesc R h ↦
          task_spec hp hpre h (fun st' h' ↦ inline_path hp hpT hdk hfree hpre h')
            fun st' _ hT h' ↦ pool_path hp hpT hdk hfree hd hSd h24 hwake hSw hpre hT h'

end

#guard_axioms ProverX64V3Clmul.Mle.FillTab.fill_spec

end ProverX64V3Clmul.Mle.FillTab
