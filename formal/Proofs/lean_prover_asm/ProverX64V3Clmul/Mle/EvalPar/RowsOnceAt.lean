module

public import ProverX64V3Clmul.Mle.EvalPar.PoolJoin
public import ProverX64V3Clmul.Mle.EvalPar.RowsOnce
import ProverAsm.Heavy

/-!
# `mle_eval_par`'s pooled reduction at its call: each live row is reduced exactly once

`mle_rows_once_at`: from `POOL`'s test in `mle_eval_par` (directive 220, `AtGo`) with two threads, under `pool_path`'s
premises, the run reaches the end of the site's wait (directive 280), where there is a list of claims in which every live
row is reduced by exactly one claim, each run by one of the workers, and memory is those claims' reductions from the call of
`drain`'s, outside `drain`'s frame and what the pool's threads may write. The call's premises are those that
`pool_dispatch` establishes at the real call (`PoolCall`); `mle_rows_once` gives the rest.

**Open**: `pool_path`'s own premises at `mle_eval_par`'s entry (`Base`, `Ent`, `EntJ`, `EntryOk`, the read-only bytes `hro`,
`AtGo 220`), which `mleEvalPar_spec_libc` derives from its precondition, and `MleDrain`, from `drain`'s contract
(`mleDrain_of`; `Runtime/Witness/Joint/RowsOnce.lean` on the joint host).
-/

namespace ProverX64V3Clmul.Mle.EvalPar

open NativeRustcX64 LeanVM.Parameters ProverX64V3Clmul.Runtime
open ProverAsm.Runtime hiding Disp
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Mle.FillTab (Disp)
open ProverX64V3Clmul.Pool.MleEvalPar (MleR MleJob mleV MleDrain)
open ProverX64V3Clmul.Field.MultilinearMleEvalPar (code)

@[expose] public section

variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ : RtState} {X : Disp}
  {lines : Nat → BitVec 64 × Nat} {m0 : MachineData} {table : List K} {pt : List E}

/-- **The pooled reduction of `mle_eval_par`, at its call, reduces each live row exactly once.** From `POOL`'s test with two
threads, the run reaches the end of the site's wait (280) with `m` the call of `drain` and a list `cs` of claims: every live
row `j < y.rows` of the job `y` is reduced by exactly one claim of `cs`, every claim is run by one of the `y.T` workers, and
memory is `cs`'s reductions from `m`'s, outside `drain`'s frame and the bytes the pool's threads may write. -/
theorem mle_rows_once_at (hp : Placed code k) {Sd : Nat}
    (hd : MleDrain rt Sd X.cell X.off) (hbud : rt.budget ≤ Sd) (hSd : Sd + drainFrame ≤ Sc)
    (hb0 : Base rt S Sc σ X lines m0) (he : Ent rt S Sc σ X lines m0 table pt) (hj : EntJ S σ X lines m0)
    (E : EntryOk rt S σ X.T X.p X.wp X.cell ⟨X.tbs, X.off, lines⟩ [] (addrOf mleEvalVtableLabel) m0)
    (hro : ∀ q, InRange (addrOf mleConst) 16 q ∨ InRange (addrOf mleTlsIndex) 16 q →
      ¬ PoolBytes σ X.T X.p X.wp X.cell X.tbs m0.dmem q)
    {σc : RtState} {linesc : Nat → BitVec 64 × Nat} {p hi sl : BitVec 64} {dz : DataMem} {st : MachineState}
    (hT : 2 ≤ X.T) (h : AtGo 220 k rt S σ X lines m0 σc linesc pt table.length p hi sl dz st) :
    Eventually (step1 Host.exe) (fun st3 ↦ st3.pc = Host.addrOf (k + 280) ∧ ∃ (m : MachineData) (cs : List Claim),
      rspOf m = fb m0 ∧
      (∀ j < (mleY m0 pt table.length p hi sl X.T).rows,
        ∃ c ∈ cs, c.start ≤ j ∧ j < c.stop ∧ ∀ c' ∈ cs, c'.start ≤ j → j < c'.stop → c' = c) ∧
      (∀ c ∈ cs, c.worker < (mleY m0 pt table.length p hi sl X.T).T) ∧
      SameOutside (runClaims (mleEff (mleEv (mleY m0 pt table.length p hi sl X.T)) (mleY m0 pt table.length p hi sl X.T))
          cs m.dmem) st3.data.dmem
        (fun q ↦ DrainFrame Sd σc (mleY m0 pt table.length p hi sl X.T).T linesc m q ∨
          LateFree σc X.wp (mleY m0 pt table.length p hi sl X.T).T X.tbs q)) st := by
  obtain ⟨hS, -, -, -, -⟩ := hb0.geo
  unfold stackNeed at hS
  have hTd : Sd + drainFrame + 304 ≤ S := by omega
  refine Eventually.bind (pool_dispatch hp hbud hSd hb0 he hj E hro hT h) fun st0 ⟨m, P⟩ ↦ ?_
  obtain ⟨_, hDA⟩ := P.disp
  have hrows : 0 < (mleY m0 pt table.length p hi sl X.T).rows :=
    Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero he.len_ne) (Nat.dvd_of_mod_eq_zero he.dvd)) (Nat.two_pow_pos _)
  exact (mle_rows_once hd hrows hDA P.inv P.cellR
    (fun stk mem ↦ h.jobOk he hj hb0 hT E hro hTd P.rsp P.inv P.since P.site (fun _ h ↦ h.elim) _ stk mem) P.ids).mono
    fun _ h ↦ h.elim False.elim fun ⟨hpc, cs, h1, h2, h3⟩ ↦ ⟨hpc, m, cs, P.rsp, h1, h2, h3⟩

end

#guard_axioms mle_rows_once_at

end ProverX64V3Clmul.Mle.EvalPar
