import ProverX64V3Clmul.Mle.EvalPar.RowsOnceAt
import ProverAsm.Witness.Place.Stand
import ProverAsm.Heavy

/-!
# `mle_rows_once`'s contract premise on the joint host

`mle_rows_once` (`Mle/EvalPar/RowsOnce.lean`) takes `MleDrain`, what `mle_eval_par`'s site uses of `drain`'s contract, and
the premises of the call. On `Place.Stand.hostS` (the host of `Joint/Host.lean`), `MleDrain` holds for the witness's
runtime `wrt 64`, from `drain`'s contract in `stand_contracts` (`mleDrain_of`, with the site's trampoline and closure
placed), at a stack of 216 bytes for a claim. With the premises of the call it gives `mle_rows_once`'s conclusion.

**Open**: the premises of the call (`DispatchAt`, `MleInv`, the cell and job facts). `pool_path` establishes them at the
real call inside its proof, and no theorem exports them, so no state here meets them. The host's `drain` is the witness
library's stand-in, which runs every claim on the caller's thread (`Place/Stand.lean`).
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Witness
open ProverAsm.Witness.PlaceCells ProverAsm.Witness.Place.All ProverAsm.Witness.Place.Stand
open ProverX64V3Clmul.Pool.MleEvalPar ProverX64V3Clmul.Mle.EvalPar

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

/-- **`MleDrain` on the joint host**, for the witness's runtime and a claim's stack of 216 bytes. -/
theorem mleDrain_stand : MleDrain (wrt 64) 216 WarmProve.cellW (startOf cellsAt scratchDtpoffLabel) := by
  obtain ⟨_, hp⟩ := placedS_Pool_Closure0Closure1
  obtain ⟨_, hpE⟩ := placedS_Field_MleEvalParClosure0
  obtain ⟨-, hd, -⟩ := stand_contracts (B := 64) (S := 64) le_rfl 216
  exact mleDrain_of hp hpE (hd 216 (by decide) le_rfl) (S' := 64) le_rfl (by decide) (by decide)

/-- **`mle_rows_once` on the joint host**: from the premises of the pooled call, each live row is reduced by exactly one
claim. -/
example {y : MleLayout} {σ : RtState} {tbs : Nat → BitVec 64} {lines : Nat → BitVec 64 × Nat} {vt wp : BitVec 64}
    {o : MachineState} {m : MachineData} {slot priv : BitVec 64 → Prop} {out : Int64} {J₀ I stop : MachineState → Prop}
    (hrows : 0 < y.rows)
    (hD : DispatchAt (wrt 64) 216 y.T tbs (startOf cellsAt scratchDtpoffLabel) (mleJob y vt) WarmProve.cellW σ lines wp
      o m slot priv out J₀ I stop)
    (hinv : MleInv y m.dmem)
    (hcell : ∀ i < 8, ¬ y.Slots (WarmProve.cellW + BitVec.ofNat 64 i) ∧ ¬ MleR y (WarmProve.cellW + BitVec.ofNat 64 i))
    (hjob : ∀ stk mem, JobOk (dispOf (wrt 64) 216 y.T tbs (startOf cellsAt scratchDtpoffLabel) (mleJob y vt)
      WarmProve.cellW σ lines 0 m slot priv stop stk mem) (MleJob y) (fun _ ↦ MleR y) (slotW (mleV y)))
    (hnw : ∀ w < y.T, NoWrap (tbs w + addrOf workerIdDtpoffLabel) 8) :
    Eventually (step1 Host.exe) (fun st ↦ stop st ∨ st.pc = out ∧ ∃ cs : List Claim,
      (∀ j < y.rows, ∃ k ∈ cs, k.start ≤ j ∧ j < k.stop ∧ ∀ k' ∈ cs, k'.start ≤ j → j < k'.stop → k' = k) ∧
      (∀ k ∈ cs, k.worker < y.T) ∧
      SameOutside (runClaims (mleEff (mleEv y) y) cs m.dmem) st.data.dmem
        (fun q ↦ DrainFrame 216 σ y.T lines m q ∨ LateFree σ wp y.T tbs q)) o :=
  mle_rows_once mleDrain_stand hrows hD hinv hcell hjob hnw

/-- **`mle_rows_once_at` on the joint host**: at `mle_eval_par`'s call of `drain`, with the dispatcher's cell and `SCRATCH`'s
offset the host's and `MleDrain` from `mleDrain_stand`, each live row is reduced by exactly one claim. Open: `pool_path`'s
premises at the entry. -/
example {k S Sc : Nat} {σ : RtState} {X : Mle.FillTab.Disp} {lines : Nat → BitVec 64 × Nat} {m0 : MachineData}
    {table : List LeanVM.Parameters.K} {pt : List LeanVM.Parameters.E}
    (hx : X.cell = WarmProve.cellW) (ho : X.off = startOf cellsAt scratchDtpoffLabel)
    (hp : Placed ProverX64V3Clmul.Field.MultilinearMleEvalPar.code k) (hSd : 216 + drainFrame ≤ Sc)
    (hb0 : Base (wrt 64) S Sc σ X lines m0) (he : Ent (wrt 64) S Sc σ X lines m0 table pt) (hj : EntJ S σ X lines m0)
    (E : EntryOk (wrt 64) S σ X.T X.p X.wp X.cell ⟨X.tbs, X.off, lines⟩ []
      (addrOf ProverAsm.Statement.Commit.X64.mleEvalVtableLabel) m0)
    (hro : ∀ q, InRange (addrOf mleConst) 16 q ∨
      InRange (addrOf mleTlsIndex) 16 q → ¬ PoolBytes σ X.T X.p X.wp X.cell X.tbs m0.dmem q)
    {σc : RtState} {linesc : Nat → BitVec 64 × Nat} {p hi sl : BitVec 64} {dz : DataMem} {st : MachineState}
    (hT : 2 ≤ X.T) (h : AtGo 220 k (wrt 64) S σ X lines m0 σc linesc pt table.length p hi sl dz st) :
    Eventually (step1 Host.exe) (fun st3 ↦ st3.pc = Host.addrOf (k + 280) ∧ ∃ (m : MachineData) (cs : List Claim),
      rspOf m = Mle.EvalPar.fb m0 ∧
      (∀ j < (mleY m0 pt table.length p hi sl X.T).rows,
        ∃ c ∈ cs, c.start ≤ j ∧ j < c.stop ∧ ∀ c' ∈ cs, c'.start ≤ j → j < c'.stop → c' = c) ∧
      (∀ c ∈ cs, c.worker < (mleY m0 pt table.length p hi sl X.T).T) ∧
      SameOutside (runClaims (mleEff (mleEv (mleY m0 pt table.length p hi sl X.T)) (mleY m0 pt table.length p hi sl X.T))
          cs m.dmem) st3.data.dmem
        (fun q ↦ DrainFrame 216 σc (mleY m0 pt table.length p hi sl X.T).T linesc m q ∨
          LateFree σc X.wp (mleY m0 pt table.length p hi sl X.T).T X.tbs q)) st :=
  mle_rows_once_at hp (by rw [hx, ho]; exact mleDrain_stand) (by decide) hSd hb0 he hj E hro hT h

#guard_axioms mleDrain_stand

end ProverX64V3Clmul.Runtime.Witness.Joint
