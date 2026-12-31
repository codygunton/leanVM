import ProverX64V3Clmul.Mle.EvalPar.RowsOnce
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

#guard_axioms mleDrain_stand

end ProverX64V3Clmul.Runtime.Witness.Joint
