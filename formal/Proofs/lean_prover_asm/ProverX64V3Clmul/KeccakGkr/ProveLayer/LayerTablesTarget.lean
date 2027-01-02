import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Last
import ProverAsm.Heavy

/-!
# C9.14: the rounds over the table, and the whole of `prove_layer`

`JoinedLayerTables` is the row's text, on the entry and the cuts of `Rows/Layer.lean`. It is `Rows.LayerTablesAndPass`, written out, with the table in the power basis at each round's cut (`TableHeld`); the callers of `prove_layer` take `LayerTablesAndPass`. An example of its premises, with two threads, is `layer_skip_two`
(`Runtime/Witness/Joint/States`).
-/

namespace Deployment.C9.Target

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove.Cut (Held VecHeld)
open ProverAsm.Statement.Bus (EsAt)
open ProverAsm.Model.KeccakGkr.Stage
open LeanVM.Prover.KeccakGkr (layerProve)
open ProverX64V3Clmul.KeccakGkr.Prove (drive ProveLayerPost)
open ProverX64V3Clmul.KeccakGkr.Rows
open ProverX64V3Clmul.KeccakGkr.ProveLayer.Join (TableHeld)

/-- **C9.14, the rounds over the table, and the whole layer** (`prover.rs`): from the entry of `prove_layer` to three cuts.

*After each round over the table*: for each round `r` from the fifth to the last, at the return of its `bind`, the machine holds the specification's state after `r + 1` rounds (`layerAt (r + 1)`), as in C9.13: the transcript with
the messages, the challenges in the order of the draws, and the claim's value. Whether the message came from a pass over the table, or from the pass before it, is not visible in the state. The table is there in the power basis, with the padding rows that stand for the rows past the written ones (`TableHeld`): the specification's packs at this round are its rows, folded at the last one or two challenges.

*The table's last row* (block 783): all rounds are done, and the one row that is left is in the standard basis, 1600 scalars, in a held block whose address is at 464. It is the specification's row at the whole point.

*The return*: the contract's postcondition (`ProveLayerPost`) for the specification's layer. The next claim is at the result, in blocks of its own, and the transcript has the layer. So `prove_layer` has its contract, with a refused
allocation as its one other end (`layerReturn_contract`). -/
def JoinedLayerTables [Host] (rt : Runtime) (S0 Sw : Nat) (tb cell : BitVec 64) (off : Nat) : Prop :=
  (∀ r, 4 ≤ r → FromLayer rt S0 Sw tb cell off fun k S a d m0 st ↦ r < a.claim.point.length → st.pc = Host.addrOf (k + tableBound) ∧ ∃ σ' lines own x sp pf, LayerKept rt S tb a m0 σ' lines own st.data ∧
    drive (a.at_ d (r + 1)) a.sponge a.proof = some (x, sp, pf) ∧ LayerTranscript own σ' a m0 sp pf st.data ∧ RoundHeld own a m0 x st.data ∧ TableHeld a m0 x st.data) ∧
  (FromLayer rt S0 Sw tb cell off fun _ S a d m0 st ↦ st.pc = Kraken.label! ".LProverProveLayer_783" ∧ ∃ σ' lines own x sp pf, LayerKept rt S tb a m0 σ' lines own st.data ∧
    drive (a.at_ d a.claim.point.length) a.sponge a.proof = some (x, sp, pf) ∧ LayerTranscript own σ' a m0 sp pf st.data ∧ VecHeld own st.data.dmem (lf m0 1432) x.rs ∧
    ∃ row : BitVec 64, WordAt st.data.dmem (lf m0 464) 8 row.toNat ∧ Held own row 38400 ∧ EsAt st.data.dmem row x.row) ∧
  FromLayer rt S0 Sw tb cell off fun _ S a _ m0 st ↦ st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
    ProveLayerPost rt S a.σ a.X a.lines (fun _ ↦ layerProve a.word (packLog a.steps)) a.witness a.claim a.table a.pads a.sponge a.proof a.openings a.heap m0 st.data

theorem JoinedLayerTables_holds [Host] {rt : Runtime} {S0 Sw : Nat} {tb cell : BitVec 64} {off : Nat} : JoinedLayerTables rt S0 Sw tb cell off :=
  ⟨fun _ h4 ↦ ProverX64V3Clmul.KeccakGkr.ProveLayer.Join.rounds_tables h4, (ProverX64V3Clmul.KeccakGkr.ProveLayer.Join.layer_tables_of ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Finish.last_stretch).2⟩

end Deployment.C9.Target

#guard_axioms Deployment.C9.Target.JoinedLayerTables_holds
