import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Row
import ProverAsm.Heavy

/-!
# C9.13: the product polynomial and the skip rounds of `prove_layer`

`JoinedLayerSkip` is the row's text, on the entry and the cuts of `Rows/Layer.lean`. An example of its premises, with two threads, is `layer_rows_two` and `layer_skip_two` (`Runtime/Witness/Joint/States`).
-/

namespace Deployment.C9.Target

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Model.KeccakGkr.Stage
open ProverX64V3Clmul.KeccakGkr.Prove (drive)
open ProverX64V3Clmul.KeccakGkr.Rows

/-- **C9.13, the product polynomial and the skip rounds** (`prover.rs`): from the entry of `prove_layer` to two cuts.

*The product is sent* (the return of the 47th `add_scalar`): the transcript has the specification's 47 coefficients for the layer's masks, and no challenge is drawn after them (`layerSent`). So the point `s`,
which the code draws next, depends on all of them.

*The skip rounds are done* (block 375): `s` is drawn and four rounds over the packs of a group are done, from sums of bit products. There the machine holds the specification's state (`layerAt 4`): the
transcript with the four messages, the four challenges in the order of the draws, and the claim's value, which is the last message's polynomial at the last challenge (`value_round`).

The sums by which the code makes these messages are on the written blocks and, once, the padding block. Whether the thread itself or the pool's workers add them up is not visible in the state. The one
other end is a refused allocation. -/
def JoinedLayerSkip [Host] (rt : Runtime) (S0 Sw : Nat) (tb cell : BitVec 64) (off : Nat) : Prop :=
  (FromLayer rt S0 Sw tb cell off fun k S a d m0 st ↦ st.pc = Host.addrOf (k + productSent) ∧ ∃ σ' lines own sp pf, LayerKept rt S tb a m0 σ' lines own st.data ∧
    drive (layerSent a.word (packLog a.steps) d a.claim) a.sponge a.proof = some ((), sp, pf) ∧ LayerTranscript own σ' a m0 sp pf st.data) ∧
  FromLayer rt S0 Sw tb cell off fun _ S a d m0 st ↦ st.pc = Kraken.label! ".LProverProveLayer_375" ∧ ∃ σ' lines own x sp pf, LayerKept rt S tb a m0 σ' lines own st.data ∧
    drive (a.at_ d 4) a.sponge a.proof = some (x, sp, pf) ∧ LayerTranscript own σ' a m0 sp pf st.data ∧ RoundHeld own a m0 x st.data

theorem JoinedLayerSkip_holds [Host] {rt : Runtime} {S0 Sw : Nat} {tb cell : BitVec 64} {off : Nat} : JoinedLayerSkip rt S0 Sw tb cell off :=
  ⟨fun hB hO _ hp _ _ _ _ hS hb h ↦ (ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.layer_skip_row hB hO hp hS hb h).1,
    fun hB hO _ hp _ _ _ _ hS hb h ↦ (ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.layer_skip_row hB hO hp hS hb h).2⟩

end Deployment.C9.Target

#guard_axioms Deployment.C9.Target.JoinedLayerSkip_holds
