import ProverX64V3Clmul.KeccakGkr.WitLayer.Spec
import ProverAsm.Heavy

/-!
# C9.05: the statement of `layer_spec`, written out

Each `def` has the landed statement with its arguments in the text. It is that statement by definition (`…_eq`), so the landed theorem
proves it (`…_holds`).
-/

namespace Deployment.C9.Target

section

open ProverX64V3Clmul ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.KeccakGkr.WitLayer
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.KeccakGkr.WitnessLayer
open NativeRustcX64.Sym.Cfg (stopS stop_call)
open ProverX64V3Clmul.Pool.GPowers (keepsAll reg_of_keepsAll)
open NativeRustcX64.Sym.Cfg (stopS stop_call)

/-- **C9.05: `Witness::layer`.** The text was not fixed in advance: it repeats the landed statement.

The row says: "Witness::layer's placed body on an initialized extent. It does not prove the real writer or rebuild caller."

The statement covers this: the result is the block `blocksOf V` in the extents or in the padding, or the run ends at a stop entry.
`Extent::round` is inlined in `Witness::layer`, and `offOf` is its index. The contract C9.05 asks more, which is not here: that the block's words
are the input or the slice before χ (`LayerReturnsStates`, in `WordsTarget.lean`), and the gather and the transpose. -/
def layer_spec : Prop :=
  ∀ [Host] {k : Nat}, Placed code k → ∀ {S : Nat}, 16 ≤ S → ∀ (w : BitVec 64) (V : WitV) (bound : Nat),
    Skip.LayerSpec S w (WitAt w V) (WitFp w V) bound (blocksOf V)

theorem layer_spec_eq : Deployment.C9.Target.layer_spec = type_of% @ProverX64V3Clmul.KeccakGkr.WitLayer.layer_spec := rfl

theorem layer_spec_holds : Deployment.C9.Target.layer_spec := @ProverX64V3Clmul.KeccakGkr.WitLayer.layer_spec

end

#guard_axioms layer_spec_eq
#guard_axioms layer_spec_holds

end Deployment.C9.Target
