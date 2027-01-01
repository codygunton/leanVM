import ProverX64V3Clmul.KeccakGkr.WitLayer.Spec
import ProverAsm.Heavy

/-!
# C9.05: the statement of `layer_run` from `LayerPre`, written out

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

The statement covers this: the result is the block `blocksOf V` in the extents or in the padding. The run ends at a stop entry only where the witness does not have the block (`¬ HasBlock`): no
extent ends after `g`, or there is no padding, or its data is too short. `LayerPost` is `Skip.LayerSpec`'s postcondition.

On the witness that `from_committed` rebuilds, each block exists (`WitLayer.rebuilt_block`), so there `layer` always returns (`LayerReturnsStates_holds`, in `WordsTarget.lean`). The closure that
calls `layer` (C9.08, `closure1_run_placed`) still takes the contract with any stop entry.

`Extent::round` is inlined in `Witness::layer`, and `offOf` is its index. The contract C9.05 asks more, which is not here: that the block's words
are the input or the slice before χ (`LayerReturnsStates`, in `WordsTarget.lean`), and the gather and the transpose. -/
def layer_spec : Prop :=
  ∀ [Host] {k : Nat}, Placed code k → ∀ {S : Nat}, 16 ≤ S → ∀ (w : BitVec 64) (V : WitV) (bound : Nat),
    ∀ m, Skip.LayerPre S w (WitAt w V) (WitFp w V) bound m → Eventually (step1 Host.exe) (fun st ↦
      (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Skip.LayerPost S (WitFp w V) (blocksOf V) m st.data) ∨
        (AtStop st ∧ ¬ HasBlock V (reg m .rsi).toNat (reg m .rdx).toNat)) ⟨m, Kraken.label! Skip.layerLabel⟩

theorem layer_spec_holds : Deployment.C9.Target.layer_spec := by
  intro _ k hp S hS w V bound m ⟨hst, hrdi, _, hW, hap, hdf⟩
  exact ProverX64V3Clmul.KeccakGkr.WitLayer.layer_run hp hS hst hrdi hW hap hdf

end

#guard_axioms layer_spec_holds

end Deployment.C9.Target
