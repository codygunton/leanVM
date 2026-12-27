module

public import ProverAsm.Contract.Commit.Merkle

/-!
# `MerkleBuilder::finish`'s contract with the direction flag at its return

`FinishSpec` says nothing of the direction flag at the return, though `finish` clears it (its last callee, the drop of
`Progress`, returns so). `FinishSpecF rt S lanes E` is `FinishSpec` with `E` of the flag at the return: `finish_specF`
proves it for the clear flag. The run of `commit_keeping` (`Keep/`) carries `E` to its stop.
-/

namespace ProverAsm.Commit.X64.Finish

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Commit.Merkle

@[expose] public section

/-- **`finish`'s contract, with `E` of the direction flag at its return.** -/
def FinishSpecF [Host] (rt : Runtime) (S lanes : Nat) (E : Bool → Prop) : Prop :=
  ∀ σ st np up ups fp, SpecOrStop (Kraken.label! finishLabel) (FinishPre rt S lanes σ st np up ups fp)
    fun m m' ↦ FinishPost rt S σ st np up ups fp m m' ∧ E m'.df

/-- `FinishSpecF` gives `FinishSpec`. -/
theorem FinishSpecF.spec [Host] {rt : Runtime} {S lanes : Nat} {E : Bool → Prop} (h : FinishSpecF rt S lanes E) :
    FinishSpec rt S lanes := fun σ st np up ups fp m hm ↦
  (h σ st np up ups fp m hm).mono fun _ ↦ Or.imp_left fun ⟨h1, h2, h3, _⟩ ↦ ⟨h1, h2, h3⟩

end

end ProverAsm.Commit.X64.Finish
