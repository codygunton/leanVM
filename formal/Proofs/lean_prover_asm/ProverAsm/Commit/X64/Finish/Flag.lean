module

public import ProverAsm.Contract.Commit.Merkle
public import ProverAsm.Contract.Commit.RoomRealloc
public import ProverAsm.Commit.X64.Finish.FinFacts

/-!
# `MerkleBuilder::finish`'s contract with the direction flag at its return

`FinishSpec` says nothing of the direction flag at the return, though `finish` clears it (its last callee, the drop of
`Progress`, returns so), nor that the nodes' block has the capacity of the result's `Vec` (`FinishPostCap`).
`FinishSpecF rt S lanes E` says both, with `E` of the flag at the return: `finish_specF` proves it for the clear
flag. The run of `commit_keeping` (`Keep/`) carries `E` to its stop.
-/

namespace ProverAsm.Commit.X64.Finish

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.Merkle
open ProverAsm.Contract.Commit.Room ProverAsm.Model.Merkle ProverAsm.Statement.Commit

@[expose] public section

/-- **`finish`'s contract, with `E` of the direction flag at its return**, and the nodes' block's exact size. -/
def FinishSpecF [Host] (rt : Runtime) (S lanes : Nat) (E : Bool → Prop) : Prop :=
  ∀ σ st np up ups fp, SpecOrStop (Kraken.label! finishLabel) (FinishPre rt S lanes σ st np up ups fp)
    fun m m' ↦ FinishPostCap rt S σ st np up ups fp m m' ∧ E m'.df

/-- **Every flag of a block is set**: the flags `fp` are there, and none of their bytes is `0`. -/
def FlagsSet (d : DataMem) (fp : Option (BitVec 64 × Nat)) : Prop :=
  ∃ f n, fp = some (f, n) ∧ ∀ i < n, d.get? (off f i) ≠ some 0

/-- **Why `finish` stops**: a failed allocation, or a flag that is not set (its assertion). -/
def FinStop [Kraken.Labels] (Full : Prop) (d : DataMem) (fp : Option (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  (Full ∧ AllocStop st) ∨ ¬ FlagsSet d fp

/-- **`finish`'s contract from the runtime `rt` to `rt'`**, for a builder whose nodes from the cut up are `n` bytes,
  with
its exact stops and `E` of the direction flag at its return. -/
def FinishSpecAt [Host] (rt rt' : Runtime) (Full : Prop) (S lanes n : Nat) (E : Bool → Prop) : Prop :=
  ∀ σ st np up ups fp m, 32 * lenOf st = n → FinishPre rt S lanes σ st np up ups fp m → Eventually (step1 Host.exe)
    (fun s ↦ (s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧ FinishPostCap rt' S σ st np up ups fp m s.data ∧
      E s.data.df) ∨ (AtStop s ∧ FinStop Full m.dmem fp s)) ⟨m, Kraken.label! finishLabel⟩

theorem _root_.ProverAsm.Contract.Commit.Merkle.FinishPre.weak [Kraken.Labels] {rt rt' : Runtime} (hw : Weaker rt rt')
    {S lanes : Nat} {σ : RtState} {st : Builder} {np up : BitVec 64} {ups : List (BitVec 64)}
    {fp : Option (BitVec 64 × Nat)} {m : MachineData} (h : FinishPre rt S lanes σ st np up ups fp m) :
    FinishPre rt' S lanes σ st np up ups fp m := ⟨RtPre.weak hw h.1, h.2⟩

/-- With one runtime, `FinishSpecAt` gives `FinishSpecF`. -/
theorem FinishSpecAt.specF [Host] {rt : Runtime} {Full : Prop} {S lanes : Nat} {E : Bool → Prop}
    (h : ∀ n, 0 < n → FinishSpecAt rt rt Full S lanes n E) : FinishSpecF rt S lanes E := fun σ st np up ups fp m hm ↦
  (h _ (by have := (lenOf_pos (fpre_b hm)).1; omega) σ st np up ups fp m rfl hm).mono fun _ ↦ Or.imp_right fun h ↦ h.1

/-- `FinishSpecF` gives `FinishSpec`. -/
theorem FinishSpecF.spec [Host] {rt : Runtime} {S lanes : Nat} {E : Bool → Prop} (h : FinishSpecF rt S lanes E) :
    FinishSpec rt S lanes := fun σ st np up ups fp m hm ↦
  (h σ st np up ups fp m hm).mono fun _ ↦ Or.imp_left fun ⟨h1, h2, h3, _⟩ ↦ ⟨h1, h2, h3.post⟩

end

end ProverAsm.Commit.X64.Finish
