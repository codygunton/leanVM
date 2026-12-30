module

public import ProverAsm.Commit.X64.Keep.ImageSource
public import ProverAsm.Commit.X64.Keep.ReadPlace
import ProverAsm.Heavy

/-!
# The placement of the sink's read-only memory from the image

`ImageSource.placed`: `ReadPlaced` (`Keep/ReadPlace.lean`) at `commit_keeping`'s start, from `ImageSource` and
`CommitPre`.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle

@[expose] public section

/-- **The sink's read-only memory is placed**, from what the image gives. -/
theorem ImageSource.placed [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
    {pool wp cell : BitVec 64} {sc : Scratches} {msg : List K} {m0 : MachineData}
    (hI : ImageSource S σ0 T cell sc m0) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) :
    ReadPlaced S σ0 T pool wp cell sc m0 := by
  have hR := hI.readStart h
  have hG := hI.readGot
  have hX := hI.readStatics h
  exact ⟨fun t ht hl => ⟨mapped_of_bytes (hI.link.tab t ht hl).1.1,
      ⟨fun q hq => (hR.tab t ht hl q hq).2, hG.tab t ht hl, hX.tab t ht hl⟩⟩,
    ⟨hR.slot, hG.slot, hX.slot⟩,
    fun hT => ⟨(hI.link.errnoOne hT).1, ⟨fun q hq => (hR.errno hT q hq).2, hG.errno hT, hX.errno⟩⟩,
    fun _ => hX.errno, hI.link.sinkVt, hI.run.inTaskRead⟩

end

#guard_axioms ImageSource.placed

end ProverAsm.Commit.X64.Keep
