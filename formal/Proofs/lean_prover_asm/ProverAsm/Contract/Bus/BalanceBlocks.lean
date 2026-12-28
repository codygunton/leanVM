module

public import ProverAsm.Contract.Bus.Balance
public import ProverAsm.Contract.Layout.Build

/-!
# The heap blocks of the `BusProof` that `prove_balance` returns

`BalancePost` says what the proof holds, not that its buffers are live. The code after the call frees all of them and
gives the forms to `BusForm::scaled`, so it needs them as blocks: `busProofBlocks`, a function of memory, and
`BalanceBlocks`, which says that they are live blocks of the call, pairwise apart and apart from the transcript's and
the workers' blocks.
-/

@[expose] public section

namespace ProverAsm.Contract.Bus.Balance

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus.X64 ProverAsm.Model.Bus.Balance
open ProverAsm.Contract.Layout (ownedBlock)

/-- The address in the buffer word of the `Vec` at `a`. -/
def vecPtr (d : DataMem) (a : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (wordOf d (off a 8) 8)

/-- **The blocks of the `BusForm` at `a`**: its coefficients (24 bytes each) and its products (40 bytes each). -/
def busFormBlocks (d : DataMem) (a : BitVec 64) : List (BitVec 64 × Nat) :=
  ownedBlock d a 24 ++ ownedBlock d (off a 24) 40

/-- **The blocks of the `BusProof` `bp` at `a`**: the claims, each claim's point, the point, and for each side the forms
and each form's two buffers. The capacity of each is the word at its `Vec`'s offset `0`; none for capacity `0`. -/
def busProofBlocks (d : DataMem) (a : BitVec 64) (bp : BusProof) : List (BitVec 64 × Nat) :=
  ownedBlock d a 56 ++ (List.range bp.claims.length).flatMap (fun i ↦ ownedBlock d (off (vecPtr d a) (56 * i)) 24) ++
    ownedBlock d (off a 24) 24 ++ (List.range 3).flatMap fun s ↦
      ownedBlock d (off a (48 + 24 * s)) 72 ++ (List.range (bp.forms.getD s #[]).size).flatMap fun t ↦
        busFormBlocks d (off (vecPtr d (off a (48 + 24 * s))) (72 * t))

/-- The memory that the blocks can come from: what the runtime could change at the start (`RtMem`, the workers' old
scratch lines among it), or the transcript's old proof block, which a growth of the proof frees. -/
def BalanceSource (σ : RtState) (T : Nat) (sc : Scratches) (ps : PsArgs) (m : MachineData) (p : BitVec 64) : Prop :=
  RtMem σ T sc.lines m.dmem p ∨ InRegions ps.proofBlock p

/-- **The proof's buffers are live blocks of the call**, from `m` to `m'`, the runtime from `σ` to `σ'`, the proof `bp`
at `a`, the `ProverState` at `ps`: pairwise apart; live; handed out during the call (`BalanceSource`); none of them the
transcript's block after the call or a worker's new scratch line; the proof's 120 bytes none of the runtime's.

A block may be equal to one that was live before, when that is one of the call's freed blocks: an old scratch line or
the old proof block. -/
structure BalanceBlocks [Kraken.Labels] (S : Nat) (σ σ' : RtState) (T : Nat) (sc : Scratches) (ps : BitVec 64)
    (t : PsArgs) (a : BitVec 64) (bp : BusProof) (m m' : MachineData) : Prop where
  apart : (busProofBlocks m'.dmem a bp).Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2
  live : ∀ b ∈ busProofBlocks m'.dmem a bp, b ∈ σ'.live
  handed : ∀ b ∈ busProofBlocks m'.dmem a bp, Handed S σ σ' (BalanceSource σ T sc t m) m m' b.1 b.2
  new : ∀ b ∈ busProofBlocks m'.dmem a bp, b ∉ σ.live ∨ b ∈ t.proofBlock ∨ b ∈ sc.blocks T
  proof : ∀ b ∈ busProofBlocks m'.dmem a bp,
    b ∉ ownedBlock m'.dmem (ps + BitVec.ofNat 64 ProverAsm.Statement.TranscriptTier.proofOff) 1
  lines : ∀ lines', TlsScratch σ' T sc.tbs sc.off lines' m'.dmem →
    ∀ b ∈ busProofBlocks m'.dmem a bp, ∀ i < T, b ≠ lineBlock (lines' i)
  own : ∀ i < 120, ¬ σ'.own (off a i)

end ProverAsm.Contract.Bus.Balance

end
