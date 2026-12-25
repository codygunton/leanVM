module

public import ProverAsm.Commit.X64.Keep.Open
public import ProverAsm.Commit.X64.Placed
public import ProverAsm.Commit.X64.StandardSpec
public import ProverX64V3Clmul.Field.Inv
public import ProverAsm.Runtime.Mono

/-!
# `commit_keeping`'s contract, from its placements

`keep_spec_placed`: `keep_spec` with every callee's contract but `transform`'s proved from its code's placement and the
runtime's contracts (`RuntimeContracts`), at the tier's batch width `4`:

- `standard` by `standard_placed`; the Merkle builder's functions by `merkleSpecs_placed`;
- the sink's calls matching their steps by `keepOpen_of`, the sink's closure placed (`KeepPlaced`).

`transform`'s contract is taken at the entries that meet a predicate `E` (`TransformSpecAt E`), and the conclusion is
`commit_keeping`'s at the starts that meet `CommitEntry` (`CommitSpecAt`). Two hypotheses stay open:

- `KeepRealized`: the sink's code realizes its claims' steps on each window (`WinRealized`, `SinkCodeSteps`);
- `KeepEntry E`: `transform`'s calls meet `E` (`EntryReady`), from `CommitPre`, `CommitEntry` and the pins.

The sink's stack `Ss` holds `absorb`'s (`absorbStack S0`), `transform`'s `Sr` the sink's (`TransformFits`), and the
fragment's `S` is `transform`'s with the return address: every other callee's stack is below `transform`'s
(`keep_stacks`).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.Merkle
open ProverAsm.Runtime.MerkleInst LeanVM.Parameters
open ProverX64V3Clmul.Prove.CpuProveExecution
open ProverX64V3Clmul.Field.Inv (invStack)

@[expose] public section

/-- `standard`'s stack, with `S0` bytes for the runtime: its frame and the larger of `S0` and `F64::inv`'s. -/
abbrev standardStack (S0 : Nat) : Nat := 6648 + max S0 invStack

/-- **`commit_keeping`'s own code and what it calls but `transform` and the Merkle builder's functions are in the
program**: the enclosing `cpu::prove_execution`, the sink's closure, `standard`, `F64::inv` and `frobenius`; and the
Merkle builder's (`MerklePlaced`). -/
structure KeepPlaced [Host] (k : Nat) : Prop where
  self : Placed code k
  sink : ∃ j, Placed ProverX64V3Clmul.Whir.Closure0Closure0.code j
  standard : ∃ j, Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Standard.code j
  inv : ∃ j, Placed ProverX64V3Clmul.Field.F64Inv.code j
  frobenius : ∃ j, Placed ProverX64V3Clmul.Field.Gf264Frobenius.code j
  merkle : MerklePlaced

/-- **Every callee's stack but `transform`'s fits** in the fragment's `S` bytes, when the sink's `Ss` holds
`absorb`'s. -/
theorem keep_stacks {S0 S Sr Ss : Nat} (hSs : absorbStack S0 ≤ Ss) (hfit : TransformFits Sr Ss) (hSr : Sr + 8 ≤ S) :
    newStack S0 + 8 ≤ S ∧ standardStack S0 + 8 ≤ S ∧ S0 + 8 ≤ S ∧ finishStack S0 + 8 ≤ S := by
  simp only [absorbStack, ProverAsm.Statement.Keccak.leafHashStack, ProverAsm.Statement.Keccak.hashManyStack,
    ProverAsm.Statement.Keccak.keccakFStack] at hSs
  simp only [TransformFits, drainFrame] at hfit
  simp only [newStack, Merkle.Sc, ProverAsm.Statement.Keccak.keccakFStack, standardStack, invStack,
    ProverX64V3Clmul.Field.Inv.invFrame, finishStack]
  omega

section
variable [Host] {rt : Runtime} {S0 S Sr Ss : Nat} {cell tb : BitVec 64} {off k : Nat}

/-- **`standard`'s contract**, from its placement, `F64::inv`'s and `frobenius`'s, and the runtime's contracts. -/
theorem standard_placed (h : KeepPlaced k) {Sw : Nat} (hC : RuntimeContracts rt S0 Sw tb cell off) :
    StandardSpec rt (standardStack S0) := by
  obtain ⟨_, hp⟩ := h.standard
  obtain ⟨_, hpi⟩ := h.inv
  obtain ⟨_, hpf⟩ := h.frobenius
  have hle : S0 ≤ standardStack S0 := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_left _ _)
  obtain ⟨hmc, -, hms, -, hmal, -⟩ := contracts_up hC.1 (Nat.le_max_left S0 invStack)
  obtain ⟨-, -, -, -, -, -, -, -, hfree, -⟩ := contracts_up hC.1 hle
  exact Standard.standard_spec hp le_rfl (Nat.le_max_right _ _) hmal hmc hms
    (ProverX64V3Clmul.Field.Inv.inv_spec hpi hpf) hfree

/-- **The sink's code realizes its claims' steps on each window** (`WinRealized`) at every pin of every start: the
open part of `commit_keeping`'s proof on the sink's side. Its producer is the Merkle sink's `SinkCodeSteps`. -/
def KeepRealized (rt : Runtime) (S Ss lanes : Nat) (cell : BitVec 64) : Prop :=
  ∀ σ0 T pool wp sc msg m0, CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0 →
    ∀ pin σ d, PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d → ∀ cx, KeepCtx cx T lanes m0 msg →
      ∀ a, FlagsGap cx.G0 d.dmem a → (∀ i < cx.G0, InHole (a + BitVec.ofNat 64 i)) → ∀ w, 0 < w → w ≤ 2 ^ pin.b →
        WinRealized rt Ss T sc m0 msg cx pin (keepJob cx σ0 T sc lanes m0 msg pin a) (keepJ m0 lanes pin)
          (merkleHeap (frameAt m0 1344)) (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut
          (keepArena σ0 T sc lanes m0 pin) a w

/-- **`transform`'s calls meet the entry predicate `E`** (`EntryReady`) at every pin of every start that meets `C`. -/
def KeepEntry (C : CommitEntryPred) (E : TransformEntryPred) (rt : Runtime) (S Sr Ss lanes : Nat)
    (cell : BitVec 64) : Prop :=
  ∀ σ0 T pool wp sc msg m0, CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0 → C σ0 T pool wp sc msg m0 →
    ∀ pin σ d, PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d → ∀ cx, KeepCtx cx T lanes m0 msg →
      ∀ a, FlagsGap cx.G0 d.dmem a → (∀ i < cx.G0, InHole (a + BitVec.ofNat 64 i)) →
        EntryReady E rt S Sr Ss σ0 T pool wp cell sc m0 msg (keepJob cx σ0 T sc lanes m0 msg pin a) (keepJ m0 lanes pin)
          (merkleHeap (frameAt m0 1344)) (holeJ (JInst σ0 T sc lanes m0 (keepModel cx σ0 T sc lanes m0 msg pin) pin))

/-- **`commit_keeping`'s contract from its placements**, at the starts that meet `C`: given the runtime's contracts
with `S0` bytes of stack, `transform`'s contract at the entries that meet `E`, and the stacks one inside the other.
Open: `hreal` (`KeepRealized`) and `hentry` (`KeepEntry`). -/
theorem keep_spec_placed (h : KeepPlaced k) {Sw : Nat} (hC : RuntimeContracts rt S0 Sw tb cell off)
    {C : CommitEntryPred} {E : TransformEntryPred} (htr : TransformSpecAt E rt Sr Ss cell tb off)
    (hSs : absorbStack S0 ≤ Ss) (hfit : TransformFits Sr Ss) (hSr : Sr + 8 ≤ S)
    (hreal : KeepRealized rt S Ss 4 cell) (hentry : KeepEntry C E rt S Sr Ss 4 cell) :
    CommitSpecAt C rt S cell tb off (Host.addrOf (k + 3267)) (Host.addrOf (k + 3673)) proveCommitLoc := by
  have hM := merkleSpecs_placed h.merkle hC
  have hStd := standard_placed h hC
  obtain ⟨hSn, hSd, hSa, hSx⟩ := keep_stacks hSs hfit hSr
  obtain ⟨⟨hmc, -, -, -, hmal, hcal, -, -, hfree, -⟩, -, honce⟩ := hC
  obtain ⟨kc, hpc⟩ := h.sink
  obtain ⟨_, hpa⟩ := h.merkle.absorb
  obtain ⟨_, hpi⟩ := h.merkle.onceInit
  obtain ⟨_, hpq⟩ := h.merkle.onceClosure
  obtain ⟨fO, fH, fM, fC⟩ := absorb_fits S0
  exact keep_spec h.self hSn hM.new hSd hStd hSa hmal hSa hfree hSa hmc hSx hM.finish hSr htr hfit (by decide)
    (by decide) fun σ0 T pool wp sc msg m0 hpre hCm ↦
      keepOpen_of hpre (by omega) hpc (hpc.label (j := 0) rfl) hpa hpi hpq (honce _) hcal (fO.trans hSs) hM.leafHash hSs
        hM.hashMany (fH.trans hSs) hmc (fM.trans hSs) hM.complete (fC.trans hSs)
        (hreal σ0 T pool wp sc msg m0 hpre) (hentry σ0 T pool wp sc msg m0 hpre hCm)

end

end

#guard_axioms standard_placed
#guard_axioms keep_spec_placed

end ProverAsm.Commit.X64.Keep
