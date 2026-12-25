module

public import ProverX64V3Clmul.Ntt.Transform.ValHoSteps

/-!
# The hand-over's sink facts for the Merkle sink (`Call.HoLinOk`, `Call.HoReal`)

`Call.merkle_hoLinOk`: for a call whose sink is the Merkle sink's job (`merkleJob`, the scratch cells `Free` the
call's `SCRATCH` cells, the heap `merkleHeap`), `SinkAdmissible`'s linearizable branch with the held draft R1'(a)
rev 6's additions (`Call.HoLinOk`) at the witnesses `Call.merkleW`. `Call.merkle_hoReal`: the sink's realization of the
claims' steps (`Call.HoReal`) at them, from the Merkle form of decision 10's `hreal`.

The witnesses are `merkle_sinkAdmissible`'s: the blocks `B` the bytes of `Arena` in the flags' block, `P` `Arena`,
the scratch cells and the flags' pointer, the footprints `W` the header words and the nodes and counters, the reads
`R` all but the worker's cell, the claims' steps `cstep`. Lane B's `merkle_sinkAdmissible_w` gives the sink's facts
at these witnesses (`UpToBlocks`, `ConfinedB`, `InvSame`, `ReadySame`, `FreeFrame`, `Linearizable`, `ReadySteps`,
`InvFrameB`). Rev 6's clauses are lane B's per-step lemmas
(`MerkleStepFoot`): `stepW` from `cstep_footB`, `stepH` from `cstep_heap`; `hB` (`B` in `Fresh = Arena`) and `hP`
(`P` in `J`, `Fresh` or the cells) from the witnesses' definitions.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym LeanVM.Parameters LeanVM.Semantics ProverAsm.Runtime ProverAsm.Runtime.MerkleInst
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder ProverAsm.Contract.Commit.Merkle
open ProverAsm.Contract.Commit.TransformJobs ProverX64V3Clmul.DispKit

@[expose] public section

section
variable [Host] {c : Call}

/-- **The Merkle job's witnesses** of `SinkAdmissible`'s linearizable branch (`Call.merkle_hoLinOk`'s): the blocks
`B` the bytes of `Arena` in the flags' block, `P` `Arena`, the scratch cells and the flags' pointer, the footprints
`W` the header words and the nodes and counters, the reads `R` all but the worker's cell, the claims' steps
`cstep` from task `first0`, the atomic words `L` and `O`. -/
noncomputable def Call.merkleW (c : Call) (cx : Ctx) (p base : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat)
    (Arena : BitVec 64 → Prop) (a : BitVec 64) (first0 : Nat) (L : DataMem → List (BitVec 64 × Nat))
    (O : List (BitVec 64 × Nat)) : HoLinW :=
  ⟨fun d q ↦ FlagsBlk p d q ∧ Arena q, fun q ↦ Arena q ∨ c.cellsF q ∨ PtrWord p q,
    fun _ q ↦ HdrW p q ∨ InBuilder base uptr N cut q, fun _ q ↦ ¬ InRange c.cell 8 q, MLoc,
    Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first0, l0, L, O⟩

/-- **`HoLinOk` for the Merkle sink** at the witnesses `Call.merkleW`: the call's sink the Merkle job (`hj`, its
scratch cells the call's `SCRATCH` cells), its heap the flags' block (`hH`), the window of `wt` blocks of `2^b` rows
from task `first0`, the builder laid out as the steps need (`hL`), the job's bytes holding the header words and the
nodes and counters (`hJ`), the worker's cell off them and off `Arena` (`hcell`), the flags placed at `a` in `Arena`
(`hfa`). -/
theorem Call.merkle_hoLinOk {cx : Ctx} {p base units a : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat}
    {lh : LeafHasher} {tabs : List (BitVec 64 × List UInt8)} {Arena : BitVec 64 → Prop} {first0 wt : Nat}
    {blk : Nat → List K}
    (hj : c.j = merkleJob p base units uptr N cut lh tabs Arena c.cellsF (merkleEff cx p base uptr N cut Arena a)
      (MerklePre cx p base uptr N cut Arena c.cellsF wt blk))
    (hH : c.H = merkleHeap p) (hL : Layout p base uptr N cut Arena c.cellsF)
    (hF : ∀ q, InBuilder base uptr N cut q → ¬ c.cellsF q) (hAF : ∀ q, Arena q → ¬ c.cellsF q)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i))
    (hN : N = 2 ^ cx.sh.h) (hk : c.kL = cx.sh.b) (hfirst : c.a.firstRow = first0 * 2 ^ cx.sh.b)
    (hwt : c.a.windowRows / 2 ^ cx.sh.b = wt) (hw0 : 0 < wt) (hw : wt ∣ first0)
    (hJ : ∀ q, HdrW p q ∨ InBuilder base uptr N cut q → c.J q)
    (hcell : ∀ i < 8, ¬ Hdr p (c.cell + BitVec.ofNat 64 i) ∧
      ¬ InBuilder base uptr N cut (c.cell + BitVec.ofNat 64 i) ∧ ¬ Arena (c.cell + BitVec.ofNat 64 i))
    {L : DataMem → List (BitVec 64 × Nat)} {O : List (BitVec 64 × Nat)} (hLa : ∀ d, AlignedWords (L d))
    (hOa : AlignedWords O) : c.HoLinOk (c.merkleW cx p base uptr N cut Arena a first0 L O) := by
  -- lane B's facts about the sink at the explicit witnesses (`merkle_sinkAdmissible_w`)
  obtain ⟨hu, hcf, -, his, hrsm, hff, hlin, hrs, hif⟩ := merkle_sinkAdmissible_w (cx := cx) (p := p) (base := base)
    (units := units) (uptr := uptr) (N := N) (cut := cut) (lh := lh) (tabs := tabs) (Arena := Arena)
    (Free := c.cellsF) (a := a) c.T c.cell c.a c.kL first0 wt blk
    (blockRows c.a.N c.a.start c.a.numNtts c.kL c.a.lane) hL hF hAF hfa hN hk hfirst hwt hw0 hw hcell
  have hwt' : c.a.windowRows / 2 ^ c.kL = wt := by rw [hk]; exact hwt
  refine ⟨by unfold Call.hoEff; rw [hj]; exact hu, by unfold Call.hoEff; rw [hj]; exact hcf, ?hBH,
    by rw [hj]; exact hif, by rw [hj]; exact his, by rw [hj]; exact hrsm,
    by unfold Call.hoEff; rw [hj]; exact hff, fun _ q hq ↦ hJ q hq,
    by unfold Call.preS; rw [hwt', hj]; exact hrs, by unfold Call.preS Call.hoEff; rw [hj]; exact hlin, hLa, hOa,
    fun _ _ h ↦ by rw [hj]; exact h.2, ?hP, ?stepW, ?stepH⟩
  case hBH =>
    intro d q h
    rw [hH]
    exact ⟨_, mem_merkleHeap h.1.1, h.1.2⟩
  case hP =>
    rintro q (h | h | h)
    · exact .inr (.inl (by rw [hj]; exact h))
    · exact .inr (.inr h)
    · exact .inl (hJ q (.inl (.inl h)))
  case stepW =>
    intro cl f hf s
    obtain ⟨t, rfl⟩ := mStepsL_cstep hf
    exact cstep_footB hL hfa.2 cl t s
  case stepH =>
    intro cl f hf s q hq
    obtain ⟨t, rfl⟩ := mStepsL_cstep hf
    rw [hH] at hq ⊢
    exact (cstep_heap hfa.2 hL cl t s hq).imp_right fun h ↦ by rw [hj]; exact h

/-- **`HoReal` for the Merkle sink** at the witnesses `Call.merkleW`, from the Merkle form of the sink's realization
of the claims' steps (`hreal`, decision 10): the block size and the window's blocks renamed. -/
theorem Call.merkle_hoReal {cx : Ctx} {p base a : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat}
    {Arena : BitVec 64 → Prop} {first0 wt : Nat} (hk : c.kL = cx.sh.b) (hwt : c.a.windowRows / 2 ^ cx.sh.b = wt)
    {L : DataMem → List (BitVec 64 × Nat)} {O : List (BitVec 64 × Nat)}
    (hreal : SinkStepsRealized Host.exe c.rt c.Ss c.a.sink c.j c.J c.H c.T wt c.a.firstRow cx.sh.b
      (blockRows c.a.N c.a.start c.a.numNtts cx.sh.b c.a.lane) L O
      (Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first0) l0
      (c.j.Ready c.a.firstRow c.a.windowRows cx.sh.b (blockRows c.a.N c.a.start c.a.numNtts cx.sh.b c.a.lane))
      c.j.Same) : c.HoReal (c.merkleW cx p base uptr N cut Arena a first0 L O) := by
  show SinkStepsRealized Host.exe c.rt c.Ss c.a.sink c.j c.J c.H c.T (c.a.windowRows / 2 ^ c.kL) c.a.firstRow c.kL
    (blockRows c.a.N c.a.start c.a.numNtts c.kL c.a.lane) L O
    (Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first0) l0
    (c.j.Ready c.a.firstRow c.a.windowRows c.kL (blockRows c.a.N c.a.start c.a.numNtts c.kL c.a.lane)) c.j.Same
  rw [hk, hwt]
  exact hreal

end

end

end ProverX64V3Clmul.Ntt.Transform
