module

public import ProverAsm.Contract.Whir.OpenCut

/-!
# The cuts between the batching challenge and the recursive prover

From directive 1627 to 3574 `open_batch_mixed_whir_stacked` batches the claims and builds `initial_basis`. The cuts, each a structure here but the first and the last, which are in `OpenCut.lean`:

| Cut | Directive | State |
|---|---|---|
| the ring switch is done | 1627 | `AtBatch` |
| the ring claim is finished with its power of the batching challenge, its `RingWeight` is in a block of its own | 2271 | `AtRings` |
| the stack's equal blocks are tagged, the terms have no claim yet | 2532 | `AtEmpty` |
| the claims' loop is done | 2986 | `AtClaims` |
| each claim has its range, each pattern its active blocks | 3172 | `AtActive` |
| the ring has its terms | 3438 | `AtRingTerms` |
| the table `A` is written | 3542 | `AtTable` |
| the call of the recursive prover | 3574 | `AtRecArgs`, with `AtRecCall` |

The terms grow in one place of the frame, word 5248, and are at each cut a `Terms` of the model (`emptyTerms`, `claimsTerms`, `activeTerms`, `(openBasis a).terms`). `TermsHeld` says also that each of their buffers is a
block that the call holds, and that no two are one. The target of the claims is in the frame at 288 and has no name here: the prover writes no function of it.
-/

@[expose] public section

namespace ProverAsm.Contract.Whir

open NativeRustcX64 Kraken.X64
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Prover
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Prove.Cut
open ProverAsm.Model.Whir.StackOpen

/-! ## What the model computes, for the call `a` -/

/-- The powers of the batching challenge: the ring claim's, and then one for each other claim. -/
def openPowers (a : OpenArgs) : List E := powers (batchDraw a).1 (a.rest.length + 1)

/-- The other claims, as the model has them. -/
def openPoints (a : OpenArgs) : List PointClaim := a.rest.map (toPoint a.μ)

/-- **The ring claim's weight**: the coordinate weights, each times the first power, at the claim's point. -/
def openRing (a : OpenArgs) : RingWeight := ⟨((coordinateWeights (ringDraw a).1).map ((openPowers a).headD 0 * ·)).toArray, a.point⟩

/-- The variables of a lane, and the blocks of `2 ^ 10` words of a lane. -/
def openLane (a : OpenArgs) : Nat := a.μ - 6
def openBlocks (a : OpenArgs) : Nat := 2 ^ (openLane a - lowVarsMax)

/-- **The basis that the opening builds.** -/
def openBasis (a : OpenArgs) : InitialBasis :=
  initialBasis a.stack.toArray a.μ (openLane a) (openPoints a) ((openPowers a).drop 1) (ringOffset a.μ a.layout) [openRing a]

/-- What the claims' loop has after all claims: `gamma`, the lanes' factors and the patterns. -/
def openClaims (a : OpenArgs) : ClaimsState :=
  ((List.zip (openPoints a) ((openPowers a).drop 1)).zipIdx).foldl (claimStep a.μ (openLane a) lowVarsMax) (#[], #[], [])

/-- The lanes' factors with the ring claim's. -/
def openLanes (a : OpenArgs) : Array E :=
  ([openRing a].zipIdx.foldl (ringStep a.μ (openLane a) lowVarsMax a.rest.length (ringOffset a.μ a.layout)) ([], (openClaims a).2.1)).2

/-- The terms at 2532: the tags of the stack's blocks. -/
def emptyTerms (a : OpenArgs) : Terms where
  laneVars := openLane a
  lowVars := lowVarsMax
  gamma := #[]
  ranges := []
  patterns := []
  rings := []
  repeats := equalBlocks a.stack.toArray

/-- The terms at 2986: the claims are in, with neither their ranges nor the patterns' active blocks. -/
def claimsTerms (a : OpenArgs) : Terms := { emptyTerms a with gamma := (openClaims a).1, patterns := (openClaims a).2.2 }

/-- The terms at 3172: all but the ring's. -/
def activeTerms (a : OpenArgs) : Terms := { (openBasis a).terms with rings := [] }

/-! ## The blocks of the terms -/

/-- The block of the `Vec` at `a`, of elements of `size` bytes: none where its capacity is 0. -/
def vecBlock (d : DataMem) (a : BitVec 64) (size : Nat) : List (BitVec 64 × Nat) :=
  if wordOf d a 8 = 0 then [] else [(BitVec.ofNat 64 (wordOf d (off a 8) 8), size * wordOf d a 8)]

/-- The blocks of a `Pattern` at `a`: its factors, its claims, its two packed tables, its active blocks. -/
def patternBlocks (d : DataMem) (a : BitVec 64) : List (BitVec 64 × Nat) :=
  vecBlock d a 32 ++ vecBlock d (off a 24) 8 ++ vecBlock d (off a 48) 192 ++ vecBlock d (off a 72) 192 ++ vecBlock d (off a 96) 1

/-- The blocks of a `Ring` at `a`: the two tables of its `BitFold`, `e_hi`, the point. -/
def ringBlocks (d : DataMem) (a : BitVec 64) : List (BitVec 64 × Nat) :=
  vecBlock d a (24 * 259) ++ vecBlock d (off a 24) 64 ++ vecBlock d (off a 56) 24 ++ vecBlock d (off a 80) 24

/-- The address of element `i`, of 120 bytes, of the `Vec` at `a`. -/
def elemAt (d : DataMem) (a : BitVec 64) (i : Nat) : BitVec 64 := off (BitVec.ofNat 64 (wordOf d (off a 8) 8)) (120 * i)

/-- **The blocks of the `Terms` at `a`**, for `np` patterns and `nr` rings. -/
def termsBlocks (d : DataMem) (a : BitVec 64) (np nr : Nat) : List (BitVec 64 × Nat) :=
  vecBlock d a 24 ++ vecBlock d (off a 24) 16 ++ vecBlock d (off a 48) 120 ++ vecBlock d (off a 72) 120 ++ vecBlock d (off a 96) 1 ++
    ((List.range np).flatMap fun i ↦ patternBlocks d (elemAt d (off a 48) i)) ++ (List.range nr).flatMap fun i ↦ ringBlocks d (elemAt d (off a 72) i)

/-- **The `Terms` `T` at `a`, each of its buffers a held block**, and none of `others`, nor one of them twice. -/
def TermsHeld (own others : List (BitVec 64 × Nat)) (d : DataMem) (a : BitVec 64) (T : Terms) : Prop :=
  TermsAt d a T ∧ (∀ b ∈ termsBlocks d a T.patterns.length T.rings.length, b ∈ own) ∧ (others ++ termsBlocks d a T.patterns.length T.rings.length).Nodup

/-- **A `Vec<F192>` of `xs` at `a`, its buffer a held block**, and none of `others`. -/
def VecOwned (own others : List (BitVec 64 × Nat)) (d : DataMem) (a : BitVec 64) (xs : List E) : Prop :=
  (∃ ptr, Statement.Bus.VecEAt d a ptr xs) ∧ (∀ b ∈ vecBlock d a 24, b ∈ own) ∧ (others ++ vecBlock d a 24).Nodup

/-! ## The cuts -/

section
variable [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : OpenArgs) (m0 : MachineData) (σ' : RtState) (own : List (BitVec 64 × Nat)) (m : MachineData)

/-- The words of the call's arguments that stay in the frame up to the recursive prover. -/
def openLate (a : OpenArgs) : List (Nat × Nat) :=
  [(16, a.stackVec.toNat), (72, a.μ), (216, 1), (256, a.data.toNat), (280, a.ps.toNat), (336, a.config.toNat), (18064, a.rest.length)]

/-- **What each cut from 2271 on keeps.** `lines`: the scratches' lines. `e`: the block of the finished ring claim; `pt`, `ct`: the block of its point, with its capacity; `pw`, `cw`: those of the powers.

- `words`, `more`: words of the frame, those of every cut and those of this one.
- `owned`, `same`: the blocks that the call took are held, and no byte of them has changed.
- `ring`, `powers`: the ring claim's weight is at `e`, the powers of the batching challenge are at `pw`. -/
structure OpenMid (lines : Nat → BitVec 64 × Nat) (e pt pw : BitVec 64 × Nat) (ct cw : Nat) (more : List (Nat × Nat)) : Prop where
  kept : CallKept rt S σ T pool wp tb cell sc openFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines own m
  words : ∀ w ∈ openLate a, OfrWord m0 w.1 w.2 m
  more : ∀ w ∈ more, OfrWord m0 w.1 w.2 m
  owned : ∀ b ∈ a.owned, b ∈ own
  same : ∀ b ∈ a.owned, ∀ q, InRange b.1 b.2 q → m.dmem.get? q = m0.dmem.get? q
  transcript : TranscriptAt own a.ps (transcriptState (batchDraw a).2 a.proof a.openings) m
  frees : OpenFrees m0 own m e pt pw ct cw
  ring : RingWeightAt m.dmem e.1 (openRing a)
  powers : EsAt m.dmem pw.1 (openPowers a)

/-- The words that the cuts from 2271 to 3172 keep besides: the claims, the address of the second power, the bytes of the ring claims' block, the first fold, the ring claim's block in the stack. -/
def midWords (a : OpenArgs) (pw : BitVec 64 × Nat) : List (Nat × Nat) :=
  [(128, a.claims.toNat), (144, pw.1.toNat + 24), (184, ringWeightBytes), (192, 6), (272, ringBlock a.μ a.layout)]

/-- **Directive 2271: the ring claim is finished.** R13 counts the one ring claim, word 168 the powers that are left. No dispatch so far. -/
structure AtRings (e pt pw : BitVec 64 × Nat) (ct cw : Nat) : Prop where
  mid : OpenMid rt S σ T pool wp tb cell sc a m0 σ' own m sc.lines e pt pw ct cw ((168, a.rest.length) :: midWords a pw)
  count : reg m .r13 = 1

/-- The low and the lane's variables, as the code keeps them from 2303 on. -/
def varWords (a : OpenArgs) : List (Nat × Nat) := [(96, lowVarsMax), (120, openLane a)]

/-- **Directive 2532: the terms have no claim yet.** The lanes' factors, at 11864, are an empty `Vec`. -/
structure AtEmpty (lines : Nat → BitVec 64 × Nat) (e pt pw : BitVec 64 × Nat) (ct cw : Nat) : Prop where
  mid : OpenMid rt S σ T pool wp tb cell sc a m0 σ' own m lines e pt pw ct cw (varWords a ++ midWords a pw)
  terms : TermsHeld own (openFreed e pt pw ct cw) m.dmem (ofr m0 5248) (emptyTerms a)
  lanes : VecOwned own (openFreed e pt pw ct cw ++ termsBlocks m.dmem (ofr m0 5248) 0 0) m.dmem (ofr m0 11864) []
  r15 : reg m .r15 = a.stackVec
  rbx : (reg m .rbx).toNat = openLane a
  rcx : (reg m .rcx).toNat = 2 ^ 63
  rdx : (reg m .rdx).toNat = a.μ
  rsi : (reg m .rsi).toNat = lowVarsMax

/-- **Directive 2986: the claims' loop is done.** RDI and RAX are the buffer and the length of `gamma`, RBP the variables of the blocks. -/
structure AtClaims (lines : Nat → BitVec 64 × Nat) (e pt pw : BitVec 64 × Nat) (ct cw : Nat) : Prop where
  mid : OpenMid rt S σ T pool wp tb cell sc a m0 σ' own m lines e pt pw ct cw (varWords a ++ (midWords a pw).drop 2)
  terms : TermsHeld own (openFreed e pt pw ct cw) m.dmem (ofr m0 5248) (claimsTerms a)
  lanes : VecOwned own (openFreed e pt pw ct cw ++ termsBlocks m.dmem (ofr m0 5248) (claimsTerms a).patterns.length 0) m.dmem (ofr m0 11864) (openClaims a).2.1.toList
  r15 : reg m .r15 = a.stackVec
  rdi : WordAt m.dmem (ofr m0 5256) 8 (reg m .rdi).toNat
  rax : (reg m .rax).toNat = (openClaims a).1.size
  rbp : (reg m .rbp).toNat = openLane a - lowVarsMax

/-- **Directive 3172: the claims' ranges and the patterns' active blocks are in.** -/
structure AtActive (lines : Nat → BitVec 64 × Nat) (e pt pw : BitVec 64 × Nat) (ct cw : Nat) : Prop where
  mid : OpenMid rt S σ T pool wp tb cell sc a m0 σ' own m lines e pt pw ct cw ((64, openLane a - lowVarsMax) :: varWords a ++ (midWords a pw).drop 2)
  terms : TermsHeld own (openFreed e pt pw ct cw) m.dmem (ofr m0 5248) (activeTerms a)
  lanes : VecOwned own (openFreed e pt pw ct cw ++ termsBlocks m.dmem (ofr m0 5248) (activeTerms a).patterns.length 0) m.dmem (ofr m0 11864) (openClaims a).2.1.toList
  r15 : reg m .r15 = a.stackVec

/-- **Directive 3438: the ring has its terms**, all terms are there. RDX counts the one ring. -/
structure AtRingTerms (lines : Nat → BitVec 64 × Nat) (e pt pw : BitVec 64 × Nat) (ct cw : Nat) : Prop where
  mid : OpenMid rt S σ T pool wp tb cell sc a m0 σ' own m lines e pt pw ct cw [(192, 6)]
  terms : TermsHeld own (openFreed e pt pw ct cw) m.dmem (ofr m0 5248) (openBasis a).terms
  lanes : VecOwned own (openFreed e pt pw ct cw ++ termsBlocks m.dmem (ofr m0 5248) (openBasis a).terms.patterns.length 1) m.dmem (ofr m0 11864) (openLanes a).toList
  r15 : reg m .r15 = a.stackVec
  rbp : (reg m .rbp).toNat = a.μ
  rdx : reg m .rdx = 1

/-- **Directive 3542: the table `A` is written**, in the block `t`. Words 160, 80 and 48 are its capacity, its address and its length. The code reads no lane's factor any more, and frees their buffer. -/
structure AtTable (lines : Nat → BitVec 64 × Nat) (e pt pw : BitVec 64 × Nat) (ct cw : Nat) (t : BitVec 64 × Nat) : Prop where
  mid : OpenMid rt S σ T pool wp tb cell sc a m0 σ' own m lines e pt pw ct cw [(160, (openBasis a).a.size), (80, t.1.toNat), (48, (openBasis a).a.size)]
  terms : TermsHeld own (t :: openFreed e pt pw ct cw) m.dmem (ofr m0 5248) (openBasis a).terms
  lanes : VecOwned own (t :: openFreed e pt pw ct cw ++ termsBlocks m.dmem (ofr m0 5248) (openBasis a).terms.patterns.length 1) m.dmem (ofr m0 11864) (openLanes a).toList
  table : EsAt m.dmem t.1 (openBasis a).a.toList
  block : t ∈ own ∧ t.2 = 24 * (openBasis a).a.size ∧ t.1.toNat % 8 = 0
  r15 : reg m .r15 = a.stackVec
  rbp : (reg m .rbp).toNat = a.μ

/-- **Directive 3574: the arguments of the recursive prover.** The basis is at 480 in the frame, its table and its terms in held blocks, none of them one that the return frees; the target's place is 288; the
`ProverState` is the one argument on the stack. -/
structure AtRecArgs (lines : Nat → BitVec 64 × Nat) (e pt pw : BitVec 64 × Nat) (ct cw : Nat) : Prop where
  mid : OpenMid rt S σ T pool wp tb cell sc a m0 σ' own m lines e pt pw ct cw [(0, a.ps.toNat)]
  basis : VecOwned own (openFreed e pt pw ct cw) m.dmem (ofr m0 480) (openBasis a).a.toList
  terms : TermsHeld own (openFreed e pt pw ct cw ++ vecBlock m.dmem (ofr m0 480) 24) m.dmem (ofr m0 504) (openBasis a).terms
  rdi : reg m .rdi = a.config
  rsi : (reg m .rsi).toNat = a.μ
  rdx : reg m .rdx = a.stackVec
  rcx : reg m .rcx = ofr m0 480
  r8 : reg m .r8 = ofr m0 288
  r9 : reg m .r9 = a.data

end

end ProverAsm.Contract.Whir

end
