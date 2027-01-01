module

public import ProverAsm.Contract.Whir.RecCut
public import ProverAsm.Contract.Whir.PcsEntry

/-!
# The cuts inside the opening

`open_batch_mixed_whir_stacked` is proved in stretches, as the recursive prover is (`RecCut.lean`). The states at its cuts:

| Cut | Directive | State |
|---|---|---|
| the checks are done, the ring switch starts | 86 | `AtRing` |
| the ring switch is done, the batching challenge comes | 1627 | `AtBatch` |
| the call of the recursive prover | 3574 | `AtRecCall` |

`RingSpec` (`Contract/Whir/X64.lean`) is the stretch from the first to the second. What the return needs of the third is in the frame and in two blocks that the recursive prover does not get.
-/

@[expose] public section

namespace ProverAsm.Contract.Whir

open NativeRustcX64 Kraken.X64
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Prove.Cut
open ProverAsm.Model.Whir.StackOpen

/-- The sixteen challenges of the ring switch with the sponge after them, and the batching challenge with the sponge after it. -/
def ringDraw (a : OpenArgs) : List E × Sponge := sampledN a.sponge 16
def batchDraw (a : OpenArgs) : E × Sponge := ProverAsm.Statement.Transcript.sampled (ringDraw a).2

/-- **The specification's weight of the batched claims**: the ring claim that `ringFast` makes of the sixteen challenges, and then the others, each times its power of the batching challenge. -/
def openWeight (a : OpenArgs) : Array E :=
  let f := (ringDraw a).1.take ringMapWidth; let g := (ringDraw a).1.drop ringMapWidth
  basisTableA a.μ (powers (batchDraw a).1 (a.rest.length + 1)) ((⟨ringTarget a.slices f g, a.point, f, g⟩ : RingOut).claim a.layout :: a.rest)

/-- Word `o` of the opening's frame, for the call entered at `m0`. -/
def ofr (m0 : MachineData) (o : Nat) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 openFrame + BitVec.ofNat 64 o

section
variable [Kraken.Labels]

/-- A word of the opening's frame. -/
def OfrWord (m0 : MachineData) (o v : Nat) (m : MachineData) : Prop := WordAt m.dmem (ofr m0 o) 8 v

/-- **The words that the checks leave in the frame**, by their offset: the call's arguments; the number of all claims, the ring claim with the others; the place of the ring claim's block in the stack; and a `tracing`
span of no subscriber at 440. The two last are the caller's stack arguments. -/
def openKept (a : OpenArgs) : List (Nat × Nat) :=
  [(16, a.stackVec.toNat), (72, a.μ), (88, a.rest.length + 1), (128, a.claims.toNat), (216, 1), (256, a.data.toNat), (272, ringBlock a.μ a.layout), (280, a.ps.toNat), (336, a.config.toNat), (440, 2), (472, 0),
    (18064, a.rest.length), (18072, a.ring.toNat)]

/-- **No argument has changed but the sponge**: memory is as at the entry, outside the stack, the runtime's memory and the sponge's bytes. -/
def OpenQuiet (S : Nat) (σ : RtState) (a : OpenArgs) (m0 m : MachineData) : Prop :=
  SameOutside m0.dmem m.dmem fun p ↦ σ.own p ∨ scratch m0 S p ∨ (m0.dmem.get? p).isNone ∨ InRange a.ps ProverAsm.Statement.Transcript.stateSize p

section
variable (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : OpenArgs) (m0 : MachineData) (σ' : RtState) (own : List (BitVec 64 × Nat)) (m : MachineData)

/-- What the first two cuts keep: the call's frame, no dispatch so far, so the scratches' lines are the entry's; the words; the blocks that the call took. -/
structure OpenBase : Prop where
  kept : CallKept rt S σ T pool wp tb cell sc openFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' sc.lines own m
  quiet : OpenQuiet S σ a m0 m
  words : ∀ w ∈ openKept a, OfrWord m0 w.1 w.2 m
  owned : ∀ b ∈ a.owned, b ∈ own

/-- **Directive 86: the checks are done.** RBX is the number of ring claims, one; R14 and R13 are the start and the end of the ring claim's block in the stack, each cut off at the stack's end, and frame word 80 is the
address of the start. Frame word 104 is the buffer of the ring claims. -/
structure AtRing : Prop where
  base : OpenBase rt S σ T pool wp tb cell sc a m0 σ' own m
  transcript : TranscriptAt own a.ps (transcriptState a.sponge a.proof a.openings) m
  one : reg m .rbx = 1
  lo : (reg m .r14).toNat = min (ringBlock a.μ a.layout) a.stack.length
  hi : (reg m .r13).toNat = min (ringBlock a.μ a.layout + 2 ^ (a.layout.placement qkeccak).variableCount) a.stack.length
  start : OfrWord m0 80 (a.stackBuf.toNat + 8 * min (ringBlock a.μ a.layout) a.stack.length) m
  ringClaims : OfrWord m0 104 a.ringBufs.claims.toNat m

/-- **Directive 1627: the ring switch is done.** The sixteen challenges are drawn; the coordinate weights are at 5248; the `Vec` at 232 has one state of the ring switch, `sp`, with the claim's point, `pp`, and its slices. -/
structure AtBatch : Prop where
  base : OpenBase rt S σ T pool wp tb cell sc a m0 σ' own m
  transcript : TranscriptAt own a.ps (transcriptState (ringDraw a).2 a.proof a.openings) m
  weights : EsAt m.dmem (ofr m0 5248) (coordinateWeights (ringDraw a).1)
  states : ∃ sp pp : BitVec 64, VecAt m.dmem (ofr m0 232) sp 1 ∧ VecEAt m.dmem sp pp a.point ∧ EsAt m.dmem (off sp 24) a.slices ∧ Held own sp proveStateBytes ∧ Held own pp (24 * a.point.length)

/-- **A buffer that the return frees**: its capacity is at `c` and its address at `p`; where the capacity is not 0, it is a held block. -/
def FreedAt (c p : BitVec 64) : Prop := ∃ n q : Nat, WordAt m.dmem c 8 n ∧ WordAt m.dmem p 8 q ∧ (n ≠ 0 → ∃ k, (BitVec.ofNat 64 q, k) ∈ own)

/-- **Directive 3574, the call of the recursive prover, as the opening's return needs it.** `lines` are the scratches' lines after the dispatch on the way.

- `claims`: the one deferred ring claim, at `e`, in a block that frame words 40 and 136 name; its first two words are its point's buffer. Words 208 and 104 differ, as there is a claim to free, and word 216 counts it.
- `powers`: the powers of the batching challenge, at 344.

What the recursive prover gets is `RecEntry`, for the same state with the return address pushed. -/
structure AtRecCall (lines : Nat → BitVec 64 × Nat) : Prop where
  kept : CallKept rt S σ T pool wp tb cell sc openFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines own m
  claims : ∃ e : BitVec 64, OfrWord m0 40 e.toNat m ∧ (∃ k, (e, k) ∈ own) ∧ (∃ n, n ≠ 0 ∧ OfrWord m0 136 n m) ∧ FreedAt own m e (off e 8)
  count : OfrWord m0 216 1 m ∧ ∃ x y, x ≠ y ∧ OfrWord m0 208 x m ∧ OfrWord m0 104 y m
  powers : FreedAt own m (ofr m0 344) (ofr m0 352)

end
end

end ProverAsm.Contract.Whir

end
