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
| the recursive prover returned | 3575 | `AtRecBack` |
| the opening returned | | `OpenReturned` |

`RingSpec` (`Contract/Whir/X64.lean`) is the stretch from the first to the second. What the return needs of the third is in the frame and in two blocks that the recursive prover does not get.
-/

@[expose] public section

namespace ProverAsm.Contract.Whir

open NativeRustcX64 Kraken.X64
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Prove.Cut
open ProverAsm.Model.Whir.StackOpen
open ProverAsm.Model.Transcript (ProverState)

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
  state : ProverStateAt m.dmem a.ps a.sponge a.proof a.openings a.psBufs
  one : reg m .rbx = 1
  lo : (reg m .r14).toNat = min (ringBlock a.μ a.layout) a.stack.length
  hi : (reg m .r13).toNat = min (ringBlock a.μ a.layout + 2 ^ (a.layout.placement qkeccak).variableCount) a.stack.length
  start : OfrWord m0 80 (a.stackBuf.toNat + 8 * min (ringBlock a.μ a.layout) a.stack.length) m
  ringClaims : OfrWord m0 104 a.ringBufs.claims.toNat m

/-- **The held blocks at directive 1627**: the block `sb` of the ring switch's one state, the block `pt` of its copy of the point, where its capacity `ct` is not 0, and the blocks that the call took. -/
def batchOwn (sb pt : BitVec 64 × Nat) (ct : Nat) : List (BitVec 64 × Nat) := sb :: ((if ct = 0 then [] else [pt]) ++ (a.owned ++ a.psBufs.blocks))

/-- **Directive 1627: the ring switch is done.** The sixteen challenges are drawn; the coordinate weights are at 5248; the `Vec` at 232 has one state of the ring switch, in the block `sb`, with the claim's point, in
the block `pt`, and its slices. -/
structure AtBatch (sb pt : BitVec 64 × Nat) (cb ct : Nat) : Prop where
  base : OpenBase rt S σ T pool wp tb cell sc a m0 σ' (batchOwn a sb pt ct) m
  state : ProverStateAt m.dmem a.ps (ringDraw a).2 a.proof a.openings a.psBufs
  weights : EsAt m.dmem (ofr m0 5248) (coordinateWeights (ringDraw a).1)
  states : VecAt m.dmem (ofr m0 232) sb.1 1 ∧ UsizeAt m.dmem (ofr m0 232) cb ∧ sb.2 = proveStateBytes * cb
  point : VecEAt m.dmem sb.1 pt.1 a.point ∧ UsizeAt m.dmem sb.1 ct ∧ (ct ≠ 0 → pt.2 = 24 * ct)
  slices : EsAt m.dmem (off sb.1 24) a.slices

/-- **The blocks that the return frees**: the block `e` of the deferred claims; the buffer `pt` of the one claim's point, where its capacity `ct` is not 0; the buffer `pw` of the powers of the batching
challenge, where its capacity `cw` is not 0. -/
def openFreed (e pt pw : BitVec 64 × Nat) (ct cw : Nat) : List (BitVec 64 × Nat) := e :: ((if ct = 0 then [] else [pt]) ++ if cw = 0 then [] else [pw])

/-- **What the return needs of the frame.**

- `claims`, `cap`, `size`: the block of the deferred claims is at word 40, its capacity at 136.
- `count`, `one`: word 216 counts the one claim, and words 208 and 104 differ, as there is a claim to free.
- `point`: the claim's first two words are the capacity and the address of its point's buffer.
- `powers`: the capacity and the address of the powers' buffer.
- `held`, `distinct`: the buffers to free are held blocks, no two of them one. -/
structure OpenFrees (e pt pw : BitVec 64 × Nat) (ct cw : Nat) : Prop where
  claims : OfrWord m0 40 e.1.toNat m
  cap : ∃ n, n ≠ 0 ∧ OfrWord m0 136 n m
  size : 16 ≤ e.2
  count : OfrWord m0 216 1 m
  one : ∃ x y, x ≠ y ∧ OfrWord m0 208 x m ∧ OfrWord m0 104 y m
  point : WordAt m.dmem e.1 8 ct ∧ WordAt m.dmem (off e.1 8) 8 pt.1.toNat
  powers : OfrWord m0 344 cw m ∧ OfrWord m0 352 pw.1.toNat m
  held : ∀ b ∈ openFreed e pt pw ct cw, b ∈ own
  distinct : (openFreed e pt pw ct cw).Nodup

/-- **Directive 3574, the call of the recursive prover, as the opening's return needs it.** `lines` are the scratches' lines after the dispatch on the way. What the recursive prover gets is `AtRecArgs`
(`OpenTerms.lean`), and from it `RecEntry`, for the same state with the return address pushed. -/
structure AtRecCall (lines : Nat → BitVec 64 × Nat) (e pt pw : BitVec 64 × Nat) (ct cw : Nat) : Prop where
  kept : CallKept rt S σ T pool wp tb cell sc openFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines own m
  frees : OpenFrees m0 own m e pt pw ct cw

/-- **Directive 3575: the recursive prover returned** with `al` in AL and the transcript `ps`, whose buffers are none of those to free. -/
structure AtRecBack (lines : Nat → BitVec 64 × Nat) (e pt pw : BitVec 64 × Nat) (ct cw : Nat) (ps : ProverState) (al : Nat) : Prop where
  kept : CallKept rt S σ T pool wp tb cell sc openFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines own m
  frees : OpenFrees m0 own m e pt pw ct cw
  al : (reg m .rax).toNat % 256 = al
  transcript : TranscriptAt (own.filter fun b ↦ b ∉ openFreed e pt pw ct cw) a.ps ps m

/-- **The opening returned** with `al` in AL and the transcript `ps`: the registers it keeps; the runtime and the pool, which lost no block but the call's own; what may have changed, and what stays data
memory; the transcript in the caller's `ProverState`, its buffers live. -/
structure OpenReturned (ps : ProverState) (al : Nat) (st : MachineState) : Prop where
  pc : st.pc = retOf m0
  rsp : rspOf st.data = rspOf m0 + 8#64
  al : (reg st.data .rax).toNat % 256 = al
  saved : SavedOff (fun p ↦ RtMem σ T sc.lines m0.dmem p ∨ InRegions (a.owned ++ a.psBufs.blocks) p) m0 st.data
  df : st.data.df = false
  inTask : WordAt st.data.dmem (tb + addrOf inTaskDtpoffLabel) 1 0
  mem : SameOutside m0.dmem st.data.dmem fun p ↦ DispatchMem S σ pool wp T sc m0 p ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 p ∨ InRegions ((a.ps, proverStateBytes) :: (a.owned ++ a.psBufs.blocks)) p
  run : ∃ σ' lines' own, DispatchRt rt σ σ' pool wp cell T sc (a.owned ++ a.psBufs.blocks) lines' m0 st.data ∧ TranscriptAt own a.ps ps st.data ∧ ∀ b ∈ own, b ∈ σ'.live

end
end

end ProverAsm.Contract.Whir

end
