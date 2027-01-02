module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.Contract
public import ProverX64V3Clmul.KeccakGkr.Frame
public import ProverX64V3Clmul.Mle.FillTab.Disp
public import ProverAsm.Runtime.BarFix

/-!
# `open`'s run invariant (x86-64)

What each cut of `open`'s body carries about the heap, the runtime, the transcript and the dispatch's shared memory (`ORun`), from the entry to the machine's state `d` with the runtime at `σc`.

It is `LRun` of `prove_layer` with one difference: the call takes the blocks of its moved arguments. A moved block that is not freed yet is one of the blocks `bl` that the run holds, so the run starts with all four.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (PsHeap psSize InRegions Region ProverStateAt VecHdr)
open LeanVM.Parameters LeanVM.Protocol.Compile

@[expose] public section

variable [Kraken.Labels]

/-- A byte of one of the entry's lines. -/
def oldLine (c : OCall) (p : BitVec 64) : Prop := ∃ i < c.X.T, InRange (lineBlock (c.lines i)).1 (lineBlock (c.lines i)).2 p

/-- The blocks that the call takes: the proof's old one and those of the moved arguments. -/
def OCall.takes (c : OCall) : List Region := c.h.proof.block 1 ++ c.mv.taken

/-- What the call gives back to the runtime: the entry's lines and the blocks that it takes. -/
def Given (c : OCall) (p : BitVec 64) : Prop := oldLine c p ∨ InRegions c.takes p

/-- **What the call writes itself or lets a callee write**, besides the heap that it is handed: its stack, the result's `48` bytes, the transcript's `288`, the bytes that the dispatches may write. -/
def Wr (c : OCall) (p : BitVec 64) : Prop := scratch c.m0 c.N p ∨ InRange c.out 48 p ∨ InRange c.ps psSize p ∨ c.X.W c.lines c.m0.dmem p

/-- A byte that the run may hand out: the runtime's, unmapped, or one that the call gives back, at the entry. -/
def Prov (c : OCall) (p : BitVec 64) : Prop := c.σ.own p ∨ Unm c.m0 p ∨ Given c p

/-- The transcript's heap with its proof's block `pv`. -/
def hT (c : OCall) (pv : VecHdr) : PsHeap := { c.h with proof := pv }

/-- **The run so far**, from the entry `c.m0` to `d`, the runtime at `σc`, the run holding the blocks `bl`, the dispatch's lines `lines`, the transcript's sponge `sp'`, proof `pf'` in the block `pv`. -/
structure ORun (c : OCall) (lines : Nat → BitVec 64 × Nat) (bl : List Region) (sp' : Sponge) (pf' : List UInt8) (pv : VecHdr) (σc : RtState) (d : MachineData) : Prop where
  frame : ProverX64V3Clmul.KeccakGkr.Frame c.rt c.σ σc (Wr c) (Given c) c.m0 d
  ret : retOf {d with regs := c.m0.regs} = retOf c.m0
  hole : HoleKept c.m0 d
  keep : ∀ b ∈ c.σ.live, 0 < b.2 → b ∉ c.takes → (∀ i < c.X.T, b ≠ lineBlock (c.lines i)) → b ∈ σc.live
  newLive : ∀ b ∈ σc.live, b ∉ c.σ.live → ∀ p, InRange b.1 b.2 p → Prov c p
  blocks : ∀ b ∈ bl, b ∈ σc.live ∧ 0 < b.2 ∧ ∀ p, InRange b.1 b.2 p → Prov c p
  blApart : bl.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2
  blOff : ∀ b ∈ bl, ∀ p, InRange b.1 b.2 p → ¬c.X.Shared lines d.dmem p ∧ ¬InRange c.ps psSize p ∧ ¬InRegions (hT c pv).blocks p
  disp : ProverX64V3Clmul.Mle.FillTab.DispAt c.X σc lines d.dmem
  linesFrom : ∀ i < c.X.T, ∀ p, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 p → Prov c p
  stackX : ∀ q, scratchRet c.m0 c.N q ∨ InRange c.argP 24 q ∨ InRange c.ps psSize q ∨ InRegions (hT c pv).blocks q ∨
    InRegions ((c.out, 48) :: (c.ca, 456) :: (c.ea, 24) :: (c.ia, 72) :: Prove.claimBlocks c.pb c.wb) q → ¬c.X.Shared lines d.dmem q
  ps : ProverStateAt σc d.dmem c.ps sp' pf' c.os (hT c pv)
  pvFrom : ∀ p, InRegions (pv.block 1) p → Prov c p
  since : 2 ≤ c.X.T → CallSince c.X.T c.X.p c.X.wp c.takes c.σ c.lines c.m0.dmem σc lines d.dmem

end

end ProverX64V3Clmul.KeccakGkr.OpenFn
