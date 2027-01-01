module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Facts
public import ProverX64V3Clmul.KeccakGkr.Frame

/-!
# `prove_layer`'s run invariant (x86-64)

What every cut of `prove_layer`'s body carries about the heap, the runtime, the transcript and the
dispatch's shared memory, from the entry to the machine's state `d` with the runtime at `σc`
(`LRun`):

- the run's effect on the runtime (`KeccakGkr.Frame`): memory changed only where the runtime owned
  it, in what the call may write (`Wr`: its stack, the result, the scratch's blocks, the transcript,
  the bytes the dispatches may write), in what it gave back (`Gv'`: the entry's lines and the
  proof's old block) and where it was unmapped;
- the entry's live blocks of positive size still live, but the proof's old block and the entry's
  lines (the scratch's and the claim's among them);
- the blocks `bl` the run holds (handed out since the entry, not yet given back): live, their bytes
  the runtime's, unmapped, an old line's or the proof's old block's at the entry (`Prov`), none of
  them shared, the transcript's or its blocks';
- the dispatch's shared memory with the lines `lines`, from `Prov` too, none of it on the stack, in
  the transcript or its blocks (`DispAt`, which each of the four dispatch sites keeps: `DispKit`'s
  `RunAt.of_disp` in lane B's terms);
- the transcript with the sponge `sp'`, the proof `pf'` in its block `pv`, from `Prov`;
- the workers' array the entry's.

The cuts' facts are `LRun` and the registers' and words' meaning in the model, which each segment
states.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (PsHeap psSize InRegions Region ProverStateAt VecHdr)
open ProverX64V3Clmul.KeccakGkr.Prove (scratchBlocks)
open LeanVM.Parameters LeanVM.Protocol.Compile

@[expose] public section

variable [Kraken.Labels]

/-- A byte of one of the entry's lines. -/
def oldLine (c : LCall) (p : BitVec 64) : Prop :=
  ∃ i < c.X.T, InRange (lineBlock (c.lines i)).1 (lineBlock (c.lines i)).2 p

/-- A byte of the proof's block at the entry. -/
def ProofB (c : LCall) (p : BitVec 64) : Prop := InRegions (c.h.proof.block 1) p

/-- **What the call writes itself or lets a callee write**, besides the heap it is handed: its
stack and return address, the result's `456` bytes, the scratch's blocks, the transcript's `288`
bytes, the bytes the dispatches may write (`X.W` of the entry's lines, in the entry's memory). -/
def Wr (c : LCall) (p : BitVec 64) : Prop :=
  scratchRet c.m0 c.N p ∨ InRange c.out 456 p ∨ InRegions (scratchBlocks c.tb c.pdb) p ∨
    InRange c.ps psSize p ∨ c.X.W c.lines c.m0.dmem p

/-- A byte the run may hand out: the runtime's, unmapped, an old line's or the proof's old block's
at the entry. -/
def Prov (c : LCall) (p : BitVec 64) : Prop :=
  c.σ.own p ∨ Unm c.m0 p ∨ oldLine c p ∨ ProofB c p

/-- The transcript's heap with its proof's block `pv`. -/
def hT (c : LCall) (pv : VecHdr) : PsHeap := { c.h with proof := pv }

/-- **The run so far**, from the entry `c.m0` to `d`, the runtime at `σc`, the run holding the
blocks `bl`, the dispatch's lines `lines`, the transcript's sponge `sp'`, proof `pf'` in the block
`pv`. -/
structure LRun (c : LCall) (lines : Nat → BitVec 64 × Nat) (bl : List Region) (sp' : Sponge)
    (pf' : List UInt8) (pv : VecHdr) (σc : RtState) (d : MachineData) : Prop where
  frame : ProverX64V3Clmul.KeccakGkr.Frame c.rt c.σ σc (fun p ↦ Wr c p ∨ ProofB c p ∨ InRegions bl p)
    (fun p ↦ oldLine c p ∨ ProofB c p) c.m0 d
  keep : ∀ b ∈ c.σ.live, 0 < b.2 → b ∉ c.h.proof.block 1 →
    (∀ i < c.X.T, b ≠ lineBlock (c.lines i)) → b ∈ σc.live
  blocks : ∀ b ∈ bl, b ∈ σc.live ∧ 0 < b.2 ∧ ∀ p, InRange b.1 b.2 p → Prov c p
  blApart : bl.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2
  blOff : ∀ b ∈ bl, ∀ p, InRange b.1 b.2 p → ¬c.X.Shared lines d.dmem p ∧
    ¬InRange c.ps psSize p ∧ ¬InRegions (hT c pv).blocks p
  disp : ProverX64V3Clmul.Mle.FillTab.DispAt c.X σc lines d.dmem
  linesFrom : ∀ i < c.X.T, ∀ p, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 p →
    Prov c p
  stackX : ∀ q, scratchRet c.m0 c.N q ∨ InRange c.ps psSize q ∨ InRegions (hT c pv).blocks q ∨
    InRegions c.rs q → ¬c.X.Shared lines d.dmem q
  ps : ProverStateAt σc d.dmem c.ps sp' pf' c.os (hT c pv)
  pvFrom : ∀ p, InRegions (pv.block 1) p → InRegions (c.h.proof.block 1) p ∨ Prov c p
  arr : 2 ≤ c.X.T → ∀ q, InRange c.X.wp (workerBytes * c.X.T) q →
    d.dmem.get? q = c.m0.dmem.get? q

/-- `LRun` at some runtime state. -/
def LRunE (c : LCall) (lines : Nat → BitVec 64 × Nat) (bl : List Region) (sp' : Sponge)
    (pf' : List UInt8) (pv : VecHdr) (d : MachineData) : Prop :=
  ∃ σc, LRun c lines bl sp' pf' pv σc d

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer
