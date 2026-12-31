module

public import ProverAsm.Contract.Prove.LinkPairwise
public import ProverX64V3Clmul.Execute.SegRun.Top.ClaimsJoin
public import ProverX64V3Clmul.Execute.ExecOnce.RowsHeld
import ProverAsm.Heavy

/-!
# The definitions of the frozen `completedEvents` that are not on main, or mean something else there (x86-64)

The text is that of `eb503720c4`. `EventsAt`, `AllocationAbort`, `ClaimStop`, `ClaimRoom`: main has no definition of the name. `ColdSite`: main has the name, but its `ImageLink` lets two tables of equal bytes be
at one address. Here it has the frozen words, with `ImageLinkPairwise`, which has the frozen words of `ImageLink`.

All other names of the text are main's.
-/

namespace Frozen.P06

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement (AtAllocFailure)
open ProverAsm.Statement.TranscriptTier (Region VecHdr VecHdrAt InRegions)
open ProverAsm.Contract.Prove.EntryImage (Image imageRegions ColdAt ImageLinkPairwise)
open ProverAsm.Model.Trace (Emit)
open LeanVM.Semantics (KeccakState)
open ProverX64V3Clmul
open ProverX64V3Clmul.Execute
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)


@[expose] public section

/-- **The rows and the Keccak inputs in memory** (frozen text): each table has the steps' rows in order with the counts before each step, and each Keccak input has its 25 words. -/
def EventsAt (d : DataMem) (rows lanes : BitVec 64) (es : List Emit) (ks : Array KeccakState)
    (blocks : List Region) : Prop :=
  ∃ (rh : List WalkMem.RowsHdr) (hk : VecHdr),
    blocks = WalkMem.rowSetBlocks rh ++ hk.block WalkMem.lanesBytes ∧
    (rh.length = 6 ∧ ∀ j < 6,
      let rs := WalkMem.stepRows j [] es
      let h := WalkMem.tableHdr rh j
      WalkMem.RowsAt d (rows + BitVec.ofNat 64 (32 * j)) h rs.length ∧
      ∀ i fs, rs[i]? = some fs → ∀ f ∈ fs,
        WordAt d (WalkMem.rowAddr h (WalkMem.rowBytes.getD j 0) i + BitVec.ofNat 64 f.1)
          f.2.1 f.2.2) ∧
    VecHdrAt d lanes hk ks.size ∧
    ∀ j (hj : j < ks.size) i (_ : i < 25),
      WordAt d (hk.ptr + BitVec.ofNat 64 (WalkMem.lanesBytes * j + 8 * i)) 8 ks[j][i].toNat

/-- **A failed allocation's entry that ends the process** (frozen text). -/
def AllocationAbort [Kraken.Labels] (st : MachineState) : Prop :=
  AtAllocFailure st ∧ AbortStop st

/-- **A stop of a claim** (frozen text): a failed allocation that ends the process, or `resume_unwind`. -/
def ClaimStop [Kraken.Labels] (st : MachineState) : Prop :=
  AllocationAbort st ∨ st.pc = Kraken.label! resumeUnwindLabel

/-- **The stack of a claim** (frozen text): `Sd` holds the worker's and the interpreter's frames and the library, and fits below the dispatch. -/
def ClaimRoom (libcStack Sw Sd S : Nat) : Prop :=
  libcStack + 3168 + 2800 + SegRun.workerFrame ≤ Sd ∧ Sd ≤ Sw ∧
    Sd + drainFrame + 232 ≤ S

/-- **The site of a dispatch with no pool** (frozen text): `SegRun/Top/ColdWalk.lean` at `eb503720c4`, with the frozen `ImageLink`. -/
structure ColdSite [Kraken.Labels] (I : Image) (c : SegRun.Top.Ctx) (σ : RtState) (tb : BitVec 64) (off : Nat) (line : BitVec 64 × Nat) (d : DataMem) : Prop where
  cold : ColdAt I c.rt σ tb off line (c.virt d)
  link : ImageLinkPairwise I tb
  sub : ProverAsm.Contract.Prove.EntryImage.setupImage.Sub I
  topo : TopologyAt c.threads d
  two : 2 ≤ c.threads
  lt : c.threads < 2 ^ 64
  rt : RtPre c.rt (c.S + segRunFrame) σ (c.virt d)
  stk : ∀ q, scratchRet c.m0 (c.S + segRunFrame) q →
    ¬ ProverAsm.Statement.Commit.X64.InRegions (imageRegions I tb) q ∧ ¬ InRange (lineBlock line).1 (lineBlock line).2 q

end

public section

/-- The frozen site is one of main's. -/
theorem ColdSite.main [Kraken.Labels] {I : Image} {c : SegRun.Top.Ctx} {σ : RtState} {tb : BitVec 64} {off : Nat} {line : BitVec 64 × Nat} {d : DataMem} (h : ColdSite I c σ tb off line d) :
    SegRun.Top.ColdSite I c σ tb off line d :=
  { h with link := h.link.imageLink }

end

end Frozen.P06

#guard_axioms Frozen.P06.ColdSite.main
