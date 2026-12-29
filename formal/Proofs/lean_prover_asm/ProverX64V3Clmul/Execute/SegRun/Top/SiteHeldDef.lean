module

public import ProverX64V3Clmul.Execute.SegRun.Top.PassPre
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Stack
public import ProverX64V3Clmul.Execute.SegRun.Top.SiteDef

/-!
# Part of `Site` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.Site`:
`SiteW`, `PoolHeld`, `EnvW`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Pool.FinishCall (SiteG)

@[expose] public section

variable [Kraken.Labels]

/-- **The bytes that a dispatch may change beside its job**: `IN_TASK`, the pool's memory and what its threads write at any time, the scratches. -/
def SiteW (F : SiteG) (q : BitVec 64) : Prop :=
  InRange F.it 1 q ∨ (2 ≤ F.T ∧ (PoolMem F.p F.wp F.T F.d q ∨ LateMem F.σ F.T F.tbs q)) ∨ ∃ i < F.T, InScratch (scratchCell (F.tbs i) F.off) (F.lines i) q

/-- **A byte that a dispatch in the call may change**: one that the pool's environment writes, or one that was the runtime's, unmapped or the caller's blocks' at the entry. -/
def EnvW (c : Ctx) (q : BitVec 64) : Prop :=
  c.E.writes c.m0 q ∨ c.σ0.own q ∨ (c.m0.dmem.get? q).isNone ∨ InRegions c.bl0 q

/-- **What a dispatch may change of the pool the call may write**, beside `PoolSite`: `fit`, the pool's `SCRATCH` is at the offset of the link; `wr`, at the entry a
fact of the caller's environment, later kept: a line or a thread's record that comes later is the runtime's memory. -/
structure PoolHeld (c : Ctx) (P : PoolPlace) (σ : RtState) (l : Nat → BitVec 64 × Nat) (d : DataMem) : Prop where
  fit : ScratchDtpoff P.off
  wr : ∀ q, SiteW (site c P σ l d) q → EnvW c q

end

end ProverX64V3Clmul.Execute.SegRun.Top
