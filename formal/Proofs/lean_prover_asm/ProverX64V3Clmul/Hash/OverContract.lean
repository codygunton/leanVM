module

public import ProverX64V3Clmul.Runtime.AllocAbortOf
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Over.Spec
public import ProverX64V3Clmul.Hash.OverSpec
public import ProverX64V3Clmul.Hash.Cap

/-!
# `Segment::over` meets its contract (x86-64), its `reserve_rehash` proved

`segmentOver_E`: `OverE`, the contract under a claim's run, from the run's facts (`RunCfg.Ok`) and the ingested functions placed.
-/

namespace ProverX64V3Clmul.Hash

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegWalk (OverE OverRehashFor)

public section

variable [Host] {k kc kr : Nat} {E : RunCfg} {T : Nat}

/-- **`Segment::over` meets `OverE`** with any stack of the runtime's bytes and `360` more. -/
theorem segmentOver_E (hE : E.Ok) (hp : Placed ProverX64V3Clmul.Execute.SegmentOver.code k)
    (hr : Placed ProverX64V3Clmul.Execute.SegmentsOverClosure0.code kr) (hc : Placed Std.AllocGlobal.code kc)
    (hT : E.rt.budget + 360 ≤ T) : OverE E E.rt T := by
  obtain ⟨S, rfl⟩ : ∃ S, T = S + 112 + 176 := ⟨T - 288, by omega⟩
  have hg : OverRehashFor E E.Stp (2 ^ 32) (S + 112) :=
    overRehash_for hr hE (((HashCap.fallible_alloc hc hE (fun σ ↦ hE.mallocFn (Nat.le_refl _) σ) (hE.memsetFn (Nat.le_refl _))
      (by omega)).mono (by decide)).weaken fun _ h ↦ have a := ProverX64V3Clmul.Runtime.AllocAbort.of_stop h; hE.stop _ a.1 a.2)
      (fun σ n ↦ hE.freeFn (by omega) σ n) (hE.memmoveFn (by omega))
  exact ProverX64V3Clmul.Execute.SegWalk.Callee.Over.over_E hE hp hg

end

end ProverX64V3Clmul.Hash

#guard_axioms ProverX64V3Clmul.Hash.segmentOver_E
