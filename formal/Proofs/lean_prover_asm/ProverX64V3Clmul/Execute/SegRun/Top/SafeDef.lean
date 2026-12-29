module

public import ProverX64V3Clmul.Execute.SegRun.Top.AgreeObjsDef
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Call
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Free

/-!
# Part of `Safe` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.Safe`:
`obj_safe`, `Safe`, `live_safe`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverX64V3Clmul.Hints

open ProverX64V3Clmul.Execute.WalkMem

open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)

open ProverAsm.Commit.X64 (not_inRange_of_apart')

public section

variable [Host] {c : Ctx} {σ : RtState} {lv : List Region} {tb : Option GPowHdr} {d : DataMem}

/-- **A safe byte**: good (data memory the runtime does not own), off the call's stack and return
address. -/
@[expose] def Safe (c : Ctx) (σ : RtState) (d : DataMem) (p : BitVec 64) : Prop :=
  Good σ d p ∧ ¬ scratchRet c.m0 (c.S + segRunFrame) p

/-- A live block's bytes are safe. -/
theorem Sofar.live_safe (h : Sofar c σ lv tb d) {x : Region} (hx : x ∈ σ.live) {p : BitVec 64}
    (hp : InRange x.1 x.2 p) : Safe c σ d p :=
  ⟨live_good h.apart hx hp,
    not_inRange_of_apart' (h.stackLive x hx) (h.apart.2.2 x hx).2.1 h.stack_noWrap hp⟩

/-- An object's bytes are safe. -/
theorem Sofar.obj_safe (hL : Layout c) (h : Sofar c σ lv tb d) {r : Region} (hr : r ∈ objRegions c)
    {p : BitVec 64} (hp : InRange r.1 r.2 p) : Safe c σ d p := by
  have hw := h.wOk p (.inr ⟨r, List.mem_append_left _ hr, hp⟩)
  exact ⟨⟨hw.1, hw.2.2.2.2⟩,
    not_inRange_of_apart' (h.objsOff r hr) (hL.objs_noWrap r hr) h.stack_noWrap hp⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top
