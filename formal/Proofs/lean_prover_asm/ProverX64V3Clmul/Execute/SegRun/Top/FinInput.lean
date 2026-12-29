module

public import ProverX64V3Clmul.Execute.SegRun.Top.FinObjs
public import ProverX64V3Clmul.Execute.SegRun.Top.RoOff
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.MemBack
import ProverX64V3Clmul.Execute.ExecOnce.CallPlaced
import ProverAsm.Heavy

/-!
# What `finish` takes of the pool, at its start (x86-64)

`FinInput.of_site`: `FinInput` at a point of `segments::run` that has the pool (`AtSite`). A dispatch writes only what the call may write
(`PoolHeld.wr`), none of it `TABLE`'s, read by the environment (`hE`) or read-only (`ro_quiet`). The links' static empty group is one of the
call's read-only constants (`EmptyGroupOk`). `AtFin.finInput`: the same at `finish`'s start. It holds of each context `c`, so also after a setup of the pool in the call.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg)
open ProverX64V3Clmul.Execute.WalkMem (EmptyGroupOk)
open ProverX64V3Clmul.Hints (GPowHdr)

public section

variable [Host] {c : Ctx} {P : PoolPlace} {σ : RtState} {l : Nat → BitVec 64 × Nat} {lv rs : List Region} {tb : Option GPowHdr} {d : DataMem}

/-- **`FinInput` where the call has the pool.** `h0`: the pool is the calling thread's; `hR`: the call's read-only bytes are off the pool's statics;
`hK`: the workers' kit reads read-only bytes; `hE`: no dispatch writes what the environment reads; `hG`: the links' static empty group, of the objects (`ObjsHeld`). -/
theorem FinInput.of_site (S : PoolSite c P σ l tb lv d) (hh : PoolHeld c P σ l d) (h0 : P.tbs 0 = c.σ0.tls 0) (so : Sofar c σ lv tb d) (hR : RoOff c) (hK : Merge.KitImage c)
    (hE : ∀ q, c.E.reads (c.virt d) q → ¬ EnvW c q) (hG : EmptyGroupOk σ d c.ma rs) : FinInput c P σ l tb d where
  env q hq := ⟨hh.wr q hq, fun h ↦ quiet_siteW (S.table q h).1 hq, fun h ↦ hE q h (hh.wr q hq), fun h ↦ quiet_siteW (ro_quiet so S hh h0 hR h).1 hq⟩
  kit := hK
  group ctrl h1 h2 q hq h := by
    obtain ⟨-, -, -, ⟨-, rfl⟩, -⟩ := hG ctrl h1 h2
    exact quiet_siteW (ro_quiet so S hh h0 hR (roByte_of ExecOnce.emptyGroup_mem hq)).1 h

/-- **`FinInput` at `finish`'s start**, from three facts of the call. `hE`: no dispatch writes what the environment reads. -/
theorem AtFin.finInput {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat} {es : List ProverAsm.Model.Trace.Emit} {bl own : List Region}
    {st : MachineState} (h : AtFin c s t yp p n es bl own σ tb st) (S : AtSite c P σ l tb (bl ++ own) st.data.dmem)
    (hh : PoolHeld c P σ l st.data.dmem) (hR : RoOff c)
    (hK : Merge.KitImage c) (hE : ∀ q, c.E.reads (c.virt st.data.dmem) q → ¬ EnvW c q) : FinInput c P σ l tb st.data.dmem := by
  obtain ⟨_, _, _, _, _, -, -, -, -, ho, -⟩ := h.model
  obtain ⟨_, _, _, _, _, _, _, O⟩ := ho.parts
  have hT : 0 < c.threads := by
    obtain ⟨_, _, -, -, -, -, h1⟩ := S.ready.1.1
    exact h1
  exact .of_site S.toPoolSite hh ((S.ctx.tls 0 hT).2.2.2.2.1.symm.trans (congrFun h.base.sofar.threads.1 0)) h.base.sofar hR hK hE O.group

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.FinInput.of_site
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.AtFin.finInput
