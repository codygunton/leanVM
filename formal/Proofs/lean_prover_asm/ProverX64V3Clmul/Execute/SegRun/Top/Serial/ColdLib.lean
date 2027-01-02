module

public import ProverX64V3Clmul.Execute.SegRun.Top.ColdStart
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.FreshLib
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Launch
import ProverAsm.Heavy

/-!
# What a call takes after a setup of the pool (x86-64)

`CallLib.cold`: the placed code, the callees' contracts and the address facts of the call `c` hold of the context that starts at the end of the pool's setup
(`ColdStart`, `coldCtx`). So the passes, the merge, `finish` and the return after the setup need no second list of premises.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (CallLib)
open ProverX64V3Clmul.Hints (GPowHdr)

public section

variable [Host] {I : Image} {c : Ctx} {P : PoolPlace} {σ σ1 : RtState} {off off' Sd : Nat} {line : BitVec 64 × Nat} {lv : List Region}
  {tb : Option GPowHdr} {d d1 : DataMem} {tls cell q : BitVec 64}

/-- **A byte of the program's at the entry**, in none of the caller's blocks, after the setup. -/
theorem ColdStart.stay (h : ColdStart I c P σ σ1 off line lv tb d d1) (h1 : ¬ c.σ0.own q) (h2 : ¬ InRegions c.bl0 q) (h3 : (c.m0.dmem.get? q).isSome) :
    ¬ σ1.own q ∧ ¬ InRegions lv q ∧ (d1.get? q).isSome := by
  have a : ¬ σ.own q := fun ho ↦ by
    rcases h.before.own q ho with h | h | h
    · exact h1 h
    · rw [Option.isNone_iff_eq_none.1 h] at h3
      cases h3
    · exact h2 h
  have b := h.before.kept q (fun h ↦ h.elim h1 h2) h3
  have m := h.step.move.stay (q := q) b a fun _ h ↦ h.elim
  exact ⟨m.2.1, fun ⟨b, hb, hin⟩ ↦ h.before.lv_not_entry hb h1 h2 h3 hin, m.1⟩

/-- **What the passes and the dispatches take, in the one context after the pool's setup.** -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.Top.Serial.CallLib.cold (L : CallLib c tls cell off' Sd)
    (h : ColdStart I c P σ σ1 off line lv tb d d1) : CallLib (coldCtx c P σ1 (coldLines line) lv tb d1) tls cell off' Sd where
  code := L.code
  join := L.join.fresh h.start (fun _ h1 h2 h3 ↦ h.stay h1 h2 h3) (fun p hp hq ↦ h.step.move.hole p hp (h.before.hole p hp hq)) h.entry
  walk := L.walk
  merge := L.merge
  drop := L.drop
  finish :=
    { calls := L.finish.calls
      tls := h.main.trans L.finish.tls
      scr := L.finish.scr
      ro := h.roOff L.finish.ro
      reads := h.reads }

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Serial.CallLib.cold
