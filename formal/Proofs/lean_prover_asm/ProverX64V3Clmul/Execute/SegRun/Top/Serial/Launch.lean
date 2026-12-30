module

public import ProverX64V3Clmul.Execute.WalkMem.BareKit
public import ProverX64V3Clmul.Execute.SegRun.Top.RanNext
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Other
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.PassesAll
import ProverAsm.Heavy

/-!
# `segments::run`'s dispatches, from the workers' joins (x86-64)

`segRun_joins`: from the function's entry to its epilogue, or to a stop, where the workers' part of each dispatch is given
(`Joins`): from the dispatch (1873) to the join of the workers (`AtRan`, 2131), for the call that then runs. That is the
call itself, or, where the dispatch set the pool up, the call from the setup's end (`Ctx.fresh`). The merge, `finish`, the drops, the
tail and the serial part of each pass are proved, for each call of the family `G`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement (AtAllocFailure)
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute.WalkMem (walkFrame)
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (StartPre)
open ProverX64V3Clmul.Execute.SegRun.Top.Merge (AtRan)

@[expose] public section

/-- **What the passes and the dispatches take of a call `c`.** -/
structure CallLib [Host] (c : Ctx) (tls cell : BitVec 64) (off Sd : Nat) : Prop where
  join : JoinLib c
  /-- `walk::<Mem>`'s contract, with an error in the model too. -/
  walk : WalkFails c
  merge : MergeLib c.rt (c.S + walkFrame)
  drop : DropGlue.GPow.GPowDropSpecH c.rt (c.S + walkFrame)
  finish : FinishLib c tls cell off Sd

/-- **The workers' join** of a dispatch of `c` (2131), with the pool there; the outputs' array is at the pointer that the merge reads. -/
def Joined [Host] (c : Ctx) (s : WalkState GPow) (st : MachineState) : Prop :=
  ∃ (t yp : WalkState GPow) (p : Prediction Arg) (n : Nat) (es : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (σ : RtState) (tb : Option GPowHdr)
    (ob : BitVec 64), AtRan c s t yp p n es bl own σ tb st ∧ SiteIn c σ tb (bl ++ own) st.data.dmem ∧ ExecOnce.LinksStatic st.data.dmem c.ma ∧ WordAt st.data.dmem (c.R + 536#64) 8 ob.toNat

/-- **The workers' part of each dispatch**, up to the stops `Stop`, for the calls of `G`: from the dispatch (1873) to the workers' join (2131), for the call that
runs then. -/
def Joins [Host] (G : Ctx → Prop) (I : WalkState GPow → Prop) (Stop : MachineState → Prop) : Prop :=
  ∀ {c s st}, G c → I s → Face1873 c s st → Eventually (step1 Host.exe) (fun st' ↦ Stop st' ∨ ∃ c', G c' ∧ Joined c' s st') st

end

public section

variable [Host] {G : Ctx → Prop} {I : WalkState GPow → Prop} {c : Ctx} {Stop : MachineState → Prop} {tls cell : BitVec 64} {off Sd : Nat}

/-- **The passes, from the workers' joins.** `hne`: the model's run gives no error; `hsites`: the program has no functions and no lines, so no name is in an error's text; `hI`: the invariant of the loop's head, `I`, has the loop's bounds, and the
streams are short. -/
theorem turns_of_joins (hG : ∀ {c}, G c → CallLib c tls cell off Sd) (J : Joins G I Stop) (hI : ∀ s, I s → LoopBy s ∧ ShortBy s) (hsites : ∀ {c}, G c → WalkMem.BareKit c.K)
    (hne : ∀ {c}, G c → ∀ err, ¬ c.Run' c.x0 (.error err)) (hst : ∀ st, ProverX64V3Clmul.Runtime.AllocAbort st → Stop st) : Turns G I Stop where
  serial hc hs h := turns_serial (fun h ↦ (hG h).join) (fun h ↦ (hG h).walk) (fun h ↦ ⟨(hI _ h).1.sizes, (hI _ h).2⟩) (fun hc hk h ↦ hst _ (h.abort fun ⟨_, he⟩ ↦ hne hc _ (he.run hk))) hc hs h
  launch {_ s _} hc hs h := (J hc hs h).bind fun st1 h1 ↦ by
    rcases h1 with h1 | ⟨c', hc', t, yp, p, n, es, bl, own, σ, tb, ob, hA, hsi, hls, hob⟩
    · exact .done _ (.inr (.inr h1))
    have L := hG hc'
    exact (ran_next L.join.lib L.merge L.drop L.finish hA hsi hls hob (hI _ hs).1).mono fun _ h2 ↦ by
      rcases h2 with ⟨t, yp, p, n, h2⟩ | h2 | h2
      · exact .inl ⟨c', t, yp, p, n, hc', h2⟩
      · exact .inr (.inl ⟨c', hc', h2⟩)
      · exact .inr (.inr (hst _ (ProverX64V3Clmul.Runtime.FailStop.abort h2 fun h ↦ h (hsites hc'))))

/-- **`segments::run`**, from its entry to its epilogue (4843) as a call of `G`, or to a stop. -/
theorem segRun_joins {S0 : Nat} (hG : ∀ {c}, G c → CallLib c tls cell off Sd) (J : Joins G I Stop) (hI : ∀ s, I s → LoopBy s ∧ ShortBy s) (hsites : ∀ {c}, G c → WalkMem.BareKit c.K)
    (hkeep : ∀ {c}, G c → PassKeeps c I) (hne : ∀ {c}, G c → ∀ err, ¬ c.Run' c.x0 (.error err)) (hst : ∀ st, ProverX64V3Clmul.Runtime.AllocAbort st → Stop st)
    (hcG : G c) (hpre : StartPre c) (hc : Contracts c.rt S0 tls cell off) (hS : S0 ≤ c.S) (hpool : PoolRest c c.σ0 c.tb0 c.bl0 c.m0.dmem) (h0 : I c.x0) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ c', G c' ∧ AtRet c' st') ∨ Stop st') ⟨c.m0, Host.addrOf c.k⟩ :=
  segRun_all (fun h ↦ (hG h).join) (turns_of_joins hG J hI hsites hne hst) hkeep hcG hpre (fun h ↦ (hG h).merge.memcpy) (fun h ↦ (hG h).drop) hc hS
    (hG hcG).finish.tls.symm hpool h0

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Serial.turns_of_joins
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Serial.segRun_joins
