module

public import ProverX64V3Clmul.Execute.SegRun.Top.OnceRuns
public import ProverX64V3Clmul.Execute.SegRun.Top.SegCuts
public import ProverX64V3Clmul.Execute.SegRun.Top.DispatchOnPath
import ProverX64V3Clmul.Execute.SegRun.Top.RanNext
import ProverX64V3Clmul.Execute.SegRun.Top.RanEnds
import ProverX64V3Clmul.Execute.SegRun.Top.FinCalls
import ProverX64V3Clmul.Execute.SegRun.Top.SegRunShared
import ProverAsm.Heavy

/-!
# `segments::run` through its first launch, join and `finish` to its return (x86-64)

`segRun_cuts` goes from the entry to the first launch and the join; `segRun_libs` goes from the entry to the epilogue. Alone they do not say that the return comes after the join. Here the run goes on
from the join itself, through `finish`'s entry:

- `join_through_finish`: from the join to `finish`'s entry (3625), and *from it* to the epilogue over all later passes; or, where the model's segments or their merge fail, to the epilogue of
  this pass;
- **`segRun_finish`**: from the entry the launch of the first dispatch, *from it* the join, *from it* `finish`'s entry, *from it* the return with `SegRunPostShared`; or the epilogue, with no launch
  named before it, and from it the return; or a stop (`SegFinish`); **`segRun_through`**: this way without `finish`'s entry (`SegThrough`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg SegOut body execDriver segMachine)
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Hints (TableMem)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Execute.ExecOnce (SegRunPostShared topoEnv)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial
open ProverX64V3Clmul.Execute.SegRun.Top.Merge (AtRan)
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (dispatchCounts_of_entry)
open ProverX64V3Clmul.Execute.WalkMem (walkFrame)

@[expose] public section

/-- **After the join of the pass from `s`**: the state `f` at `finish`'s entry (3625), for the joined segments `gs` in the array at `ob`; or, where the model's segments or their merge fail, the
epilogue, with no entry of `finish` named on the path. -/
def FinishOr [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat) (f : MachineState) : Prop :=
  (Failed c p n yp ∧ AtRet c f) ∨ ∃ (es : List ProverAsm.Model.Trace.Emit) (ob : BitVec 64) (gs : List SegOut), AtFinish c s t yp p n es ob gs (topParts c) f

/-- **From the state `st` in the call `c` of `segments::run`**: the launch `u` of the first dispatch; from it the workers' join `j`, in the call `c'` that goes on after the dispatch; and from the
join a state with `Q`. Or the epilogue, with no launch named before it, and from it a state with `Q`. Each part may end in `Stop` in the place of its next state. -/
def SegThrough [Host] (Stop : MachineState → Prop) (off : Nat) (c : Ctx) (Q : MachineState → Prop) (st : MachineState) : Prop :=
  Eventually (step1 Host.exe) (fun u ↦ Stop u ∨ (AtRet c u ∧ Eventually (step1 Host.exe) (fun r ↦ Q r ∨ Stop r) u) ∨
    ∃ s t yp p n, LoopBy s ∧ AtLaunch c s t yp p n u ∧ Eventually (step1 Host.exe) (fun j ↦ Stop j ∨
      ∃ c', GoesOn c off c' ∧ JoinedCut c' s t yp p n j ∧ Eventually (step1 Host.exe) (fun r ↦ Q r ∨ Stop r) j) u) st

/-- **`SegThrough` with `finish`'s entry after the join**: from the join `j` the state `f` (`FinishOr`), and from `f` a state with `Q`. -/
def SegFinish [Host] (Stop : MachineState → Prop) (off : Nat) (c : Ctx) (Q : MachineState → Prop) (st : MachineState) : Prop :=
  Eventually (step1 Host.exe) (fun u ↦ Stop u ∨ (AtRet c u ∧ Eventually (step1 Host.exe) (fun r ↦ Q r ∨ Stop r) u) ∨
    ∃ s t yp p n, LoopBy s ∧ AtLaunch c s t yp p n u ∧ Eventually (step1 Host.exe) (fun j ↦ Stop j ∨
      ∃ c', GoesOn c off c' ∧ JoinedCut c' s t yp p n j ∧ Eventually (step1 Host.exe) (fun f ↦ Stop f ∨
        FinishOr c' s t yp p n f ∧ Eventually (step1 Host.exe) (fun r ↦ Q r ∨ Stop r) f) j) u) st

end

public section

variable [Host] {G : Ctx → Prop} {I : WalkState GPow → Prop} {Stop : MachineState → Prop} {c e : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n off S Sd : Nat}
  {tls cell : BitVec 64} {st : MachineState}

/-- The same way to a later state. -/
theorem SegFinish.bind {Q Q' : MachineState → Prop} (h : SegFinish Stop off c Q st) (hq : ∀ r, Q r → Eventually (step1 Host.exe) (fun r ↦ Q' r ∨ Stop r) r) :
    SegFinish Stop off c Q' st := by
  have go : ∀ {a : MachineState}, Eventually (step1 Host.exe) (fun r ↦ Q r ∨ Stop r) a → Eventually (step1 Host.exe) (fun r ↦ Q' r ∨ Stop r) a :=
    fun h ↦ h.bind fun r h ↦ h.elim (hq r) fun h ↦ .done _ (.inr h)
  exact h.mono fun u h ↦ h.imp_right (·.imp (fun ⟨h1, h2⟩ ↦ ⟨h1, go h2⟩) fun ⟨s, t, yp, p, n, h1, h2, h3⟩ ↦
    ⟨s, t, yp, p, n, h1, h2, h3.mono fun j h ↦ h.imp_right fun ⟨c', k1, k2, k3⟩ ↦ ⟨c', k1, k2, k3.mono fun f h ↦ h.imp_right fun ⟨j1, j2⟩ ↦ ⟨j1, go j2⟩⟩⟩)

/-- The way without `finish`'s entry. -/
theorem SegFinish.through {Q : MachineState → Prop} (h : SegFinish Stop off c Q st) : SegThrough Stop off c Q st :=
  h.mono fun _ h ↦ h.imp_right (·.imp_right fun ⟨s, t, yp, p, n, h1, h2, h3⟩ ↦ ⟨s, t, yp, p, n, h1, h2, h3.mono fun _ h ↦ h.imp_right fun ⟨c', k1, k2, k3⟩ ↦
    ⟨c', k1, k2, k3.bind fun _ h ↦ h.elim (fun h ↦ .done _ (.inr h)) (·.2)⟩⟩)

/-- `segRun_cuts`, with the second bound that each pass keeps (`ShortBy`). -/
private theorem cuts_short {S0 : Nat} (h1 : ∀ st, Prep.JoinStop st → Stop st) (h2 : SetupStops Stop c.rt tls off) (L : CallLib c tls cell off Sd) (F : LaunchLib c off S)
    (hpre : Leave.StartPre c) (hc : Contracts c.rt S0 tls cell off) (hS : S0 ≤ c.S) (hpool : PoolRest c c.σ0 c.tb0 c.bl0 c.m0.dmem) (hx : LoopBy c.x0 ∧ ShortBy c.x0)
    (herr : ∀ e, ¬ c.Run' c.x0 (.error e)) :
    Eventually (step1 Host.exe) (fun st ↦ AtRet c st ∨ AllocAbort st ∨ ∃ s t yp p n, (LoopBy s ∧ ShortBy s) ∧ DispatchCuts Stop off c s t yp p n st) ⟨c.m0, Host.addrOf c.k⟩ := by
  refine (segRun_all (G := (· = c)) (I := fun s ↦ LoopBy s ∧ ShortBy s) (Stop := fun st ↦ AllocAbort st ∨ ∃ s t yp p n, (LoopBy s ∧ ShortBy s) ∧ DispatchCuts Stop off c s t yp p n st)
    (fun h ↦ h ▸ L.code) (fun h ↦ h ▸ L.join) ⟨fun {c' s st} hc' hs h ↦ ?_, fun {c' s st} hc' hs h ↦ ?_⟩ (fun _ ↦ bounds_keep) rfl hpre (fun h ↦ h ▸ L.merge.memcpy) (fun h ↦ h ▸ L.drop) hc hS
    L.finish.tls.symm hpool hx).mono fun _ h ↦ h.imp_left fun ⟨_, e, h⟩ ↦ e ▸ h
  · exact turns_serial (G := (· = c)) (I := fun s ↦ LoopBy s ∧ ShortBy s) (fun h ↦ h ▸ L.join) (fun h ↦ h ▸ L.walk) (fun h ↦ ⟨h.1.sizes, h.2⟩)
      (fun {c1 s1 st1} e hcont h ↦ h.elim .inl fun ⟨⟨er, he⟩, _⟩ ↦ (herr er (by subst e; exact he.run hcont)).elim) hc' hs h
  · subst hc'
    exact (cuts_of_ready h1 (fun _ ↦ h2.poolEnds) L F hs.1 h).mono fun _ h ↦ .inr (.inr (h.imp_right fun ⟨t, yp, p, n, h⟩ ↦ ⟨s, t, yp, p, n, hs, h⟩))

/-- **From the workers' join of a dispatch through `finish`'s entry to the epilogue**, over the rest of its pass and all later passes, or to a stop. The steps to `finish` are those of `ran_next`. -/
theorem join_through_finish (hG : ∀ {c}, G c → CallLib c tls cell off Sd) (R : Turns G I Stop) (hI : ∀ s, I s → LoopBy s) (hkeep : ∀ {c}, G c → PassKeeps c I)
    (hst : ∀ st, ProverAsm.Statement.AtAllocFailure st → Stop st) (hc : G c) (hs : I s) {es : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState}
    {tb : Option ProverX64V3Clmul.Hints.GPowHdr} {ob : BitVec 64} (h : AtRan c s t yp p n es bl own σ tb st) (hsi : SiteIn c σ tb (bl ++ own) st.data.dmem)
    (hls : ExecOnce.LinksStatic st.data.dmem c.ma) (hob : WordAt st.data.dmem (c.R + 536#64) 8 ob.toNat) :
    Eventually (step1 Host.exe) (fun f ↦ Stop f ∨ FinishOr c s t yp p n f ∧ Eventually (step1 Host.exe) (fun st' ↦ (∃ c', G c' ∧ AtRet c' st') ∨ Stop st') f) st := by
  have hP : ∀ {c}, G c → PassLib c := fun h ↦ .of_join (hG h).code (hG h).join (hG h).merge.memcpy (hG h).drop
  have hT : ∀ {σ tb lv d}, SiteIn c σ tb lv d → 0 < c.threads := fun ⟨_, _, hS, _⟩ ↦ by
    obtain ⟨_, _, -, -, -, -, h1⟩ := hS.ready.1.1
    exact h1
  have W := (hG hc).join.lib
  have F := (hG hc).finish
  have hp := (hG hc).code
  let _ : ObPin := ⟨(· = ob), True⟩
  refine (ran_ends (hG hc).merge hp W.facts W.pre (hG hc).drop (dispatchCounts_of_entry W.pre) h (hI _ hs).sizes.links (fun ob' h' ↦ BitVec.eq_of_toNat_eq (h'.2.symm.trans hob.2))
    hsi hls).mono fun f h1 ↦ ?_
  rcases h1 with ⟨bl', own', σ1, tb1, -, hA, ⟨P, l, S, hh⟩, hpin, hls1⟩ | h1 | h1
  swap
  · exact .inr ⟨.inl h1, .done _ (.inl ⟨c, hc, h1.2⟩)⟩
  swap
  · exact .inl (hst _ h1.atAlloc)
  refine .inr ⟨.inr ?_, ?_⟩
  · -- `finish`'s entry, as `finish_frame` has it
    have hz : (topParts c).Fit (c.S + walkFrame) P.Sd := by
      have h1 : P.Sd + drainFrame + 232 ≤ c.S + walkFrame := S.ctx.stack.sd
      exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, by show c.S + walkFrame - 232 + 232 ≤ _; omega, Nat.le_refl _, by show _ ≤ c.S + walkFrame - 232; omega⟩
    obtain ⟨obl, fx, sb, f1, f2, f3, f4, f5, f6, f7, f8⟩ := hA.finIn W.facts.held S hz
    obtain ⟨_, gs, _, ob2, _, -, -, hpos, -, -, -, -, -, h24, -, h16, -⟩ := hA.model
    have hL : wordOf f.data.dmem (c.R + 16#64) 8 = gs.length := h16.2
    obtain ⟨it, hsl⟩ := hA.slots
    refine ⟨es, ob2, gs, bl', own', σ1, tb1, P, l, obl, fx, sb, hA.base.at', hA, S, hh, hz, ?_, hL, ?_, ?_, hA.ins, f1, f6, f8, f5, f2, f3, f4, f7⟩
    · show BitVec.ofNat 64 (wordOf f.data.dmem (c.R + 24#64) 8) = ob2
      rw [h24.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · show 0 < wordOf f.data.dmem (c.R + 16#64) 8
      rw [hL]
      exact hpos
    · exact hsl.mask
  -- `finish`, the drops after it, and the later passes
  have hh1 : PoolHeld c P σ1 l f.data.dmem := hh F.reads
  have ho : BitVec.ofNat 64 off = BitVec.ofNat 64 P.off := F.scr.trans hh1.fit.symm
  replace S : AtSite c { P with Sd := Sd, off := off } σ1 l tb1 (bl' ++ own') f.data.dmem := ⟨S.toPoolSite.withPlace F.calls.fit ho, S.inTask, S.clear⟩
  replace hh1 := hh1.withPlace (Sd := Sd) ho
  refine (hA.finish_calls W.pre W.layout S hh1 (hA.finInput S hh1 F.ro W.kit (F.reads _) hls1) hls1 hp F.calls rfl rfl F.tls).bind fun st2 h2 ↦ ?_
  rcases h2 with h2 | ⟨es2, bl2, own2, σ2, tb2, D, hS, hls2⟩
  · exact .done _ (.inr (hst _ h2.atAlloc))
  obtain ⟨_, _, hD, -⟩ := D.model
  have L := hP hc
  obtain ⟨v, hpass, rfl⟩ := D.pass
  refine (drops_head L.placed L.pre L.layout L.free L.cpy L.drop L.counts D (hS.poolAt hD.base.sofar (hT hS) hls2)).bind fun st2 ⟨w, hdw, h2⟩ ↦ ?_
  have hb : body (execDriver c.plan) (segMachine c.plan) c.threads t (.cont w) := ⟨_, hpass.prep, _, hdw, rfl⟩
  exact passes hP R hkeep c w st2 hc (hkeep hc hpass.walk hb hs) h2

/-- **`segments::run` from its entry through its first dispatch and `finish` to its return** with `SegRunPostShared`. The premises are those of
`segRun_through`. `L`, `F`: the callees' contracts at the call `e`; `hE`: what `execute_once`'s call has at the
entry; `hT`, `hk`: the tables there; `herr`: the model's run gives no error; `h1`, `h2`: the stops of a claim and of the pool's setup are in `Stop`. -/
theorem segRun_finish {S0 : Nat} {σs : RtState} {ms : MachineData} {H : BitVec 64 → Prop} {w : DataMem} (h1 : ∀ st, Prep.JoinStop st → Stop st) (h2 : SetupStops Stop e.rt (e.σ0.tls 0) off)
    (L : CallLib e (e.σ0.tls 0) cell off Sd) (F : LaunchLib e off S) (hp : Placed SegmentsRun.code e.k) (hc : Contracts e.rt S0 (e.σ0.tls 0) cell off) (hS : S0 ≤ e.S)
    (hE : OnceEntry (fun s ↦ LoopBy s ∧ ShortBy s) cell off σs ms H e) (hT : ∀ q, TableMem e.tb0 q → HeldMem e.σ0 H q) (hk : TablesKept w e.σ0 e.m0.dmem H) (herr : ∀ er, ¬ e.Run' e.x0 (.error er)) :
    SegFinish Stop off e (fun r ↦ r.pc = retOf e.m0 ∧ rspOf r.data = rspOf e.m0 + 8#64 ∧
      SegRunPostShared e.K ((readyVocab (e.σ0.tls 0) cell off σs ms).tabled w).whole e.rt e.S e.σ0 H e.plan e.prog e.threads e.x0 e.es0 e.bl0 e.m0 r.data) ⟨e.m0, Host.addrOf e.k⟩ := by
  let G (c : Ctx) : Prop := (∃ M, ReadyCtx cell off σs ms e c H M) ∧ CallLib c (e.σ0.tls 0) cell off Sd ∧ LaunchLib c off S
  let J (s : WalkState GPow) : Prop := LoopBy s ∧ ShortBy s
  have hG : ∀ {c}, G c → CallLib c (e.σ0.tls 0) cell off Sd := fun h ↦ h.2.1
  have hrt : ∀ {c}, G c → c.rt = e.rt := fun h ↦ h.1.elim fun _ hr ↦ hr.from.rt
  have hst : ∀ st, ProverAsm.Statement.AtAllocFailure st → Stop st := fun st h ↦ h1 st (.inl h)
  have hG0 : G e := ⟨hE.ready, L, F⟩
  have cold : ∀ {c : Ctx} {I : Image} {P : PoolPlace} {σ σ1 : RtState} {line : BitVec 64 × Nat} {lv : List Region} {tb : Option ProverX64V3Clmul.Hints.GPowHdr} {d d1 : DataMem},
      G c → ColdStart I c P σ σ1 off line lv tb d d1 → G (coldCtx c P σ1 (coldLines line) lv tb d1) := fun h K ↦
    ⟨h.1.elim fun _ hr ↦ ⟨_, hr.setup hE.pre.rt.2.2.1 (fun b hb ↦ (hE.pre.live b hb).1) hE.writes K⟩, h.2.1.cold K, h.2.2.cold K⟩
  have joins : Joins G J Stop := joins_of (fun h ↦ hG h) (fun h ↦ h.2.2) (fun s (h : J s) ↦ h.1) cold h1 fun h ↦ by rw [hrt h]; exact h2
  have turns : Turns G J Stop := turns_of_joins (fun h ↦ hG h) joins (fun _ h ↦ h) hst
  -- the epilogue's own steps
  have ret : ∀ {st : MachineState}, (∃ c, G c ∧ AtRet c st) ∨ Stop st → Eventually (step1 Host.exe) (fun r ↦ (r.pc = retOf e.m0 ∧ rspOf r.data = rspOf e.m0 + 8#64 ∧
      SegRunPostShared e.K ((readyVocab (e.σ0.tls 0) cell off σs ms).tabled w).whole e.rt e.S e.σ0 H e.plan e.prog e.threads e.x0 e.es0 e.bl0 e.m0 r.data) ∨ Stop r) st := fun h ↦
    segRun_shared (.done _ h) (fun c (h : G c) ↦ ⟨h.1, h.2.1.join.lib.pre, h.2.1.code, h.2.1.join.lib.layout, h.2.1.finish.reads⟩) hE.layout hE.pre.rt.2.2.1
      (fun b hb ↦ (hE.pre.live b hb).1) hE.writes hT hk
  refine (cuts_short h1 h2 L F hE.pre hc hS hE.pool hE.loop herr).mono fun u hu ↦ ?_
  rcases hu with hu | hu | ⟨s, t, yp, p, n, hs, hu, hj⟩
  · exact .inr (.inl ⟨hu, ret (.inl ⟨e, hG0, hu⟩)⟩)
  · exact .inl (hst _ hu.1)
  · refine .inr (.inr ⟨s, t, yp, p, n, hs.1, hu, hj.mono fun j hj ↦ hj.imp_right fun ⟨c', hc', hj⟩ ↦ ⟨c', hc', hj, ?_⟩⟩)
    have hG' : G c' := by
      rcases hc' with rfl | ⟨I, P, σ, σ1, line, lv, tb, d, d1, K, rfl⟩
      · exact hG0
      · exact cold hG0 K
    obtain ⟨es, bl, own, σ, tb, ob, k1, k2, k3, k4, -⟩ := hj
    exact (join_through_finish (fun h ↦ hG h) turns (fun _ h ↦ h.1) (fun _ ↦ bounds_keep) hst hG' hs k1 k2 k3 k4).mono fun f h ↦ h.imp_right fun ⟨h5, h6⟩ ↦ ⟨h5, h6.bind fun _ h ↦ ret h⟩

/-- **`segments::run` from its entry through its first dispatch to its return** with `SegRunPostShared`. `L`, `F`: the callees' contracts at the call `e`; `hE`: what `execute_once`'s call has at the
entry; `hT`, `hk`: the tables there; `herr`: the model's run gives no error; `h1`, `h2`: the stops of a claim and of the pool's setup are in `Stop`. -/
theorem segRun_through {S0 : Nat} {σs : RtState} {ms : MachineData} {H : BitVec 64 → Prop} {w : DataMem} (h1 : ∀ st, Prep.JoinStop st → Stop st) (h2 : SetupStops Stop e.rt (e.σ0.tls 0) off)
    (L : CallLib e (e.σ0.tls 0) cell off Sd) (F : LaunchLib e off S) (hp : Placed SegmentsRun.code e.k) (hc : Contracts e.rt S0 (e.σ0.tls 0) cell off) (hS : S0 ≤ e.S)
    (hE : OnceEntry (fun s ↦ LoopBy s ∧ ShortBy s) cell off σs ms H e) (hT : ∀ q, TableMem e.tb0 q → HeldMem e.σ0 H q) (hk : TablesKept w e.σ0 e.m0.dmem H) (herr : ∀ er, ¬ e.Run' e.x0 (.error er)) :
    SegThrough Stop off e (fun r ↦ r.pc = retOf e.m0 ∧ rspOf r.data = rspOf e.m0 + 8#64 ∧
      SegRunPostShared e.K ((readyVocab (e.σ0.tls 0) cell off σs ms).tabled w).whole e.rt e.S e.σ0 H e.plan e.prog e.threads e.x0 e.es0 e.bl0 e.m0 r.data) ⟨e.m0, Host.addrOf e.k⟩ :=
  (segRun_finish h1 h2 L F hp hc hS hE hT hk herr).through

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.join_through_finish
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.segRun_finish
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.segRun_through
