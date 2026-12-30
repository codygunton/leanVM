module

public import ProverX64V3Clmul.Execute.SegRun.Top.OnceRuns
public import ProverX64V3Clmul.Execute.SegRun.Top.SegCuts
import ProverX64V3Clmul.Execute.SegRun.Top.SegRunShared
import ProverAsm.Heavy

/-!
# `segments::run` through its first launch and the join after it, to its return (x86-64)

`segRun_cuts` goes from the entry to the first launch and the join; `segRun_libs` goes from the entry to the epilogue. Alone they do not say that the return comes after the join. Here the run
goes on from the join itself:

- `after_join`: from the workers' join of a dispatch to the epilogue, over all later passes;
- **`segRun_through`**: from the entry the launch of the first dispatch, *from it* the join, *from it* the return with `SegRunPostShared`; or the epilogue, with no launch named before it, and from it the return;
  or a stop (`SegThrough`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg body execDriver segMachine)
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Hints (TableMem)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Execute.ExecOnce (SegRunPostShared topoEnv)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial

@[expose] public section

/-- **From the state `st` in the call `c` of `segments::run`**: the launch `u` of the first dispatch; from it the workers' join `j`, in the call `c'` that goes on after the dispatch; and from the
join a state with `Q`. Or the epilogue, with no launch named before it, and from it a state with `Q`. Each part may end in `Stop` in the place of its next state. -/
def SegThrough [Host] (Stop : MachineState → Prop) (off : Nat) (c : Ctx) (Q : MachineState → Prop) (st : MachineState) : Prop :=
  Eventually (step1 Host.exe) (fun u ↦ Stop u ∨ (AtRet c u ∧ Eventually (step1 Host.exe) (fun r ↦ Q r ∨ Stop r) u) ∨
    ∃ s t yp p n, LoopBy s ∧ AtLaunch c s t yp p n u ∧ Eventually (step1 Host.exe) (fun j ↦ Stop j ∨
      ∃ c', GoesOn c off c' ∧ JoinedCut c' s t yp p n j ∧ Eventually (step1 Host.exe) (fun r ↦ Q r ∨ Stop r) j) u) st

end

public section

variable [Host] {G : Ctx → Prop} {I : WalkState GPow → Prop} {Stop : MachineState → Prop} {c e : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n off S Sd : Nat}
  {tls cell : BitVec 64} {st : MachineState}

/-- The same way to a later state. -/
theorem SegThrough.bind {Q Q' : MachineState → Prop} (h : SegThrough Stop off c Q st) (hq : ∀ r, Q r → Eventually (step1 Host.exe) (fun r ↦ Q' r ∨ Stop r) r) :
    SegThrough Stop off c Q' st := by
  have go : ∀ {a : MachineState}, Eventually (step1 Host.exe) (fun r ↦ Q r ∨ Stop r) a → Eventually (step1 Host.exe) (fun r ↦ Q' r ∨ Stop r) a :=
    fun h ↦ h.bind fun r h ↦ h.elim (hq r) fun h ↦ .done _ (.inr h)
  exact h.mono fun u h ↦ h.imp_right (·.imp (fun ⟨h1, h2⟩ ↦ ⟨h1, go h2⟩) fun ⟨s, t, yp, p, n, h1, h2, h3⟩ ↦
    ⟨s, t, yp, p, n, h1, h2, h3.mono fun j h ↦ h.imp_right fun ⟨c', k1, k2, k3⟩ ↦ ⟨c', k1, k2, go k3⟩⟩)

/-- **From the workers' join of a dispatch to the epilogue**, over the rest of its pass and all later passes, or to a stop. -/
theorem after_join (hG : ∀ {c}, G c → CallLib c tls cell off Sd) (R : Turns G I Stop) (hI : ∀ s, I s → LoopBy s) (hkeep : ∀ {c}, G c → PassKeeps c I) (hst : ∀ st, ProverAsm.Statement.AtAllocFailure st → Stop st)
    (hc : G c) (hs : I s) (h : Joined c s st) : Eventually (step1 Host.exe) (fun st' ↦ (∃ c', G c' ∧ AtRet c' st') ∨ Stop st') st := by
  have hP : ∀ {c}, G c → PassLib c := fun h ↦ .of_join (hG h).join (hG h).merge.memcpy (hG h).drop
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hA, hsi, hls, hob⟩ := h
  refine (ran_next (hG hc).join.lib (hG hc).merge (hG hc).drop (hG hc).finish hA hsi hls hob (hI _ hs)).bind fun st1 h1 ↦ ?_
  rcases h1 with ⟨t, yp, p, n, es', bl, own, σ, tb, hD, hA⟩ | ⟨h1, -⟩ | h1
  · have L := hP hc
    obtain ⟨v, hpass, rfl⟩ := hD.pass
    refine (drops_head L.placed L.pre L.layout L.free L.cpy L.drop L.counts hD hA).bind fun st2 ⟨w, hdw, h2⟩ ↦ ?_
    have hb : body (execDriver c.plan) (segMachine c.plan) c.threads t (.cont w) := ⟨_, hpass.prep, _, hdw, rfl⟩
    exact passes hP R hkeep c w st2 hc (hkeep hc hpass.walk hb hs) h2
  · exact .done _ (.inl ⟨c, hc, h1⟩)
  · exact .done _ (.inr (hst _ h1.atAlloc))

/-- `segRun_cuts`, with the second bound that each pass keeps (`ShortBy`). -/
private theorem cuts_short {S0 : Nat} (h1 : ∀ st, Prep.JoinStop st → Stop st) (h2 : SetupStops Stop c.rt tls off) (L : CallLib c tls cell off Sd) (F : LaunchLib c off S)
    (hpre : Leave.StartPre c) (hc : Contracts c.rt S0 tls cell off) (hS : S0 ≤ c.S) (hpool : PoolRest c c.σ0 c.tb0 c.bl0 c.m0.dmem) (hx : LoopBy c.x0 ∧ ShortBy c.x0)
    (herr : ∀ e, ¬ c.Run' c.x0 (.error e)) :
    Eventually (step1 Host.exe) (fun st ↦ AtRet c st ∨ AllocAbort st ∨ ∃ s t yp p n, (LoopBy s ∧ ShortBy s) ∧ DispatchCuts Stop off c s t yp p n st) ⟨c.m0, Host.addrOf c.k⟩ := by
  refine (segRun_all (G := (· = c)) (I := fun s ↦ LoopBy s ∧ ShortBy s) (Stop := fun st ↦ AllocAbort st ∨ ∃ s t yp p n, (LoopBy s ∧ ShortBy s) ∧ DispatchCuts Stop off c s t yp p n st)
    (fun h ↦ h ▸ L.join) ⟨fun {c' s st} hc' hs h ↦ ?_, fun {c' s st} hc' hs h ↦ ?_⟩ (fun _ ↦ bounds_keep) rfl hpre (fun h ↦ h ▸ L.merge.memcpy) (fun h ↦ h ▸ L.drop) hc hS
    L.finish.tls.symm hpool hx).mono fun _ h ↦ h.imp_left fun ⟨_, e, h⟩ ↦ e ▸ h
  · exact turns_serial (G := (· = c)) (I := fun s ↦ LoopBy s ∧ ShortBy s) (fun h ↦ h ▸ L.join) (fun h ↦ h ▸ L.walk) (fun h ↦ ⟨h.1.sizes, h.2⟩)
      (fun {c1 s1 st1} e hcont h ↦ h.elim .inl fun ⟨⟨er, he⟩, _⟩ ↦ (herr er (by subst e; exact he.run hcont)).elim) hc' hs h
  · subst hc'
    exact (cuts_of_ready h1 h2 L F hs.1 h).mono fun _ h ↦ .inr (.inr (h.imp_right fun ⟨t, yp, p, n, h⟩ ↦ ⟨s, t, yp, p, n, hs, h⟩))

/-- **`segments::run` from its entry through its first dispatch to its return** with `SegRunPostShared`. `L`, `F`: the callees' contracts at the call `e`; `hE`: what `execute_once`'s call has at the
entry; `hT`, `hk`: the tables there; `herr`: the model's run gives no error; `h1`, `h2`: the stops of a claim and of the pool's setup are in `Stop`. -/
theorem segRun_through {S0 : Nat} {σs : RtState} {ms : MachineData} {H : BitVec 64 → Prop} {w : DataMem} (h1 : ∀ st, Prep.JoinStop st → Stop st) (h2 : SetupStops Stop e.rt (e.σ0.tls 0) off)
    (L : CallLib e (e.σ0.tls 0) cell off Sd) (F : LaunchLib e off S) (hp : Placed SegmentsRun.code e.k) (hc : Contracts e.rt S0 (e.σ0.tls 0) cell off) (hS : S0 ≤ e.S)
    (hE : OnceEntry (fun s ↦ LoopBy s ∧ ShortBy s) cell off σs ms H e) (hT : ∀ q, TableMem e.tb0 q → HeldMem e.σ0 H q) (hk : TablesKept w e.σ0 e.m0.dmem H) (herr : ∀ er, ¬ e.Run' e.x0 (.error er)) :
    SegThrough Stop off e (fun r ↦ r.pc = retOf e.m0 ∧ rspOf r.data = rspOf e.m0 + 8#64 ∧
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
    segRun_shared (.done _ h) (fun c (h : G c) ↦ ⟨h.1, h.2.1.join.lib.pre, h.2.1.join.lib.placed, h.2.1.join.lib.layout, h.2.1.finish.reads⟩) hE.layout hE.pre.rt.2.2.1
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
    exact (after_join (fun h ↦ hG h) turns (fun _ h ↦ h.1) (fun _ ↦ bounds_keep) hst hG' hs ⟨t, yp, p, n, es, bl, own, σ, tb, ob, k1, k2, k3, k4⟩).bind fun _ h ↦ ret h

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.after_join
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.segRun_through
