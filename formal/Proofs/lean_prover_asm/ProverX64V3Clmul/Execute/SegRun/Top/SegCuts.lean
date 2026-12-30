module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Joins
import ProverAsm.Heavy

/-!
# `segments::run`'s cuts in one pass: the launch (2006), the workers' join (2131), `finish`'s entry (3625) (x86-64)

The walks to these cuts are those of `segRun_libs`. Here the cuts are statements:

- `AtLaunch`: the launch of the workers; `AtFinish`: `finish`'s entry, where the model's merge succeeds;
- `JoinedCut`: the join, and from there `finish`'s entry or a failed allocation; `DispatchCuts`: the launch, and from there the join or a stop;
- **`cuts_of_ready`**: each pass that comes to the dispatch (1873) has them. Up to the launch only an allocation fails. `cuts_of_ready_at`: the same for each stop set of the claims;
- **`segRun_cuts`**: from `segments::run`'s entry to the first dispatch, with these cuts, or to the epilogue without a dispatch, or a failed allocation.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg SegOut RunSegs Walk prep reach execDriver segMachine mergeAll segmentCount)
open ProverAsm.Model.Trace (Emit)
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Execute.SegRun.Top.Merge (AtRan)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial
open ProverX64V3Clmul.Execute.WalkMem (walkFrame)

@[expose] public section

/-- **At the launch of the workers (2006)** of the pass from `s`, with the steps `es` before it: the cut, the pool, and what the preparation leaves (`Prep.ready_toLaunch`). -/
def AtLaunch [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat) (st : MachineState) : Prop :=
  ∃ (es : List Emit) (bl own : List Region) (σ : RtState) (tb : Option GPowHdr) (σ0 : RtState) (d0 : DataMem) (lv0 bl0 : List Region) (it bp ob : BitVec 64)
    (hm : WalkMem.MemHdrs) (pg : Nat → BitVec 64),
    Launch c s t yp p n es bl own σ tb st ∧ PoolAt c σ tb (bl ++ own) st.data.dmem ∧
    Prep.FxOk c (Prep.fxOf σ0 d0 lv0 tb it bp hm yp p n c.threads) yp (c.es0 ++ es) bl0 ∧
    Prep.LaunchFacts c (Prep.fxOf σ0 d0 lv0 tb it bp hm yp p n c.threads) yp (c.es0 ++ es) ob pg bl own σ st.data ∧
    LaunchKeep c yp p n ob pg (c.es0 ++ es) bl own σ tb st.data.dmem ∧
    reg st.data .rbx = BitVec.ofNat 64 (SegRun.outBytes * segmentCount n c.threads) ∧ WordAt st.data.dmem (c.R + 112#64) 8 bp.toNat

/-- **At `finish`'s entry (3625)**, for the joined segments `gs` in the array at `ob`: the merge's cut, the pool, and all that `finish` asks (`finish_frame`). -/
def AtFinish [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat) (es : List Emit) (ob : BitVec 64) (gs : List SegOut) (z : StackParts)
    (fin : MachineState) : Prop :=
  ∃ bl' own' σ' tb' P l obl fx sb,
    let F := finG c P σ' l fin.data.dmem obl fx z
    c.At 3625 fin ∧ AtFin c s t yp p n es bl' own' σ' tb' fin ∧ AtSite c P σ' l tb' (bl' ++ own') fin.data.dmem ∧ (ReadsOff c → PoolHeld c P σ' l fin.data.dmem) ∧
      z.Fit (c.S + walkFrame) P.Sd ∧ F.base = ob ∧ F.L = gs.length ∧ 0 < F.L ∧ WordAt fin.data.dmem (c.R + 984#64) 8 (2 ^ 55 - 2) ∧ WalkMem.InsMatch c.plan c.prog ∧
      F.FinPre c.rt ∧ F.OutsHeap obl ∧ PassOff F c.ra ∧ F.FinEntry ∧ F.FixPre sb ∧ F.CntPre c.ra ∧ F.SrcPcs ∧ F.RowSetForm fin.data.dmem

/-- **At the workers' join (2131)**, and from there on: where the model's segments and their merge succeed, `finish`'s entry or a failed allocation. -/
def JoinedCut [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat) (st : MachineState) : Prop :=
  ∃ (es : List Emit) (bl own : List Region) (σ : RtState) (tb : Option GPowHdr) (ob : BitVec 64),
    AtRan c s t yp p n es bl own σ tb st ∧ SiteIn c σ tb (bl ++ own) st.data.dmem ∧ ExecOnce.LinksStatic st.data.dmem c.ma ∧
    WordAt st.data.dmem (c.R + 536#64) 8 ob.toNat ∧
    ∀ (s' w : WalkState GPow) (gs : List SegOut) (z : StackParts), RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)) →
      mergeAll (segMachine c.plan) p (Pass.bs n c.threads) ((Pass.bs n c.threads).length - 1) 0 s' gs = some w →
      (∀ P l, AtSite c P σ l tb (bl ++ own) st.data.dmem → z.Fit (c.S + walkFrame) P.Sd) →
      Eventually (step1 Host.exe) (fun fin ↦ AllocAbort fin ∨ AtFinish c s t yp p n es ob gs z fin) st

/-- **The call that goes on after a dispatch**: `c`, or, where the dispatch set the pool up, `c` from the setup's end on (`coldCtx`). -/
def GoesOn [Host] (c : Ctx) (off : Nat) (c' : Ctx) : Prop :=
  c' = c ∨ ∃ (I : Image) (P : PoolPlace) (σ σ1 : RtState) (line : BitVec 64 × Nat) (lv : List Region) (tb : Option GPowHdr) (d d1 : DataMem),
    ColdStart I c P σ σ1 off line lv tb d d1 ∧ c' = coldCtx c P σ1 (coldLines line) lv tb d1

/-- **At the launch (2006)**, and from there on: the workers' join, with its own rest (`JoinedCut`), or a stop. -/
def DispatchCuts [Host] (Stop : MachineState → Prop) (off : Nat) (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat) (st : MachineState) : Prop :=
  AtLaunch c s t yp p n st ∧ Eventually (step1 Host.exe) (fun st' ↦ Stop st' ∨ ∃ c', GoesOn c off c' ∧ JoinedCut c' s t yp p n st') st

end

public section

variable [Host] {Stop : MachineState → Prop} {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n off S Sd : Nat} {tls cell : BitVec 64} {st : MachineState}

/-- **The join, with its rest.** `hp`: the model's pass; the join's own names of it are the same, as the model has one result. -/
theorem joinedCut_of (L : CallLib c tls cell off Sd) (hs : LoopBy s) (hp : ∃ v, Pass c s t p n v ∧ yp = (execDriver c.plan).prepare v (reach p n))
    (h : Joined c s st) : JoinedCut c s t yp p n st := by
  obtain ⟨t', yp', p', n', es, bl, own, σ, tb, ob, hA, hsi, hls, hob⟩ := h
  obtain ⟨v, hv, rfl⟩ := hp
  obtain ⟨v', hv', e⟩ := hA.ran.pass
  cases Walk.det hv.walk hv'.walk
  cases ProverAsm.Model.Segments.prep_det hv.prep hv'.prep
  subst e
  exact ⟨es, bl, own, σ, tb, ob, hA, hsi, hls, hob, fun s' w gs z hr hm hz ↦ finish_frame L.merge L.join.lib.placed L.join.lib.facts hA hs.sizes.links hob hr hm hsi hz⟩

/-- The claims of the call that goes on after a dispatch, with each allocation failure and `resume_unwind` as the stops. -/
theorem claims_wide (F : LaunchLib c off S) : ∀ c', GoesOn c off c' → Prep.ClaimRuns Prep.JoinStop c' S := by
  rintro _ (rfl | ⟨I, P, σ, σ1, line, lv, tb, d, d1, K, rfl⟩)
  · exact F.runs
  · exact (F.cold K).runs

/-- **From the launch (2006) on**: each launch of a pass has the cuts after it, for each stop set `J` of the claims (`hcl`). -/
theorem cuts_of_launch_at {J : MachineState → Prop} (hJ : StopsOk J) (hcl : ∀ c', GoesOn c off c' → Prep.ClaimRuns J c' S) (h1 : ∀ st, J st → Stop st) (h2 : c.E.writes c.m0 (addrOf poolLabel) → ProverX64V3Clmul.DispKit.PoolEnds Stop c.rt tls off) (L0 : CallLib c tls cell off Sd) (F : LaunchLib c off S) (hs : LoopBy s)
    (h : AtLaunch c s t yp p n st) : DispatchCuts Stop off c s t yp p n st := by
  refine ⟨h, ?_⟩
  obtain ⟨es, bl, own, σ, tb, σ0, d0, lv0, bl0, it, bp, ob, hm, pg, hLa, hP1, hr, hF, hK, hbx, h112⟩ := h
  have hL := L0.join.lib.layout
  have L := Prep.LIn.of_launch hL (.of_entry L0.join.lib.pre) hLa hr hF hK h112
  have hr := L0.finish.reads
  rcases hP1.pool hr with ⟨P, l, A, e, hh⟩ | ⟨I, off', line, C, hoff, hl⟩
  · exact (launch_warm_at hJ (hcl c (.inl rfl)) L0 F hs L A e hh hP1.inTask (hP1.clear hr) (hP1.links hr) hbx).mono fun st' h ↦
      h.imp (h1 _) fun h ↦ ⟨c, .inl rfl, joinedCut_of L0 hs hLa.pass h⟩
  · have ho : BitVec.ofNat 64 off = BitVec.ofNat 64 off' := L0.finish.scr.trans C.cold.loader.scratch.symm
    replace C := C.withOff ho
    have hwr : ∀ q, ColdWr (c.σ0.tls 0) c.threads off line q → c.E.writes c.m0 q := fun q hq ↦ hl q (hq.imp_right (Or.imp_right (Or.imp_left fun h ↦
      scratchCell_off ho (c.σ0.tls 0) ▸ h)))
    refine (launch_cold_at hJ (fun K ↦ hcl _ (.inr ⟨I, _, _, _, _, _, _, _, _, K, rfl⟩)) (h2 (hwr _ (.inl (.inl (.inl (inRange_self (by decide))))))) L0 F hs L C hoff hwr hP1.inTask (hP1.clear hr) (hP1.links hr) hbx).bind fun st2 h ↦ ?_
    rcases h with h | ⟨P, σ1, -, K, h⟩
    · exact .done _ (.inl h)
    · refine h.mono fun st' h ↦ h.imp (h1 _) fun h ↦ ⟨_, .inr ⟨I, P, σ, σ1, line, _, tb, _, _, K, rfl⟩, joinedCut_of (L0.cold K) hs ?_ h⟩
      obtain ⟨v, hv, e⟩ := hLa.pass
      exact ⟨v, ⟨hv.walk, hv.prep, hv.cont⟩, e⟩

/-- **From the launch (2006) on**: each launch of a pass has the cuts after it. -/
theorem cuts_of_launch (h1 : ∀ st, Prep.JoinStop st → Stop st) (h2 : SetupStops Stop c.rt tls off) (L0 : CallLib c tls cell off Sd) (F : LaunchLib c off S) (hs : LoopBy s)
    (h : AtLaunch c s t yp p n st) : DispatchCuts Stop off c s t yp p n st :=
  cuts_of_launch_at Prep.joinStop_ok (claims_wide F) h1 (fun _ ↦ h2.poolEnds) L0 F hs h

/-- **From the dispatch (1873) to the launch (2006), with the cuts after it**, or a failed allocation: for each pass that comes to the dispatch, and each stop set `J` of the claims (`hcl`). -/
theorem cuts_of_ready_at {J : MachineState → Prop} (hJ : StopsOk J) (hcl : ∀ c', GoesOn c off c' → Prep.ClaimRuns J c' S) (h1 : ∀ st, J st → Stop st) (h2 : c.E.writes c.m0 (addrOf poolLabel) → ProverX64V3Clmul.DispKit.PoolEnds Stop c.rt tls off) (L0 : CallLib c tls cell off Sd) (F : LaunchLib c off S) (hs : LoopBy s)
    (h : Face1873 c s st) : Eventually (step1 Host.exe) (fun st' ↦ AllocAbort st' ∨ ∃ t yp p n, DispatchCuts Stop off c s t yp p n st') st := by
  obtain ⟨t, yp, p, n, es, bl0, own0, σ0, tb, hR, hP⟩ := h
  have hL := L0.join.lib.layout
  refine (Prep.ready_toLaunch L0.join.lib.placed hL F.own L0.merge.alloc L0.merge.memcpy F.gpow hR hP).mono fun st1 h ↦ ?_
  rcases h with h | ⟨bl, own, σ, it, bp, ob, hm, pg, hLa, hP1, hr, hF, hK, hbx, h112⟩
  · exact .inl h
  exact .inr ⟨t, yp, p, n, cuts_of_launch_at hJ hcl h1 h2 L0 F hs ⟨es, bl, own, σ, tb, _, _, _, _, it, bp, ob, hm, pg, hLa, hP1, hr, hF, hK, hbx, h112⟩⟩

/-- **From the dispatch (1873) to the launch (2006), with the cuts after it**, or a failed allocation: for each pass that comes to the dispatch. -/
theorem cuts_of_ready (h1 : ∀ st, Prep.JoinStop st → Stop st) (h2 : c.E.writes c.m0 (addrOf poolLabel) → ProverX64V3Clmul.DispKit.PoolEnds Stop c.rt tls off) (L0 : CallLib c tls cell off Sd) (F : LaunchLib c off S) (hs : LoopBy s)
    (h : Face1873 c s st) : Eventually (step1 Host.exe) (fun st' ↦ AllocAbort st' ∨ ∃ t yp p n, DispatchCuts Stop off c s t yp p n st') st :=
  cuts_of_ready_at Prep.joinStop_ok (claims_wide F) h1 h2 L0 F hs h

/-- **From `segments::run`'s entry to the launch of its first dispatch**, with the cuts after it (`DispatchCuts`); or to the epilogue, with no launch named before it; or to a failed
allocation. `herr`: the model's run gives no error. -/
theorem segRun_cuts {S0 : Nat} (h1 : ∀ st, Prep.JoinStop st → Stop st) (h2 : c.E.writes c.m0 (addrOf poolLabel) → ProverX64V3Clmul.DispKit.PoolEnds Stop c.rt tls off) (L : CallLib c tls cell off Sd) (F : LaunchLib c off S)
    (hpre : Leave.StartPre c) (hc : Contracts c.rt S0 tls cell off) (hS : S0 ≤ c.S) (hpool : PoolRest c c.σ0 c.tb0 c.bl0 c.m0.dmem) (hx : LoopBy c.x0) (hx' : ShortBy c.x0)
    (herr : ∀ e, ¬ c.Run' c.x0 (.error e)) :
    Eventually (step1 Host.exe) (fun st ↦ AtRet c st ∨ AllocAbort st ∨ ∃ s t yp p n, LoopBy s ∧ DispatchCuts Stop off c s t yp p n st) ⟨c.m0, Host.addrOf c.k⟩ := by
  refine (segRun_all (G := (· = c)) (I := fun s ↦ LoopBy s ∧ ShortBy s) (Stop := fun st ↦ AllocAbort st ∨ ∃ s t yp p n, LoopBy s ∧ DispatchCuts Stop off c s t yp p n st)
    (fun h ↦ h ▸ L.join) ⟨fun {c' s st} hc' hs h ↦ ?_, fun {c' s st} hc' hs h ↦ ?_⟩ (fun _ ↦ bounds_keep) rfl hpre (fun h ↦ h ▸ L.merge.memcpy) (fun h ↦ h ▸ L.drop) hc hS
    L.finish.tls.symm hpool ⟨hx, hx'⟩).mono fun _ h ↦ h.imp_left fun ⟨_, e, h⟩ ↦ e ▸ h
  · exact turns_serial (G := (· = c)) (I := fun s ↦ LoopBy s ∧ ShortBy s) (fun h ↦ h ▸ L.join) (fun h ↦ h ▸ L.walk) (fun h ↦ ⟨h.1.sizes, h.2⟩)
      (fun {c1 s1 st1} e hcont h ↦ h.elim .inl fun ⟨⟨er, he⟩, _⟩ ↦ (herr er (by subst e; exact he.run hcont)).elim) hc' hs h
  · subst hc'
    exact (cuts_of_ready h1 h2 L F hs.1 h).mono fun _ h ↦ .inr (.inr (h.imp_right fun h ↦ ⟨s, h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
      h.choose_spec.choose_spec.choose_spec.choose, hs.1, h.choose_spec.choose_spec.choose_spec.choose_spec⟩))

/-- **The stops after the launch, tied to the run from `s0`.** -/
theorem DispatchCuts.tied {G : MachineState → Prop} {s0 : MachineState} (hr : Runs Host.exe s0 st)
    (h : DispatchCuts (fun st ↦ G st ∨ ¬ Runs Host.exe s0 st) off c s t yp p n st) : DispatchCuts G off c s t yp p n st :=
  ⟨h.1, (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) h.2).mono fun _ ⟨h, hr'⟩ ↦ h.imp_left (·.resolve_right fun hn ↦ hn (hr.trans hr'))⟩

end

#guard_axioms joinedCut_of
#guard_axioms cuts_of_ready
#guard_axioms segRun_cuts
#guard_axioms DispatchCuts.tied

end ProverX64V3Clmul.Execute.SegRun.Top
