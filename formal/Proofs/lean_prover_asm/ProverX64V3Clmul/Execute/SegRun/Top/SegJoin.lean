module

public import ProverX64V3Clmul.Execute.SegRun.Top.SegCuts
import ProverAsm.Contract.Prove.EntryRest
import ProverAsm.Heavy

/-!
# `segments::run`'s completed events, from the launch (2006) to the workers' join (2131) (x86-64)

- `LaunchedAt`: the launch, with its blocks and the outputs' array named; `launchedAt_of`: `AtLaunch` has them;
- `EventsJoined`: the join: each output slot holds the model's segment, with its events, and the merge's cut (`AtRan`);
- `WarmJoin`: a launch with the pool set up; `ColdJoin`: a launch that sets the pool up on its way: first to the setup's end (2028) or a stop of the setup, and from there to the join;
- **`joins_of_launch_at`**: each launch is one of the two. The walks are `Prep.launch_joined_at`'s and `Prep.launch_joined_start_at`'s.

The stops after the setup are those of a claim: each set `J` that the claims' runs have (`Prep.ClaimRuns`). `joins_of_launch`: `Prep.JoinStop`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg SegOut RunSegs segMachine segmentCount)
open ProverAsm.Model.Trace (Emit)
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute.SegRun (workerFrame)
open ProverX64V3Clmul.Execute.SegRun.Top.Merge (AtRan)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial

@[expose] public section

/-- **`AtLaunch` with its names**: the steps `es` before the pass, the objects' blocks `bl`, the function's own `own`, the runtime `σ`, `TABLE` at `tb`, the outputs' array at `ob`. -/
def LaunchedAt [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat) (es : List Emit) (bl own : List Region) (σ : RtState) (tb : Option GPowHdr)
    (ob : BitVec 64) (st : MachineState) : Prop :=
  ∃ (σ0 : RtState) (d0 : DataMem) (lv0 bl0 : List Region) (it bp : BitVec 64) (hm : WalkMem.MemHdrs) (pg : Nat → BitVec 64),
    Launch c s t yp p n es bl own σ tb st ∧ PoolAt c σ tb (bl ++ own) st.data.dmem ∧
    Prep.FxOk c (Prep.fxOf σ0 d0 lv0 tb it bp hm yp p n c.threads) yp (c.es0 ++ es) bl0 ∧
    Prep.LaunchFacts c (Prep.fxOf σ0 d0 lv0 tb it bp hm yp p n c.threads) yp (c.es0 ++ es) ob pg bl own σ st.data ∧
    LaunchKeep c yp p n ob pg (c.es0 ++ es) bl own σ tb st.data.dmem ∧
    reg st.data .rbx = BitVec.ofNat 64 (SegRun.outBytes * segmentCount n c.threads) ∧ WordAt st.data.dmem (c.R + 112#64) 8 bp.toNat

/-- **At the workers' join (2131)**, for the launch with the steps `es` and the outputs' array at `ob`: the merge's cut, the pool there, the segments' runs and their fixups, and,
where the model's segments all run, output `i` holds the model's segment `i` with its events. -/
def EventsJoined [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat) (es : List Emit) (ob : BitVec 64) (st : MachineState) : Prop :=
  ∃ (bl own : List Region) (σ : RtState) (tb : Option GPowHdr),
    AtRan c s t yp p n es bl own σ tb st ∧ SiteIn c σ tb (bl ++ own) st.data.dmem ∧ ExecOnce.LinksStatic st.data.dmem c.ma ∧
    WordAt st.data.dmem (c.R + 536#64) 8 ob.toNat ∧ (∃ pg obl, RanSegs c yp p n ob pg obl own st.data.dmem) ∧
    ∀ (s' : WalkState GPow) (gs : List SegOut), RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)) →
      ∀ (i : Nat) (g : SegOut), gs[i]? = some g → SegRun.SlotAt st.data.dmem (SegRun.slot ob i) (some g)

/-- **A launch with the pool set up**, and from there the join, or a stop of a claim (`Claim`). `S`: a claim's stack. `IN_TASK` is clear; the pool is at `P`, of the calling
thread, and is not in its first state. -/
def WarmJoin [Host] (Claim : MachineState → Prop) (off S : Nat) (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat) (st : MachineState) : Prop :=
  ∃ (es : List Emit) (bl own : List Region) (σ : RtState) (tb : Option GPowHdr) (ob : BitVec 64), LaunchedAt c s t yp p n es bl own σ tb ob st ∧
    WordAt st.data.dmem (itOf c) 1 0 ∧
    (∃ P l, PoolSite c P σ l tb (bl ++ own) st.data.dmem ∧ PoolHeld c P σ l st.data.dmem ∧ P.tbs 0 = c.σ0.tls 0 ∧ P.cell = c.σ0.tls 0 + addrOf workerIdDtpoffLabel ∧
      P.off = off ∧ P.Sd = S + workerFrame) ∧ (2 ≤ c.threads → ¬ PoolUninit st.data.dmem) ∧
    Eventually (step1 Host.exe) (fun st' ↦ Claim st' ∨ EventsJoined c s t yp p n es ob st') st

/-- **A launch with no pool**, two threads or more. First the setup: to its end (2028) or to a stop of it (`Setup`), which can occur only here. From there the join, of the call
that starts at the setup's end (`coldCtx`), or a stop of a claim (`Claim`). `IN_TASK` is clear, and the call may write the dispatcher's scratch line `line` and all else that the
dispatch writes. -/
def ColdJoin [Host] (Claim Setup : MachineState → Prop) (off : Nat) (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat) (st : MachineState) : Prop :=
  ∃ (es : List Emit) (bl own : List Region) (σ : RtState) (tb : Option GPowHdr) (ob : BitVec 64), LaunchedAt c s t yp p n es bl own σ tb ob st ∧
    WordAt st.data.dmem (itOf c) 1 0 ∧
    ∃ (I : Image) (line : BitVec 64 × Nat), ColdSite I c σ (c.σ0.tls 0) off line st.data.dmem ∧ ColdOff I c (c.σ0.tls 0) line tb (bl ++ own) ∧
      (∀ q, ColdWr (c.σ0.tls 0) c.threads off line q → c.E.writes c.m0 q) ∧
      Eventually (step1 Host.exe) (fun warm ↦ Setup warm ∨ ∃ (P : PoolPlace) (σ1 : RtState), c.At 2028 warm ∧
        ColdStart I c P σ σ1 off line (bl ++ own) tb st.data.dmem warm.data.dmem ∧
        Eventually (step1 Host.exe) (fun st' ↦ Claim st' ∨ EventsJoined (coldCtx c P σ1 (coldLines line) (bl ++ own) tb warm.data.dmem) s t yp p n es ob st') warm) st

/-- **`ColdJoin` with the call and the return of the setup named** (`SegSetupAt`): the pool at the setup's end is the one that this call made, and its address is in `W`. -/
def ColdJoinCall [Host] (W : BitVec 64 → Prop) (Claim Setup : MachineState → Prop) (off : Nat) (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat) (st : MachineState) : Prop :=
  ∃ (es : List Emit) (bl own : List Region) (σ : RtState) (tb : Option GPowHdr) (ob : BitVec 64), LaunchedAt c s t yp p n es bl own σ tb ob st ∧
    WordAt st.data.dmem (itOf c) 1 0 ∧
    ∃ (I : Image) (line : BitVec 64 × Nat), ColdSite I c σ (c.σ0.tls 0) off line st.data.dmem ∧ ColdOff I c (c.σ0.tls 0) line tb (bl ++ own) ∧
      (∀ q, ColdWr (c.σ0.tls 0) c.threads off line q → c.E.writes c.m0 q) ∧
      ∃ Si, NamedCall (fun s' ↦ s'.pc = Kraken.label! poolInitLabel) Setup (fun s' e (g : RtState × BitVec 64 × BitVec 64) ↦ SegSetupAt I c.rt Si σ g.1 (c.σ0.tls 0) off line c.threads g.2.1 g.2.2 s' e)
        (fun o warm ↦ ∃ s' e σ1 p' wp, o = some (s', e, (σ1, p', wp)) ∧ W p' ∧ ∃ P, P.p = p' ∧ P.wp = wp ∧ c.At 2028 warm ∧ ColdStart I c P σ σ1 off line (bl ++ own) tb st.data.dmem warm.data.dmem ∧
          Eventually (step1 Host.exe) (fun st' ↦ Claim st' ∨ EventsJoined (coldCtx c P σ1 (coldLines line) (bl ++ own) tb warm.data.dmem) s t yp p n es ob st') warm) st

end

public section

variable [Host] {Claim Claim' Setup : MachineState → Prop} {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n off S Sd : Nat} {es : List Emit} {bl own : List Region}
  {σ : RtState} {tb : Option GPowHdr} {ob tls cell : BitVec 64} {d : DataMem} {st : MachineState}

/-- At a launch there are events, blocks and a state of the runtime for which `LaunchedAt` holds. -/
theorem launchedAt_of (h : AtLaunch c s t yp p n st) : ∃ es bl own σ tb ob, LaunchedAt c s t yp p n es bl own σ tb ob st := by
  obtain ⟨es, bl, own, σ, tb, σ0, d0, lv0, bl0, it, bp, ob, hm, pg, h⟩ := h
  exact ⟨es, bl, own, σ, tb, ob, σ0, d0, lv0, bl0, it, bp, hm, pg, h⟩

/-- `JoinedAt` gives `EventsJoined`, if the step links are the static ones. -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.Top.Prep.JoinedAt.events (h : Prep.JoinedAt c s t yp p n es bl own ob d st) (hls : ExecOnce.LinksStatic d c.ma) :
    EventsJoined c s t yp p n es ob st := by
  obtain ⟨nb, σ', tb', h1, h2, hl, h3, h4, h5⟩ := h
  exact ⟨bl, own ++ nb, σ', tb', h1, h2, hl hls, h4, h3, h5⟩

/-- It is the join of `Serial.Joined`, from which `finish`'s entry follows (`joinedCut_of`). -/
theorem EventsJoined.joined (h : EventsJoined c s t yp p n es ob st) : Joined c s st := by
  obtain ⟨bl, own, σ, tb, h1, h2, h3, h4, -⟩ := h
  exact ⟨t, yp, p, n, es, bl, own, σ, tb, ob, h1, h2, h3, h4⟩

/-- The setup's two states forgotten. -/
theorem ColdJoinCall.join {W : BitVec 64 → Prop} (h : ColdJoinCall W Claim Setup off c s t yp p n st) : ColdJoin Claim Setup off c s t yp p n st :=
  let ⟨es, bl, own, σ, tb, ob, h1, h2, I, line, h3, h4, h5, _, h⟩ := h
  ⟨es, bl, own, σ, tb, ob, h1, h2, I, line, h3, h4, h5, h.eventually (fun _ ⟨_, _, _, _, _, h, _⟩ ↦ nomatch h) (fun _ ↦ .inl) fun _ _ _ _ _ ⟨_, _, σ1, _, _, _, _, P, _, _, h⟩ ↦ .inr ⟨P, σ1, h⟩⟩

/-- The setup's two states forgotten, not the pool's address. -/
theorem ColdJoinCall.after {W : BitVec 64 → Prop} (h : ColdJoinCall W Claim Setup off c s t yp p n st) :
    ∃ (es : List Emit) (bl own : List Region) (σ : RtState) (tb : Option GPowHdr) (ob : BitVec 64), LaunchedAt c s t yp p n es bl own σ tb ob st ∧
      ∃ (I : Image) (line : BitVec 64 × Nat), ColdSite I c σ (c.σ0.tls 0) off line st.data.dmem ∧
        Eventually (step1 Host.exe) (fun warm ↦ Setup warm ∨ ∃ (P : PoolPlace) (σ1 : RtState), W P.p ∧ c.At 2028 warm ∧ ColdStart I c P σ σ1 off line (bl ++ own) tb st.data.dmem warm.data.dmem ∧
          Eventually (step1 Host.exe) (fun st' ↦ Claim st' ∨ EventsJoined (coldCtx c P σ1 (coldLines line) (bl ++ own) tb warm.data.dmem) s t yp p n es ob st') warm) st :=
  let ⟨es, bl, own, σ, tb, ob, h1, _, I, line, h3, _, _, _, h⟩ := h
  ⟨es, bl, own, σ, tb, ob, h1, I, line, h3, h.eventually (fun _ ⟨_, _, _, _, _, h, _⟩ ↦ nomatch h) (fun _ ↦ .inl) fun _ _ _ _ _ ⟨_, _, σ1, _, _, _, hW, P, e, _, h⟩ ↦ .inr ⟨P, σ1, e.symm ▸ hW, h⟩⟩

/-- **`joins_of_launch_at` with the setup's call and return named.** -/
theorem joins_of_launch_at_call {W : BitVec 64 → Prop} {J : MachineState → Prop} (hJ : StopsOk J) (hcl : Prep.ClaimRuns J c S)
    (hcl' : ∀ {I : Image} {P : PoolPlace} {σ σ1 : RtState} {line : BitVec 64 × Nat} {lv : List Region} {tb : Option GPowHdr} {d d1 : DataMem},
      ColdStart I c P σ σ1 off line lv tb d d1 → Prep.ClaimRuns J (coldCtx c P σ1 (coldLines line) lv tb d1) S)
    (L0 : CallLib c tls cell off Sd) (F : LaunchLib c off S) (hs : LoopBy s)
    (hset : c.E.writes c.m0 (addrOf poolLabel) → ∀ Si, c.rt.budget ≤ Si → PoolInitSpec c.rt Si (c.σ0.tls 0) off → PoolInitEnds c.rt Si (c.σ0.tls 0) off → PoolInitOf W Setup c.rt Si (c.σ0.tls 0) off) (h : AtLaunch c s t yp p n st) :
    WarmJoin J off S c s t yp p n st ∨ ColdJoinCall W J Setup off c s t yp p n st := by
  obtain ⟨es, bl, own, σ, tb, σ0, d0, lv0, bl0, it, bp, ob, hm, pg, hLa, hP, hr0, hF, hK, hbx, h112⟩ := h
  have hL := L0.join.lib.layout
  have L := Prep.LIn.of_launch hL (.of_entry L0.join.lib.pre) hLa hr0 hF hK h112
  have hr := L0.finish.reads
  have hclear := hP.clear hr
  have hls := hP.links hr
  have hwit := hP.inTask
  have hN : LaunchedAt c s t yp p n es bl own σ tb ob st := ⟨σ0, d0, lv0, bl0, it, bp, hm, pg, hLa, hP, hr0, hF, hK, hbx, h112⟩
  obtain ⟨W, hE⟩ := F.env
  have so := L.sofar
  rcases hP.pool hr with ⟨P, l, A, h0, hh⟩ | ⟨I, off', line, C, hoff, hl⟩
  · -- the pool is set up: `Prep.launch_joined_at` at the pool's place with the claims' stack
    refine .inl ⟨es, bl, own, σ, tb, ob, hN, hclear, ?_⟩
    have ho : BitVec.ofNat 64 off = BitVec.ofNat 64 P.off := L0.finish.scr.trans hh.fit.symm
    have hcell : P.cell = c.σ0.tls 0 + addrOf workerIdDtpoffLabel := by
      have h1 : P.cell = P.tbs 0 + addrOf workerIdDtpoffLabel := A.ready.1.2.2.2.2.1
      rw [h1, h0]
    have A' : PoolSite c { P with Sd := S + workerFrame, off := off } σ l tb (bl ++ own) st.data.dmem := A.withPlace F.room ho
    have hh' : PoolHeld c { P with Sd := S + workerFrame, off := off } σ l st.data.dmem := hh.withPlace ho
    have hit : (site c { P with Sd := S + workerFrame, off := off } σ l st.data.dmem).it = itOf c := congrArg (· + addrOf inTaskDtpoffLabel) h0
    have AS : AtSite c { P with Sd := S + workerFrame, off := off } σ l tb (bl ++ own) st.data.dmem := ⟨A', hit ▸ hwit, hit ▸ hclear⟩
    have hdr : DrainSpecMachine c.rt (S + workerFrame) P.cell off := by
      rw [hcell]
      exact F.drain
    have ro : ∀ q, RoByte c q → QuietRo (site c { P with Sd := S + workerFrame, off := off } σ l st.data.dmem) q := fun q hq ↦ ro_quiet so A' hh' h0 L0.finish.ro hq
    refine ⟨⟨_, l, A', hh', h0, hcell, rfl, rfl⟩, fun h2 ↦ ready_not_uninit A'.ready h2, ?_⟩
    refine (Prep.launch_joined_at hJ hcl L0.join.lib.placed L hs.counts AS hh'.wr (fun _ ↦ ⟨hh'.fit, hh'.named⟩) rfl F.budget hdr ro (fun ctrl h1 h2 q hq ↦ (ro q (hls.ro ctrl h1 h2 q hq)).1)
      (fun q hq ↦ A'.ctx.stat (.inl (.inl ?_))) hbx).mono fun st' h ↦ h.imp_right fun h ↦ h.events hls
    rw [hE] at hq
    exact hq
  · -- no pool: `Prep.launch_joined_start_at`
    have ho : BitVec.ofNat 64 off = BitVec.ofNat 64 off' := L0.finish.scr.trans C.cold.loader.scratch.symm
    replace C := C.withOff ho
    have hwr : ∀ q, ColdWr (c.σ0.tls 0) c.threads off line q → c.E.writes c.m0 q := fun q hq ↦ hl q (hq.imp_right (Or.imp_right (Or.imp_left fun h ↦
      scratchCell_off ho (c.σ0.tls 0) ▸ h)))
    obtain ⟨Si, hbS, hSi, hinit, hdf⟩ := F.initUp
    refine .inr ⟨es, bl, own, σ, tb, ob, hN, hclear, I, line, C, hoff, hwr, Si, ?_⟩
    have hline : ∀ q, InRange (lineBlock line).1 (lineBlock line).2 q → c.E.writes c.m0 q := fun q hq ↦ hwr q (.inr (.inr (.inr hq)))
    have hro : ∀ q, RoByte c q → Top.Plain c σ (c.σ0.tls 0) line st.data.dmem q := fun q hq ↦ ro_plain so L0.finish.ro hline hq
    have henv := L.launch.env.1.table
    have held := coldHeld_at so L0.finish.ro C hoff hline L.layout.objs_noWrap fun q hq ↦ table_mem so henv.1 henv.2.1 henv.2.2 hq
    have hW : ∀ q, PoolWrites (c.σ0.tls 0) c.threads q ∨ InRange (c.σ0.tls 0 + addrOf inTaskDtpoffLabel) 1 q →
        c.E.writes c.m0 q ∧ ¬ Hints.TableMem tb q ∧ ¬ c.E.reads (c.virt st.data.dmem) q ∧ ¬ RoByte c q := fun q hq ↦ by
      obtain ⟨o, ho, hin⟩ := Prep.setupW_obj hq
      have hw : c.E.writes c.m0 q := hwr q (.inl hq)
      refine ⟨hw, (hoff q (.inl ⟨_, Obj.region (setupObj_in C.sub ho), hin⟩)).2, fun h ↦ ?_, fun h ↦ (L0.finish.ro q h).2.1 hw⟩
      rw [hE] at h
      exact Prep.setupW_topo C.link C.sub hq h
    have hEl : ∀ q, StartStatic q ∨ InRange (c.σ0.tls 0 + addrOf scratchDtpoffLabel) scratchCellBytes q ∨
        InRange (lineBlock line).1 (lineBlock line).2 q → c.E.writes c.m0 q := by
      rintro q (hq | hq | hq)
      · exact hwr q (.inr (.inl hq))
      · exact hwr q (.inr (.inr (.inl (by rw [scratchCell_obj C.cold.loader.scratch]; exact hq))))
      · exact hline q hq
    exact (Prep.launch_joined_start_at_call hJ hcl' hs.counts L0.finish.ro L0.join.lib.pre hE L0.join.lib.placed L (hset (hwr _ (.inl (.inl (.inl (inRange_self (by decide)))))) Si hbS hinit hdf) hSi C held F.room
      (fun ctrl h1 h2 q hq ↦ hro q (hls.ro ctrl h1 h2 q hq)) hclear hwit hW hEl L0.finish.scr (fun _ _ _ _ h ↦ by rw [hE]; exact h.env_ok _) rfl F.budget F.drain
      hbx).mono fun _ _ ⟨s', e, σ1, p', wp, ho, hWp, P, e1, e2, h2028, K, h⟩ ↦ ⟨s', e, σ1, p', wp, ho, hWp, P, e1, e2, h2028, K, h.mono fun _ h ↦ h.imp_right (·.events hls)⟩

/-- **`joins_of_launch` for each stop set `J`** of the claims (`hcl`, `hcl'`). -/
theorem joins_of_launch_at {J : MachineState → Prop} (hJ : StopsOk J) (hcl : Prep.ClaimRuns J c S)
    (hcl' : ∀ {I : Image} {P : PoolPlace} {σ σ1 : RtState} {line : BitVec 64 × Nat} {lv : List Region} {tb : Option GPowHdr} {d d1 : DataMem},
      ColdStart I c P σ σ1 off line lv tb d d1 → Prep.ClaimRuns J (coldCtx c P σ1 (coldLines line) lv tb d1) S)
    (L0 : CallLib c tls cell off Sd) (F : LaunchLib c off S) (hs : LoopBy s)
    (hset : c.E.writes c.m0 (addrOf poolLabel) → ∀ Si, c.rt.budget ≤ Si → PoolInitSpec c.rt Si (c.σ0.tls 0) off → PoolInitIn Setup c.rt Si (c.σ0.tls 0) off) (h : AtLaunch c s t yp p n st) :
    WarmJoin J off S c s t yp p n st ∨ ColdJoin J Setup off c s t yp p n st :=
  (joins_of_launch_at_call hJ hcl hcl' L0 F hs (fun hw Si h1 h2 _ ↦ (hset hw Si h1 h2).of_true) h).imp_right ColdJoinCall.join

/-- **A launch goes on to the join**, with the pool set up (`WarmJoin`) or with none (`ColdJoin`). `hset`: the setup's contract with its stops in `Setup`. -/
theorem joins_of_launch (L0 : CallLib c tls cell off Sd) (F : LaunchLib c off S) (hs : LoopBy s)
    (hset : c.E.writes c.m0 (addrOf poolLabel) → ∀ Si, c.rt.budget ≤ Si → PoolInitSpec c.rt Si (c.σ0.tls 0) off → PoolInitIn Setup c.rt Si (c.σ0.tls 0) off) (h : AtLaunch c s t yp p n st) :
    WarmJoin Prep.JoinStop off S c s t yp p n st ∨ ColdJoin Prep.JoinStop Setup off c s t yp p n st :=
  joins_of_launch_at Prep.joinStop_ok F.runs (fun K ↦ (F.cold K).runs) L0 F hs hset h

/-- Wider claims' stops. -/
theorem WarmJoin.mono (hc : ∀ st, Claim st → Claim' st) (h : WarmJoin Claim off S c s t yp p n st) : WarmJoin Claim' off S c s t yp p n st := by
  obtain ⟨es, bl, own, σ, tb, ob, h1, h2, h3, h4, h⟩ := h
  exact ⟨es, bl, own, σ, tb, ob, h1, h2, h3, h4, h.mono fun _ h ↦ h.imp_left (hc _)⟩

theorem ColdJoin.mono (hc : ∀ st, Claim st → Claim' st) (h : ColdJoin Claim Setup off c s t yp p n st) : ColdJoin Claim' Setup off c s t yp p n st := by
  obtain ⟨es, bl, own, σ, tb, ob, h1, h2, I, line, h3, h4, h5, h⟩ := h
  exact ⟨es, bl, own, σ, tb, ob, h1, h2, I, line, h3, h4, h5, h.mono fun _ h ↦ h.imp_right fun ⟨P, σ1, a, b, h⟩ ↦ ⟨P, σ1, a, b, h.mono fun _ h ↦ h.imp_left (hc _)⟩⟩

/-- Wider claims' stops, and the setup's stops tied to the run from `s0`. -/
theorem ColdJoin.tied {s0 : MachineState} (hc : ∀ st, Claim st → Claim' st) (hr : Runs Host.exe s0 st)
    (h : ColdJoin Claim (fun st ↦ Setup st ∨ ¬ Runs Host.exe s0 st) off c s t yp p n st) : ColdJoin Claim' Setup off c s t yp p n st := by
  obtain ⟨es, bl, own, σ, tb, ob, h1, h2, I, line, h3, h4, h5, h⟩ := h
  exact ⟨es, bl, own, σ, tb, ob, h1, h2, I, line, h3, h4, h5, (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) h).mono fun _ ⟨h, hr'⟩ ↦
    h.imp (·.resolve_right fun hn ↦ hn (hr.trans hr')) fun ⟨P, σ1, a, b, h⟩ ↦ ⟨P, σ1, a, b, h.mono fun _ h ↦ h.imp_left (hc _)⟩⟩

end

#guard_axioms launchedAt_of
#guard_axioms EventsJoined.joined
#guard_axioms joins_of_launch_at_call
#guard_axioms joins_of_launch_at
#guard_axioms joins_of_launch
#guard_axioms ColdJoin.tied

end ProverX64V3Clmul.Execute.SegRun.Top
