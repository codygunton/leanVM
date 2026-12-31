module

public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.JoinCold
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.ToLaunch
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Callees
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.ColdLib
public import ProverX64V3Clmul.Runtime.SetupsFrom
import ProverX64V3Clmul.Execute.ExecOnce.CallPlaced
import ProverAsm.Heavy

/-!
# `segments::run`'s dispatch, from `Ready` (1873) to the workers' join (2131) (x86-64)

`ready_joined`: one dispatch, of a call `c`. Where the pool is set up, the workers' join is a cut of
`c`. Where this dispatch sets it up, it is a cut of the context that starts at the setup's end (`coldCtx`). `joins_of`: `Joins` for a family that has these contexts.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg segmentCount)
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Hints (GPowHdr tableLabel gpowNewFrame)
open ProverX64V3Clmul.Execute.ExecOnce (topoEnv)
open ProverX64V3Clmul.Execute.SegRun (workerFrame ownFrame)
open ProverX64V3Clmul.Execute.WalkMem (walkFrame)
open ProverX64V3Clmul.Execute.SegRun.Top.Merge (AtRan)

@[expose] public section

/-- **What a dispatch takes of a call `c` up to the workers' join**, beside `CallLib`: the claims run at the stack `S`, `SCRATCH` is at the offset `off`. -/
structure LaunchLib [Host] (c : Ctx) (off S : Nat) : Prop where
  closure : ∃ ks, Placed ExecuteRunClosure0.code ks
  table : (addrOf tableLabel).toNat % 8 = 0
  own : Prep.OwnSpecA c.rt (c.S + walkFrame - ownFrame)
  gpow : Prep.GPowNewSpecA c.rt (c.S + walkFrame - gpowNewFrame)
  init : ∃ Si ≤ c.S + walkFrame, PoolInitSpec c.rt Si (c.σ0.tls 0) off ∧ ProverX64V3Clmul.DispKit.PoolInitIn AtStop c.rt Si (c.σ0.tls 0) off
  drain : DrainSpecMachine c.rt (S + workerFrame) (c.σ0.tls 0 + addrOf workerIdDtpoffLabel) off
  /-- The code of a claim's callees, and their stack. -/
  code : Prep.WorkerPlaced
  claimRoom : c.rt.budget + 6128 ≤ S
  room : S + workerFrame + drainFrame + 232 ≤ c.S + walkFrame
  /-- The environment of `execute_once`'s call. -/
  env : ∃ W, c.E = topoEnv W

end

public section

variable [Host] {G : Ctx → Prop} {I : WalkState GPow → Prop} {Stop : MachineState → Prop} {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n off S : Nat}
  {es : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState} {tb : Option GPowHdr} {st : MachineState}

/-- `JoinedAt` gives `Joined`, if the step links are the static ones. -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.Top.Prep.JoinedAt.joined {ob : BitVec 64} {d : DataMem} (h : Prep.JoinedAt c s t yp p n es bl own ob d st)
    (hls : ExecOnce.LinksStatic d c.ma) : Joined c s st := by
  obtain ⟨nb, σ', tb', h1, h2, hl, -, h3, -⟩ := h
  exact ⟨t, yp, p, n, es, bl, own ++ nb, σ', tb', ob, h1, h2, hl hls, h3⟩

/-- **The launch's facts**, from the cut and what the preparation leaves. -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.Top.Prep.LIn.of_launch {σ0 : RtState} {d0 : DataMem} {lv0 bl0 : List Region} {it bp ob : BitVec 64} {hm : WalkMem.MemHdrs}
    {pg : Nat → BitVec 64} (hL : Layout c) (ho : Prep.Orig c) (hLa : Launch c s t yp p n es bl own σ tb st)
    (hr : Prep.FxOk c (Prep.fxOf σ0 d0 lv0 tb it bp hm yp p n c.threads) yp (c.es0 ++ es) bl0)
    (hF : Prep.LaunchFacts c (Prep.fxOf σ0 d0 lv0 tb it bp hm yp p n c.threads) yp (c.es0 ++ es) ob pg bl own σ st.data)
    (hK : LaunchKeep c yp p n ob pg (c.es0 ++ es) bl own σ tb st.data.dmem) (h112 : WordAt st.data.dmem (c.R + 112#64) 8 bp.toNat) :
    Prep.LIn c s t yp p n es bl own σ tb ob pg (Prep.fxOf σ0 d0 lv0 tb it bp hm yp p n c.threads) st := by
  refine ⟨hL, ho, ⟨hLa.base, hLa.pass, hLa.passE, hLa.slots, hK.keep.segs, hK.keep.env, ?_⟩, .of_facts hL hr hF, hK, rfl, rfl, rfl, rfl⟩
  obtain ⟨bp', h1, -, h3, h4, -⟩ := hK.keep.bounds
  obtain rfl : bp' = bp := BitVec.eq_of_toNat_eq (h1.2.symm.trans h112.2)
  exact ⟨ob, bp', hF.env, hK.keep.out, h4, h3⟩

/-- The launch's library gives that the runtime's budget is at most `S`. -/
theorem LaunchLib.budget (F : LaunchLib c off S) : c.rt.budget ≤ S := Nat.le_trans (Nat.le_add_right _ _) F.claimRoom

/-- The contracts of a claim's callees. -/
theorem LaunchLib.claim (F : LaunchLib c off S) : Prep.ClaimCallees c S := Prep.claim_callees F.code F.claimRoom

/-- **Its claims run**, with each allocation failure and `resume_unwind` as the stops. -/
theorem LaunchLib.runs (F : LaunchLib c off S) : Prep.ClaimRuns Prep.JoinStop c S :=
  F.closure.elim fun _ hps ↦ Prep.claimRuns_join hps F.budget F.table F.claim

/-- **From the runtime's contracts** at the C library's stack `S0` and the workers' `Sw`, where a claim's stack is between them. -/
theorem LaunchLib.of_contracts {tls cell : BitVec 64} {S0 Sw : Nat} (hR : RuntimeContracts c.rt S0 Sw tls cell off) (hdf : ProverX64V3Clmul.DispKit.PoolInitIn AtStop c.rt S0 tls off) (htls : c.σ0.tls 0 = tls)
    (hps : ∃ ks, Placed ExecuteRunClosure0.code ks) (hal : (addrOf tableLabel).toNat % 8 = 0) (hown : Prep.OwnSpecA c.rt (c.S + walkFrame - ownFrame))
    (hnew : Prep.GPowNewSpecA c.rt (c.S + walkFrame - gpowNewFrame)) (code : Prep.WorkerPlaced) (h1 : S0 + 6128 ≤ S) (h2 : S + workerFrame ≤ Sw)
    (h3 : S + workerFrame + drainFrame + 232 ≤ c.S + walkFrame) (hE : ∃ W, c.E = topoEnv W) : LaunchLib c off S := by
  subst htls
  obtain ⟨⟨⟨hbud, -⟩, rfl, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hpool, -, -⟩, hdr, -⟩ := hR
  exact ⟨hps, hal, hown, hnew, ⟨S0, by omega, hpool, hdf⟩, hdr _ (by omega) h2, code, by omega, h3, hE⟩

/-- `POOL`'s setup at a stack of at least the library's `rt.budget`. -/
theorem LaunchLib.initUp (F : LaunchLib c off S) : ∃ Si, c.rt.budget ≤ Si ∧ Si ≤ c.S + walkFrame ∧ PoolInitSpec c.rt Si (c.σ0.tls 0) off ∧
    ProverX64V3Clmul.DispKit.PoolInitIn AtStop c.rt Si (c.σ0.tls 0) off := by
  obtain ⟨Si, h, hi, hd⟩ := F.init
  have h1 := F.claimRoom
  have h2 := F.room
  exact ⟨max Si c.rt.budget, Nat.le_max_right .., by omega, hi.up (Nat.le_max_left ..), hd.up (Nat.le_max_left ..)⟩

/-- **It holds of the context after the pool's setup.** -/
theorem LaunchLib.cold {I : Image} {P : PoolPlace} {σ1 : RtState} {line : BitVec 64 × Nat} {lv : List Region} {d d1 : DataMem} (F : LaunchLib c off S)
    (h : ColdStart I c P σ σ1 off line lv tb d d1) : LaunchLib (coldCtx c P σ1 (coldLines line) lv tb d1) off S where
  closure := F.closure
  table := F.table
  own := F.own
  gpow := F.gpow
  init := by
    show ∃ Si ≤ c.S + walkFrame, PoolInitSpec c.rt Si (σ1.tls 0) off ∧ ProverX64V3Clmul.DispKit.PoolInitIn AtStop c.rt Si (σ1.tls 0) off
    rw [h.main]
    exact F.init
  drain := by
    show DrainSpecMachine c.rt (S + workerFrame) (σ1.tls 0 + addrOf workerIdDtpoffLabel) off
    rw [h.main]
    exact F.drain
  code := F.code
  claimRoom := F.claimRoom
  room := F.room
  env := ⟨_, rfl⟩

section

variable {tls cell : BitVec 64} {Sd : Nat} {ob : BitVec 64} {pg : Nat → BitVec 64} {r : Prep.Fx} {line : BitVec 64 × Nat} {I : Image} {P : PoolPlace} {l : Nat → BitVec 64 × Nat}

/-- An empty links' table's control group is one of the call's read-only constants. -/
theorem _root_.ProverX64V3Clmul.Execute.ExecOnce.LinksStatic.ro {d : DataMem} (h : ExecOnce.LinksStatic d c.ma) (ctrl : BitVec 64)
    (h1 : WordAt d (c.ma + 696#64) 8 ctrl.toNat) (h2 : WordAt d (c.ma + 704#64) 8 0) : ∀ q, InRange ctrl 16 q → RoByte c q := fun q hq ↦ by
  obtain rfl := h ctrl h1 h2
  exact roByte_of ExecOnce.emptyGroup_mem hq

/-- **`launch_warm` for each stop set `J`** of the claims (`hr`). -/
theorem launch_warm_at {J : MachineState → Prop} (hJ : StopsOk J) (hr : Prep.ClaimRuns J c S) (L0 : CallLib c tls cell off Sd) (F : LaunchLib c off S) (hs : LoopBy s) (L : Prep.LIn c s t yp p n es bl own σ tb ob pg r st)
    (A : PoolSite c P σ l tb (bl ++ own) st.data.dmem) (h0 : P.tbs 0 = c.σ0.tls 0) (hh : PoolHeld c P σ l st.data.dmem)
    (hwit : WordAt st.data.dmem (c.R + BitVec.ofNat 64 64) 8 (itOf c).toNat) (hclear : WordAt st.data.dmem (itOf c) 1 0)
    (hls : ExecOnce.LinksStatic st.data.dmem c.ma)
    (hbx : reg st.data .rbx = BitVec.ofNat 64 (SegRun.outBytes * segmentCount n c.threads)) :
    Eventually (step1 Host.exe) (fun st' ↦ J st' ∨ Joined c s st') st := by
  obtain ⟨W, hE⟩ := F.env
  have so := L.sofar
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
  refine (Prep.launch_joined_at hJ hr L0.join.lib.placed L hs.counts AS hh'.wr (fun _ ↦ hh'.fit) rfl F.budget hdr ro (fun ctrl h1 h2 q hq ↦ (ro q (hls.ro ctrl h1 h2 q hq)).1)
    (fun q hq ↦ A'.ctx.stat (.inl (.inl ?_))) hbx).mono fun st' h ↦ h.imp_right fun h ↦ h.joined hls
  rw [hE] at hq
  exact hq

/-- **From the launch (2006) to the workers' join, with the pool set up.** `P`: the pool, at the stack that its own site gives a claim. -/
theorem launch_warm (L0 : CallLib c tls cell off Sd) (F : LaunchLib c off S) (hs : LoopBy s) (L : Prep.LIn c s t yp p n es bl own σ tb ob pg r st)
    (A : PoolSite c P σ l tb (bl ++ own) st.data.dmem) (h0 : P.tbs 0 = c.σ0.tls 0) (hh : PoolHeld c P σ l st.data.dmem)
    (hwit : WordAt st.data.dmem (c.R + BitVec.ofNat 64 64) 8 (itOf c).toNat) (hclear : WordAt st.data.dmem (itOf c) 1 0)
    (hls : ExecOnce.LinksStatic st.data.dmem c.ma)
    (hbx : reg st.data .rbx = BitVec.ofNat 64 (SegRun.outBytes * segmentCount n c.threads)) :
    Eventually (step1 Host.exe) (fun st' ↦ Prep.JoinStop st' ∨ Joined c s st') st :=
  launch_warm_at Prep.joinStop_ok F.runs L0 F hs L A h0 hh hwit hclear hls hbx

/-- **`launch_cold` for each stop set `J`** of the claims (`hr`). -/
theorem launch_cold_at {J : MachineState → Prop} (hJ : StopsOk J)
    (hr : ∀ {P σ1 d1}, ColdStart I c P σ σ1 off line (bl ++ own) tb st.data.dmem d1 → Prep.ClaimRuns J (coldCtx c P σ1 (coldLines line) (bl ++ own) tb d1) S)
    (h2 : ProverX64V3Clmul.DispKit.PoolEnds Stop c.rt tls off) (L0 : CallLib c tls cell off Sd) (F : LaunchLib c off S) (hs : LoopBy s) (L : Prep.LIn c s t yp p n es bl own σ tb ob pg r st)
    (C : ColdSite I c σ (c.σ0.tls 0) off line st.data.dmem) (hoff : ColdOff I c (c.σ0.tls 0) line tb (bl ++ own))
    (hwr : ∀ q, ColdWr (c.σ0.tls 0) c.threads off line q → c.E.writes c.m0 q)
    (hwit : WordAt st.data.dmem (c.R + BitVec.ofNat 64 64) 8 (itOf c).toNat) (hclear : WordAt st.data.dmem (itOf c) 1 0)
    (hls : ExecOnce.LinksStatic st.data.dmem c.ma)
    (hbx : reg st.data .rbx = BitVec.ofNat 64 (SegRun.outBytes * segmentCount n c.threads)) :
    Eventually (step1 Host.exe) (fun warm ↦ Stop warm ∨ ∃ (P : PoolPlace) (σ1 : RtState), c.At 2028 warm ∧
      ColdStart I c P σ σ1 off line (bl ++ own) tb st.data.dmem warm.data.dmem ∧
        Eventually (step1 Host.exe) (fun st' ↦ J st' ∨ Joined (coldCtx c P σ1 (coldLines line) (bl ++ own) tb warm.data.dmem) s st') warm) st := by
  obtain ⟨W, hE⟩ := F.env
  obtain ⟨Si, hbS, hSi, hinit, hdf⟩ := F.initUp
  replace hinit : PoolInitIn Stop c.rt Si (c.σ0.tls 0) off := by
    rw [L0.finish.tls] at hinit hdf ⊢
    exact h2.pool hbS hinit hdf
  have so := L.sofar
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
  refine (Prep.launch_joined_start_at hJ hr hs.counts L0.finish.ro L0.join.lib.pre hE L0.join.lib.placed L hinit hSi C held F.room
    (fun ctrl h1 h2 q hq ↦ hro q (hls.ro ctrl h1 h2 q hq)) hclear hwit hW hEl L0.finish.scr (fun _ _ _ _ h ↦ by rw [hE]; exact h.env_ok _) rfl F.budget F.drain
    hbx).mono fun _ h ↦ h.imp_right fun ⟨P, σ1, h2028, K, h⟩ ↦ ⟨P, σ1, h2028, K, h.mono fun _ h ↦ h.imp_right (·.joined hls)⟩

/-- **From the launch (2006) to the workers' join, in a process with no pool**: first to the end of this dispatch's setup (2028), and
only before it a stop of the setup; from there to the join, of the context that starts there. -/
theorem launch_cold (h2 : SetupStops Stop c.rt tls off) (L0 : CallLib c tls cell off Sd) (F : LaunchLib c off S) (hs : LoopBy s) (L : Prep.LIn c s t yp p n es bl own σ tb ob pg r st)
    (C : ColdSite I c σ (c.σ0.tls 0) off line st.data.dmem) (hoff : ColdOff I c (c.σ0.tls 0) line tb (bl ++ own))
    (hwr : ∀ q, ColdWr (c.σ0.tls 0) c.threads off line q → c.E.writes c.m0 q)
    (hwit : WordAt st.data.dmem (c.R + BitVec.ofNat 64 64) 8 (itOf c).toNat) (hclear : WordAt st.data.dmem (itOf c) 1 0)
    (hls : ExecOnce.LinksStatic st.data.dmem c.ma)
    (hbx : reg st.data .rbx = BitVec.ofNat 64 (SegRun.outBytes * segmentCount n c.threads)) :
    Eventually (step1 Host.exe) (fun warm ↦ Stop warm ∨ ∃ (P : PoolPlace) (σ1 : RtState), c.At 2028 warm ∧
      ColdStart I c P σ σ1 off line (bl ++ own) tb st.data.dmem warm.data.dmem ∧
        Eventually (step1 Host.exe) (fun st' ↦ Prep.JoinStop st' ∨ Joined (coldCtx c P σ1 (coldLines line) (bl ++ own) tb warm.data.dmem) s st') warm) st :=
  launch_cold_at Prep.joinStop_ok (fun K ↦ (F.cold K).runs) h2.poolEnds L0 F hs L C hoff hwr hwit hclear hls hbx

end

/-- **`ready_joined` for each stop set `J`** of the claims (`hcl`, `hcl'`), a failed allocation among them (`ha`). -/
theorem ready_joined_at {tls cell : BitVec 64} {Sd : Nat} {J : MachineState → Prop} (hJ : StopsOk J) (ha : ∀ st, ProverX64V3Clmul.Runtime.AllocAbort st → J st) (hcl : Prep.ClaimRuns J c S)
    (hcl' : ∀ {I : Image} {P : PoolPlace} {σ σ1 : RtState} {line : BitVec 64 × Nat} {lv : List Region} {tb : Option GPowHdr} {d d1 : DataMem},
      ColdStart I c P σ σ1 off line lv tb d d1 → Prep.ClaimRuns J (coldCtx c P σ1 (coldLines line) lv tb d1) S)
    (h2 : c.E.writes c.m0 (addrOf poolLabel) → ProverX64V3Clmul.DispKit.PoolEnds Stop c.rt tls off) (L0 : CallLib c tls cell off Sd) (F : LaunchLib c off S) (hs : LoopBy s) (h : Face1873 c s st) :
    Eventually (step1 Host.exe) (fun st1 ↦ J st1 ∨ Joined c s st1 ∨ Stop st1 ∨
      ∃ (I : Image) (P : PoolPlace) (σ σ1 : RtState) (line : BitVec 64 × Nat) (lv : List Region) (tb : Option GPowHdr) (launch : MachineState),
        c.At 2006 launch ∧ c.At 2028 st1 ∧ ColdStart I c P σ σ1 off line lv tb launch.data.dmem st1.data.dmem ∧
          Eventually (step1 Host.exe) (fun st' ↦ J st' ∨ Joined (coldCtx c P σ1 (coldLines line) lv tb st1.data.dmem) s st') st1) st := by
  obtain ⟨t, yp, p, n, es, bl0, own0, σ0, tb, hR, hP⟩ := h
  have hL := L0.join.lib.layout
  refine (Prep.ready_toLaunch L0.join.lib.placed hL F.own L0.merge.alloc L0.merge.memcpy F.gpow hR hP).bind fun st1 h ↦ ?_
  rcases h with h | ⟨bl, own, σ, it, bp, ob, hm, pg, hLa, hP1, hr, hF, hK, hbx, h112⟩
  · exact .done _ (.inl (ha _ h))
  have L := Prep.LIn.of_launch hL (.of_entry L0.join.lib.pre) hLa hr hF hK h112
  have hr := L0.finish.reads
  rcases hP1.pool hr with ⟨P, l, A, e, hh⟩ | ⟨I, off', line, C, hoff, hl⟩
  · exact (launch_warm_at hJ hcl L0 F hs L A e hh hP1.inTask (hP1.clear hr) (hP1.links hr) hbx).mono fun st' h ↦ h.imp_right .inl
  · have ho : BitVec.ofNat 64 off = BitVec.ofNat 64 off' := L0.finish.scr.trans C.cold.loader.scratch.symm
    replace C := C.withOff ho
    have hwr : ∀ q, ColdWr (c.σ0.tls 0) c.threads off line q → c.E.writes c.m0 q := fun q hq ↦ hl q (hq.imp_right (Or.imp_right (Or.imp_left fun h ↦
      scratchCell_off ho (c.σ0.tls 0) ▸ h)))
    exact (launch_cold_at hJ hcl' (h2 (hwr _ (.inl (.inl (.inl (inRange_self (by decide))))))) L0 F hs L C hoff hwr hP1.inTask (hP1.clear hr) (hP1.links hr) hbx).mono fun st' h ↦
      .inr (.inr (h.imp_right fun ⟨P, σ1, h2028, K, h⟩ ↦ ⟨I, P, σ, σ1, line, _, tb, st1, hLa.base.at', h2028, K, h⟩))

/-- **A dispatch, from `Ready` (1873) to the workers' join (2131)**, or a stop. With the pool set up, the join is of the call `c`. Else the dispatch goes from its launch
(2006) to the end of its setup (2028), or to a stop of the setup, which can occur only before 2028; from there on to the join, of the context that starts at 2028. -/
theorem ready_joined {tls cell : BitVec 64} {Sd : Nat} (h2 : SetupStops Stop c.rt tls off) (L0 : CallLib c tls cell off Sd) (F : LaunchLib c off S) (hs : LoopBy s) (h : Face1873 c s st) :
    Eventually (step1 Host.exe) (fun st1 ↦ Prep.JoinStop st1 ∨ Joined c s st1 ∨ Stop st1 ∨
      ∃ (I : Image) (P : PoolPlace) (σ σ1 : RtState) (line : BitVec 64 × Nat) (lv : List Region) (tb : Option GPowHdr) (launch : MachineState),
        c.At 2006 launch ∧ c.At 2028 st1 ∧ ColdStart I c P σ σ1 off line lv tb launch.data.dmem st1.data.dmem ∧
          Eventually (step1 Host.exe) (fun st' ↦ Prep.JoinStop st' ∨ Joined (coldCtx c P σ1 (coldLines line) lv tb st1.data.dmem) s st') st1) st :=
  ready_joined_at Prep.joinStop_ok (fun _ h ↦ .inl h.1) F.runs (fun K ↦ (F.cold K).runs) (fun _ ↦ h2.poolEnds) L0 F hs h

/-- **`Joins` for a family `G`** that has the context after each setup (`hcold`), for each stop set `J` of the claims (`hr`). -/
theorem joins_of_at {tls cell : BitVec 64} {Sd : Nat} {J : MachineState → Prop} (hJ : StopsOk J) (ha : ∀ st, ProverX64V3Clmul.Runtime.AllocAbort st → J st)
    (hr : ∀ {c}, G c → Prep.ClaimRuns J c S) (hG : ∀ {c}, G c → CallLib c tls cell off Sd) (hF : ∀ {c}, G c → LaunchLib c off S) (hI : ∀ s, I s → LoopBy s)
    (hcold : ∀ {c I P σ σ1 line lv tb d d1}, G c → ColdStart I c P σ σ1 off line lv tb d d1 → G (coldCtx c P σ1 (coldLines line) lv tb d1))
    (h1 : ∀ st, J st → Stop st) (h2 : ∀ {c}, G c → c.E.writes c.m0 (addrOf poolLabel) → ProverX64V3Clmul.DispKit.PoolEnds Stop c.rt tls off) : Joins G I Stop := fun {c _ _} hc hs h ↦
  (ready_joined_at hJ ha (hr hc) (fun K ↦ hr (hcold hc K)) (h2 hc) (hG hc) (hF hc) (hI _ hs) h).bind fun st1 h ↦ by
    rcases h with h | h | h | ⟨I, P, σ, σ1, line, lv, tb, launch, -, -, K, h⟩
    · exact .done _ (.inl (h1 _ h))
    · exact .done _ (.inr ⟨c, hc, h⟩)
    · exact .done _ (.inl h)
    · exact h.mono fun st' h ↦ h.imp (h1 _) fun h ↦ ⟨_, hcold hc K, h⟩

/-- **`Joins` for a family `G`** that has the context after each setup (`hcold`). -/
theorem joins_of {tls cell : BitVec 64} {Sd : Nat} (hG : ∀ {c}, G c → CallLib c tls cell off Sd) (hF : ∀ {c}, G c → LaunchLib c off S) (hI : ∀ s, I s → LoopBy s)
    (hcold : ∀ {c I P σ σ1 line lv tb d d1}, G c → ColdStart I c P σ σ1 off line lv tb d d1 → G (coldCtx c P σ1 (coldLines line) lv tb d1))
    (h1 : ∀ st, Prep.JoinStop st → Stop st) (h2 : ∀ {c}, G c → SetupStops Stop c.rt tls off) : Joins G I Stop :=
  joins_of_at Prep.joinStop_ok (fun _ h ↦ .inl h.1) (fun h ↦ (hF h).runs) hG hF hI hcold h1 fun h _ ↦ (h2 h).poolEnds

/-- **The loop head's bounds** hold again after each pass that goes on. -/
theorem bounds_keep : PassKeeps c fun s ↦ LoopBy s ∧ ShortBy s := by
  intro s y w hw hb hs
  exact ⟨hs.1.pass hw hb, hs.2.pass hw hb⟩

/-- **The calls that come of `e`**: the same call, at `e`'s start or a later one (`Later`), with what the passes and the dispatches take. -/
abbrev Calls (e : Ctx) (tls cell : BitVec 64) (off Sd S : Nat) (c : Ctx) : Prop := Later e c ∧ CallLib c tls cell off Sd ∧ LaunchLib c off S

/-- **`Joins` for the calls that come of `e`**: these have the context after each setup. `hla`, `hbl`: facts of `e`'s start. -/
theorem joins_libs {e : Ctx} {tls cell : BitVec 64} {Sd : Nat} (hla : LiveApart e.σ0 e.m0.dmem) (hbl : ∀ b ∈ e.bl0, b ∈ e.σ0.live) (hI : ∀ s, I s → LoopBy s)
    (h1 : ∀ st, Prep.JoinStop st → Stop st) (h2 : SetupStops Stop e.rt tls off) : Joins (Calls e tls cell off Sd S) I Stop :=
  joins_of (·.2.1) (·.2.2) hI (fun h K ↦ ⟨K.later h.1 hla hbl, h.2.1.cold K, h.2.2.cold K⟩) h1 fun h ↦ h.1.rt ▸ h2

/-- **`segments::run`**, from its entry to its epilogue (4843), or to a stop, whatever the state of the process's pool: from what one call takes. The call `c'` that returns
is `c`, or `c` from the end of the pool's setup on (`Later c c'`): the same code, plan, program, threads and start `x0`, `es0` of the model's run, and `c`'s registers and
return address, so `AtRet c'` is about `c`'s result and `c`'s run. Of the runtime where `c'` starts: `Later.move` (it and memory changed only as `c` may change them),
`Later.main`, `Later.blocks` (the objects' blocks), `Later.table` and `Later.tableAt` (`TABLE`). -/
theorem segRun_libs {tls cell : BitVec 64} {S0 Sd : Nat} (L : CallLib c tls cell off Sd) (F : LaunchLib c off S) (h1 : ∀ st, Prep.JoinStop st → Stop st)
    (h2 : SetupStops Stop c.rt tls off) (hpre : Leave.StartPre c) (hc : Contracts c.rt S0 tls cell off) (hS : S0 ≤ c.S)
    (hpool : PoolRest c c.σ0 c.tb0 c.bl0 c.m0.dmem) (hx : LoopBy c.x0) (hx' : ShortBy c.x0) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ c', Calls c tls cell off Sd S c' ∧ AtRet c' st') ∨ Stop st') ⟨c.m0, Host.addrOf c.k⟩ :=
  have so := Leave.Sofar.entry hpre
  segRun_joins (·.2.1) (joins_libs (I := fun s ↦ LoopBy s ∧ ShortBy s) so.apart (fun _ hb ↦ so.live_of_lv hb) (fun _ h ↦ h.1) h1 h2) (fun _ h ↦ h)
    (fun _ ↦ bounds_keep) (fun st h ↦ h1 st (.inl h)) ⟨.refl hpre.table.1, L, F⟩ hpre hc hS hpool ⟨hx, hx'⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Serial.ready_joined_at
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Serial.joins_of_at
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Serial.LaunchLib.runs
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Serial.ready_joined
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Serial.joins_of
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Serial.joins_libs
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Serial.segRun_libs
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Serial.LaunchLib.of_contracts
