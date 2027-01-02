module

public import ProverX64V3Clmul.Execute.SegRun.Top.FinFew
public import ProverX64V3Clmul.Execute.SegRun.Top.FinObjs
public import ProverX64V3Clmul.Execute.SegRun.Top.FinSite
public import ProverX64V3Clmul.Execute.SegRun.Top.FinWords
public import ProverX64V3Clmul.Execute.SegRun.Top.EnvNext
public import ProverX64V3Clmul.Execute.SegRun.Top.Held
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.End
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.EntryRebase
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Counts
import ProverAsm.Heavy

/-!
# `finish` is done (x86-64)

`AtFin.finish_drops_words`: from `finish`'s first block (3625) to its end (4690), with the facts of its passes and of the append (`FinishWords`); `AtFin.finish_drops`: without them.

`AtFin.dropsDone`: the end of the outputs' drops (`FinEndAt`) is the tail's start (`DropsDone`): the dispatch merged, the objects hold its result with the
segments' steps, and the function has the blocks that it names. `AtFin.finish_run`: from `finish`'s first block (`AtFin`, 3625) the code stops, or starts the next pass
at the dispatch's result, or returns with `segments::run`'s postcondition.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open ProverAsm.Statement (AtAllocFailure)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Runtime
open ProverAsm.Model.Execute (WalkState maxSteps)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments
open ProverAsm.Model.Trace (Emit CountRow)
open ProverX64V3Clmul.Execute.ExecOnce (SegRunPre SegRunPost segRunFrame)
open ProverX64V3Clmul.Execute.WalkMem (RowsHdr rowSetBlocks lanesBytes)
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (DropsDone AgainAt EntryPre DispatchCounts)
open ProverX64V3Clmul.Pool.FinishCall (FinG FinKept AtR)
open ProverX64V3Clmul.Trace.Append (Tbl)
open ProverX64V3Clmul.Hints (GPowHdr TableMem DlogTableAt)

public section

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat} {es' : List Emit} {bl own : List Region}
  {σ : RtState} {tb : Option GPowHdr} {st st' : MachineState} {P : PoolPlace} {l0 : Nat → BitVec 64 × Nat} {obl : Nat → List Region}
  {fx : Nat → List (BitVec 64 × Nat)} {sb : BitVec 64 → Prop} {z : StackParts} {rh : List RowsHdr} {Nr : Tbl → Nat} {hk : VecHdr} {nk : Nat}
  {hc hl : Nat → VecHdr} {X : Nat → Tbl → RowsHdr} {N : Nat → Tbl → Nat} {pcs : Nat} {nn : Nat → Nat} {hd : Nat → List Region}
  {σ1 σ2 σ' σE : RtState} {l1 l2 l : Nat → BitVec 64 × Nat} {m1 m2 d1 dS : DataMem} {b pp : BitVec 64} {m : MachineData} {hh : VecHdr}

omit [Host] in
/-- The words of `heldW` are of the frame's kept bytes, and none of the outputs' count. -/
theorem heldW_kept : ∀ r ∈ heldW, ∀ i < r.2, FinKept (r.1 + i) ∧ ¬ (16 ≤ r.1 + i ∧ r.1 + i < 24) := by
  intro r hr i hi
  unfold heldW at hr
  unfold FinKept
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at hi ⊢ <;> omega

/-- **`finish` is done**: the end of the outputs' drops is the tail's start, and the pool is ready for the next dispatch. -/
theorem AtFin.dropsDone (h : AtFin c s t yp p n es' bl own σ tb st)
    (K : FinCut c P σ l0 st.data.dmem bl own tb obl fx sb z rh Nr hk nk hc hl X N pcs nn hd) (al : RowsAligned st.data.dmem (c.ra + 48#64))
    (E : FinEndAt c (finG c P σ l0 st.data.dmem obl fx z) sb obl σ1 l1 m1 σ2 l2 m2 b σ' pp m d1 dS hh σE l st'.data.dmem)
    (I : FinInput c P σ l0 tb st.data.dmem) (S0 : PoolHeld c P σ l0 st.data.dmem) (hls : ExecOnce.LinksStatic st.data.dmem c.ma)
    (hLy : Layout c) (hdc : DispatchCounts c) (hat : AtR c.k 4690 c.R st') :
    ∃ bl' own', DropsDone c s t yp p n es' bl' own' σE tb st' ∧ SiteIn c σE tb (bl' ++ own') st'.data.dmem ∧
      ExecOnce.LinksStatic st'.data.dmem c.ma := by
  obtain ⟨s', gs, w, R⟩ := h.ran K
  obtain ⟨rows, rh', H⟩ := h.finHeld K al E R
  have L := E.finLeft
  have hpass := h.pass
  have hpassE := h.passE
  obtain ⟨vv, hPass, hyp⟩ := h.pass
  have henv := h.env.1
  have hsaved := h.base.saved
  obtain ⟨it, hS⟩ := h.slots
  have hpos := fun {b} ↦ h.pos (b := b)
  have hdis := h.disj.2
  clear h
  generalize st.data.dmem = d at *
  have so := K.so
  have la : LiveApart σE st'.data.dmem := E.rt.2.1
  have hbln : bl.Nodup := nodup_of_disjoint (List.pairwise_append.1 hdis).1 fun b hb ↦ hpos (List.mem_append_left _ hb)
  have hown : own.Nodup := nodup_of_disjoint (List.pairwise_append.1 hdis).2.1 fun b hb ↦ hpos (List.mem_append_right _ hb)
  -- the objects' parts
  obtain ⟨hm, hs, ent, hc0, pc0, rh0, hk0, O⟩ := R.objs.parts
  obtain rfl : rh0 = rh := rowSetAt_unique O.set K.parts.rows
  obtain rfl : hk0 = hk := (WalkMem.vecHdrAt_unique O.steps K.lay.steps).1
  obtain rfl : pc0 = pcs := by
    have e := O.run.counts.2.2.1
    rw [show c.ra + 24#64 + 16#64 = c.ra + 40#64 by rw [BitVec.add_assoc]; rfl] at e
    exact e.2.symm.trans K.psize
  -- the totals fit
  have hdisp : Dispatch (segMachine c.plan) p (Pass.bs n c.threads) yp (some (segFinish w gs)) := by
    have hd := Dispatch.ran (M := segMachine c.plan) R.run
    rw [R.merged] at hd
    exact hd
  have hlt : ∀ i, w.2.1.bytecodeCount i + (gs.map (·.1.bytecodeCount i)).sum < 2 ^ 32 := fun i ↦ by
    have hC := (hdc s t vv p n yp _ s' gs rows _ hPass hyp hpassE.1 R.run hdisp H.segRows).1
    have h1 : w.2.1.bytecodeCount i + (gs.map (·.1.bytecodeCount i)).sum ≤ w.2.1.steps := hC.1.2.2 i
    have h2 := mergeAll_maxSteps gs (List.ne_nil_of_length_pos R.pos) R.merged
    have h3 : maxSteps < 2 ^ 32 := by decide
    omega
  have hcn : ∀ i < pc0, _ := fun i hi ↦ K.count_end E R (fun i hi ↦ K.cnt_words R hi) hlt hi
  -- the new blocks of the objects
  have hn0 := hbln
  rw [O.blE, List.append_assoc] at hn0
  obtain ⟨nS, -, dS'⟩ := List.nodup_append.1 hn0
  have stay : ∀ r ∈ hm.blocks (gless w.1) ++ hs.block 40 ++ hc0.block 4, r ∈ bl ∧ r ∉ rowSetBlocks rh0 ++ hk0.block 200 := fun r hr ↦
    ⟨by rw [O.blE, List.append_assoc]; exact List.mem_append_left _ hr, fun h ↦ dS' r hr r h rfl⟩
  have cases : ∀ b ∈ hm.blocks (gless w.1) ++ hs.block 40 ++ hc0.block 4 ++ rowSetBlocks rh' ++ hh.block lanesBytes,
      b ∈ hm.blocks (gless w.1) ++ hs.block 40 ++ hc0.block 4 ∨ b ∈ rowSetBlocks rh' ++ hh.block lanesBytes := fun b hb ↦ by
    rw [List.append_assoc] at hb
    exact List.mem_append.1 hb
  have nbLive : ∀ b ∈ hm.blocks (gless w.1) ++ hs.block 40 ++ hc0.block 4 ++ rowSetBlocks rh' ++ hh.block lanesBytes, b ∈ σE.live := fun b hb ↦
    (cases b hb).elim (fun h ↦ K.blk_live L (List.mem_append_left _ (stay b h).1) (K.stay_not (stay b h).1 (stay b h).2)) (H.live b)
  have nbOld : ∀ b ∈ hm.blocks (gless w.1) ++ hs.block 40 ++ hc0.block 4 ++ rowSetBlocks rh' ++ hh.block lanesBytes, b ∈ bl ∨ b ∉ σ.live := fun b hb ↦
    (cases b hb).elim (fun h ↦ .inl (stay b h).1) fun h ↦ by
      by_cases h0 : b ∈ σ.live
      · exact .inl (K.lay.blMem b (H.old b h h0))
      · exact .inr h0
  have nbNodup : (hm.blocks (gless w.1) ++ hs.block 40 ++ hc0.block 4 ++ rowSetBlocks rh' ++ hh.block lanesBytes).Nodup := by
    rw [List.append_assoc]
    refine List.nodup_append.2 ⟨nS, H.nodup, ?_⟩
    rintro a ha b hb rfl
    exact (stay a ha).2 (H.old a hb (K.lay.live_bl (stay a ha).1))
  -- the function's blocks at the end
  obtain ⟨h1, buf, hO, eob, ecap⟩ := R.held
  obtain ⟨own', hown'⟩ : ∃ own' : List Region, own' = own.filter fun b ↦ decide (b ∉ (List.range (wordOf d (c.R + 16#64) 8)).flatMap obl) := ⟨_, rfl⟩
  have memO : ∀ b, b ∈ own' ↔ b ∈ own ∧ b ∉ (List.range (wordOf d (c.R + 16#64) 8)).flatMap obl := fun b ↦ by
    rw [hown', List.mem_filter, decide_eq_true_eq]
  have hso := K.sofar L E.rt hLy I.env E.hole memO (live_disjoint la nbNodup nbLive) nbLive nbOld
  have hso2 := Merge.Sofar.congr hso (lv' := (hm.blocks (gless w.1) ++ hs.block 40 ++ hc0.block 4 ++ rowSetBlocks rh' ++ hh.block lanesBytes) ++ own')
    fun b ↦ (List.mem_append.trans or_comm).trans List.mem_append.symm
  have hTb := (so.table c.tb0 K.pre.table).1
  have fw : ∀ {o v : Nat}, (∀ i < 8, FinKept (o + i) ∧ ¬ (16 ≤ o + i ∧ o + i < 24)) → WordAt d (c.R + BitVec.ofNat 64 o) 8 v →
      WordAt st'.data.dmem (c.R + BitVec.ofNat 64 o) 8 v := fun ho hw ↦ FinCut.frame_word L ho hw
  have kept : ∀ o, (o < 9 ∨ (24 ≤ o ∧ o ≤ 72) ∨ (88 ≤ o ∧ o ≤ 120) ∨ (136 ≤ o ∧ o ≤ 304) ∨ (320 ≤ o ∧ o ≤ 440) ∨ o = 656 ∨ (712 ≤ o ∧ o ≤ 792) ∨
      (816 ≤ o ∧ o ≤ 1016) ∨ (1048 ≤ o ∧ o ≤ 2440)) → ∀ i < 8, FinKept (o + i) ∧ ¬ (16 ≤ o + i ∧ o + i < 24) := fun o ho i hi ↦ by
    unfold FinKept
    omega
  have base : Base c 4690 σE ((hm.blocks (gless w.1) ++ hs.block 40 ++ hc0.block 4 ++ rowSetBlocks rh' ++ hh.block lanesBytes) ++ own') tb st' :=
    { at' := ⟨hat.pc, hat.rsp⟩
      df := hat.df
      saved := by
        refine ⟨fun i hi ↦ fw (kept _ ?_) (hsaved.1 i hi), fw (o := 2440) (kept _ (by decide)) hsaved.2⟩
        have : i < 6 := hi
        omega
      sofar := hso2 }
  have slots : HeadSlots c it st'.data.dmem :=
    { ma := fw (o := 8) (kept _ (by decide)) hS.ma
      ra := fw (o := 120) (kept _ (by decide)) hS.ra
      la := fw (o := 272) (kept _ (by decide)) hS.la
      res := fw (o := 320) (kept _ (by decide)) hS.res
      pl := fw (o := 440) (kept _ (by decide)) hS.pl
      plan8 := fw (o := 1016) (kept _ (by decide)) hS.plan8
      plan16 := fw (o := 760) (kept _ (by decide)) hS.plan16
      plan40 := fw (o := 752) (kept _ (by decide)) hS.plan40
      plan32 := fw (o := 1008) (kept _ (by decide)) hS.plan32
      links := fw (o := 976) (kept _ (by decide)) hS.links
      g := fw (o := 656) (kept _ (by decide)) hS.g
      prog := fw (o := 968) (kept _ (by decide)) hS.prog
      counts := fw (o := 1000) (kept _ (by decide)) hS.counts
      rows := fw (o := 992) (kept _ (by decide)) hS.rows
      inTask := fw (o := 64) (kept _ (by decide)) hS.inTask
      zero := fw (o := 744) (kept _ (by decide)) hS.zero
      mask := fw (o := 984) (kept _ (by decide)) hS.mask
      anon := fw (o := 432) (kept _ (by decide)) hS.anon }
  -- the `Mem`'s own bytes
  have mem : ∀ {q}, InRange c.ma WalkMem.memBytes q → st'.data.dmem.get? q = d.get? q := fun hq' ↦ by
    have mo : (c.ma, WalkMem.memBytes) ∈ objRegions c := by simp [objRegions]
    have hp := (List.pairwise_append.1 (List.pairwise_append.1 K.objs.2).1).1
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hp
    have nw : ∀ {r}, r ∈ objRegions c → NoWrap r.1 r.2 := fun hr ↦ K.objs.1 _ (List.mem_append_left _ (List.mem_append_left _ (.tail _ hr)))
    exact K.obj_byte L mo hq' (fun h ↦ not_inRange_both hp.2.2.1.2 (nw mo) (nw (FinCut.la_obj c)) hq' h)
      fun h ↦ not_inRange_both hp.2.2.1.1 (nw mo) (nw (FinCut.ra_obj c)) hq' (FinCut.rows_ra h)
  have env : RunEnv c σE tb st'.data.dmem := by
    refine henv.next so hso2 (K.table L I.env hTb) I.kit fun q hq ↦ ?_
    rcases hq with hq | hq
    · exact L.same q (K.table_same I.env hq)
    · exact mem (BarFix.sub (a := c.ma) (N := 768) (k := 728) hq (by decide) (by decide))
  -- the named blocks
  have held : OwnHeld c yp own' (fun _ ↦ False) h1 buf st'.data.dmem := by
    refine (hO.agree (fun r hr i hi ↦ ?_) (fun i hi ↦ ?_) fun q ⟨b0, hb, hq⟩ ↦ ?_).sub (fun b0 ↦ ?_) fun _ h ↦ h.elim
    · rw [← ad_add]
      exact L.frame _ (heldW_kept r hr i hi).1 (heldW_kept r hr i hi).2
    · have hq := countsLen_in (a := c.ra) hi
      refine K.obj_byte L (FinCut.ra_obj c) hq (K.ra_la hq) fun h ↦ ?_
      unfold InRange at h
      bv_omega
    · have hbo := (hO.mem b0).2 (.inl (List.mem_append_right _ (List.mem_append_left _ hb)))
      refine K.own_byte L hbo (fun hB ↦ ?_) hq
      rcases List.mem_cons.1 hB with e | hB
      · -- the outputs' array is none of the g-power table's blocks
        have hnd := (List.nodup_append.1 hO.nodup).2.2
        refine hnd b0 ?_ b0 (List.mem_append_left _ hb) rfl
        rw [e, ← eob, ← ecap]
        unfold Hdrs.vecs
        simp only [List.append_assoc]
        exact List.mem_append_left _ (List.mem_singleton_self _)
      · obtain ⟨i, hi, hB⟩ := List.mem_flatMap.1 hB
        exact hO.off b0 ⟨i, List.mem_range.1 hi, hB⟩ (List.mem_append_right _ (List.mem_append_left _ hb))
    · have key : b0 ∈ (List.range (wordOf d (c.R + 16#64) 8)).flatMap obl ↔ ∃ i < wordOf d (c.R + 16#64) 8, b0 ∈ obl i := by
        simp only [List.mem_flatMap, List.mem_range]
      rw [memO, hO.mem, key]
      constructor
      · rintro ⟨h2 | h2, h3⟩
        · exact .inl h2
        · exact absurd h2 h3
      · rintro (h2 | h2)
        · exact ⟨.inl h2, fun h3 ↦ hO.off b0 h3 h2⟩
        · exact h2.elim
  have wB : WordAt d (c.R + BitVec.ofNat 64 24) 8 h1.ob.toNat := by
    rw [eob]
    exact K.parts.wBase
  have wC : WordAt d (c.R + BitVec.ofNat 64 192) 8 h1.cap := by
    rw [ecap]
    exact K.wCap
  have owns : ∀ b0 ∈ own', b0 ∈ σE.live := fun b0 hb ↦ hso.live_of_lv (List.mem_append_left _ hb)
  have site : SiteIn c σE tb ((hm.blocks (gless w.1) ++ hs.block 40 ++ hc0.block 4 ++ rowSetBlocks rh' ++ hh.block lanesBytes) ++ own') st'.data.dmem :=
    ⟨P, l0, K.site_end L I.env hso2 (fun b0 hb hl ↦ (List.mem_append.1 hb).elim
      (fun h ↦ List.mem_append_left _ ((nbOld b0 h).resolve_right fun h0 ↦ h0 hl)) fun h ↦ List.mem_append_right _ ((memO b0).1 h).1), fun _ ↦ ⟨S0.fit, FinCut.siteW_end L S0.wr, S0.named⟩⟩
  refine ⟨_, own', ⟨hpass, hpassE, segFinish w gs, rows.map (·.emit), ?_, hdisp, s', gs, rows, R.run, H.segRows, rfl⟩, site, hls.kept (linksKept_of fun i hi ↦ mem (linksW_in hi))⟩
  exact
    { base := base
      slots := ⟨it, slots⟩
      env := env
      objs := K.objs_end L I hLy E.rt O hbln H hso hcn
      ownLive := fun b0 hb ↦ ⟨owns b0 hb, (la.2.2 b0 (owns b0 hb)).2.2.2.2.1⟩
      disj := by
        refine live_disjoint la (List.nodup_append.2 ⟨nbNodup, hown' ▸ hown.filter _, ?_⟩) fun b0 hb ↦
          (List.mem_append.1 hb).elim (nbLive b0) (owns b0)
        rintro a ha b0 hb rfl
        have ho := ((memO a).1 hb).1
        exact (nbOld a ha).elim (fun h ↦ K.lay.disj a h ho) fun h ↦ h (K.lay.live_own ho)
      held := ⟨h1, buf, held, fw (o := 24) (kept _ (by decide)) wB, fw (o := 192) (kept _ (by decide)) wC,
        ecap.trans (R.len'.symm.trans R.len)⟩ }

/-- **`AtFin.finish_drops` with `FinishWords`** at the same state, and with the steps `es'` of `AtFin` named. The premises are the same. -/
theorem AtFin.finish_drops_steps (h : AtFin c s t yp p n es' bl own σ tb st) (hpre : EntryPre c) (hLy : Layout c)
    (S : AtSite c P σ l0 tb (bl ++ own) st.data.dmem) (S0 : PoolHeld c P σ l0 st.data.dmem) (I : FinInput c P σ l0 tb st.data.dmem)
    (hls : ExecOnce.LinksStatic st.data.dmem c.ma) (hz : z.Fit (c.S + WalkMem.walkFrame) P.Sd)
    {kt kc ka kd ks kk ko kr kg kE kR kF : Nat} (hp : NativeRustcX64.Placed Execute.SegmentsRun.code c.k)
    (hpT : NativeRustcX64.Placed Execute.ExecuteRunClosure02.code kt) (hpC : NativeRustcX64.Placed Execute.FinishClosure2Closure0.code kc)
    (hpA : NativeRustcX64.Placed Execute.RowSetAppend.code ka) (hpD : NativeRustcX64.Placed Execute.TraceRowsClosure0.code kd)
    (hpS : NativeRustcX64.Placed Execute.TraceRowsClosure03.code ks) (hpK : NativeRustcX64.Placed Execute.TraceRowsClosure02.code kk)
    (hpO : NativeRustcX64.Placed DropGlue.RunVec2.oCode ko) (hpRs : NativeRustcX64.Placed DropGlue.RowSet.rsCode kr)
    (hpG : NativeRustcX64.Placed DropGlue.Seg.sCode kg) (hpE : NativeRustcX64.Placed Execute.SegmentsEventGrowOne.code kE)
    (hpR : NativeRustcX64.Placed ReserveCore.code kR) (hpF : NativeRustcX64.Placed FinishGrowCore.code kF)
    (hd : ClaimDrains c.rt P.Sd P.cell P.off) (h208 : 208 ≤ P.Sd) (hbud : c.rt.budget ≤ P.Sd) (hSr : P.Sd + 128 ≤ z.Sr)
    (hcpy : MemcpySpec c.rt z.Sm) (halloc : RustAllocSpec c.rt z.Sa) (hmalSd : MallocSpec c.rt P.Sd) (hreSd : ReallocSpec c.rt P.Sd)
    (htls : TlsGetAddrSpec c.rt z.Sap (P.tbs 0)) (hplt : PltJmp "__tls_get_addr") (hfree : FreeSpec c.rt z.Sap) {Sf : Nat} (hfreeO : FreeSpec c.rt Sf)
    (hSf : Sf + 80 ≤ z.Sap) :
    Eventually (step1 Host.exe) (fun st' ↦ FailStop (¬ yp.2.2.size ≤ yp.2.1.steps) st' ∨
      (∃ bl' own' σ' tb', DropsDone c s t yp p n es' bl' own' σ' tb' st' ∧ SiteIn c σ' tb' (bl' ++ own') st'.data.dmem ∧
        ExecOnce.LinksStatic st'.data.dmem c.ma) ∧ ∃ obl fx, FinishWords c P σ l0 obl fx z st.data.dmem st') st := by
  have hdc := Leave.dispatchCounts_of_entry hpre
  obtain ⟨obl, fx, sb, rh, Nr, hk, nk, hc, hl, X, N, pcs, nn, hd', K, al⟩ := h.finCut (EntryPre.held hpre) S hz
  have hF := K.finPre
  obtain ⟨e, hx, hC⟩ := h.passPre (EntryPre.held hpre) K.parts (F := finG c P σ l0 st.data.dmem obl fx z) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ ↦ rfl, rfl⟩ hF
    K.passOff
  have hpcs := h.srcPcs (F := finG c P σ l0 st.data.dmem obl fx z) rfl rfl hF.stack hF.rows
  refine (Pool.FinishCall.finish_to_drops_hole (F := finG c P σ l0 st.data.dmem obl fx z) hp hpT hpC hpA hpD hpS hpK hpO hpRs hpG hpE hpR hpF hd h208 hbud
    hSr hcpy halloc hmalSd hreSd htls hplt hfree hfreeO hSf hF hx hC hpcs e K.outsHeap h.base.at'.1 h.base.at'.2 h.base.df rfl).bind fun st1 h1 ↦ ?_
  rcases h1 with h1 | ⟨hole, σ1, l1, m1, σ2, l2, m2, b, σ', pp, m, σE, l, a1, ⟨a2, a3⟩, a4, a5, a6, a9, d1, dS, hh, a7, a10, a11, a8⟩
  · exact .done _ (.inl (h1.imp fun h0 hks ↦ h0 (Nat.lt_of_le_of_lt (h.few hks K) (by decide))))
  have E : FinEndAt c (finG c P σ l0 st.data.dmem obl fx z) sb obl σ1 l1 m1 σ2 l2 m2 b σ' pp m d1 dS hh σE l st1.data.dmem :=
    { pre := hF
      fixP := hx
      cntP := hC
      ent := e
      heap := K.outsHeap
      pcs := hpcs
      fix := a1
      cnt := a2
      lines := a3
      here := a7
      stepsAl := a8
      left := by rw [FinG.dropped_holed]; exact a5
      rt := a6
      hole := hole }
  obtain ⟨bl', own', D⟩ := h.dropsDone K al E I S0 hls hLy hdc a4
  obtain ⟨s1, s2, s3, w1, w2, w3, w4⟩ := Pool.FinishCall.words_unhole hF a1 a2 a5 a6 a7
  exact .done _ (.inr ⟨⟨bl', own', σE, tb, D⟩, obl, fx, K.form al, s1, l1, m1, s2, l2, m2, b, s3, pp, m, σE, l, w1, w2, a4, w3, a9, d1, dS, hh, w4, a10, a11⟩)

/-- **`AtFin.finish_drops` with `FinishWords`** at the same state. The premises are the same. -/
theorem AtFin.finish_drops_words (h : AtFin c s t yp p n es' bl own σ tb st) (hpre : EntryPre c) (hLy : Layout c)
    (S : AtSite c P σ l0 tb (bl ++ own) st.data.dmem) (S0 : PoolHeld c P σ l0 st.data.dmem) (I : FinInput c P σ l0 tb st.data.dmem)
    (hls : ExecOnce.LinksStatic st.data.dmem c.ma) (hz : z.Fit (c.S + WalkMem.walkFrame) P.Sd)
    {kt kc ka kd ks kk ko kr kg kE kR kF : Nat} (hp : NativeRustcX64.Placed Execute.SegmentsRun.code c.k)
    (hpT : NativeRustcX64.Placed Execute.ExecuteRunClosure02.code kt) (hpC : NativeRustcX64.Placed Execute.FinishClosure2Closure0.code kc)
    (hpA : NativeRustcX64.Placed Execute.RowSetAppend.code ka) (hpD : NativeRustcX64.Placed Execute.TraceRowsClosure0.code kd)
    (hpS : NativeRustcX64.Placed Execute.TraceRowsClosure03.code ks) (hpK : NativeRustcX64.Placed Execute.TraceRowsClosure02.code kk)
    (hpO : NativeRustcX64.Placed DropGlue.RunVec2.oCode ko) (hpRs : NativeRustcX64.Placed DropGlue.RowSet.rsCode kr)
    (hpG : NativeRustcX64.Placed DropGlue.Seg.sCode kg) (hpE : NativeRustcX64.Placed Execute.SegmentsEventGrowOne.code kE)
    (hpR : NativeRustcX64.Placed ReserveCore.code kR) (hpF : NativeRustcX64.Placed FinishGrowCore.code kF)
    (hd : ClaimDrains c.rt P.Sd P.cell P.off) (h208 : 208 ≤ P.Sd) (hbud : c.rt.budget ≤ P.Sd) (hSr : P.Sd + 128 ≤ z.Sr)
    (hcpy : MemcpySpec c.rt z.Sm) (halloc : RustAllocSpec c.rt z.Sa) (hmalSd : MallocSpec c.rt P.Sd) (hreSd : ReallocSpec c.rt P.Sd)
    (htls : TlsGetAddrSpec c.rt z.Sap (P.tbs 0)) (hplt : PltJmp "__tls_get_addr") (hfree : FreeSpec c.rt z.Sap) {Sf : Nat} (hfreeO : FreeSpec c.rt Sf)
    (hSf : Sf + 80 ≤ z.Sap) :
    Eventually (step1 Host.exe) (fun st' ↦ FailStop (¬ yp.2.2.size ≤ yp.2.1.steps) st' ∨
      (∃ es2 bl' own' σ' tb', DropsDone c s t yp p n es2 bl' own' σ' tb' st' ∧ SiteIn c σ' tb' (bl' ++ own') st'.data.dmem ∧
        ExecOnce.LinksStatic st'.data.dmem c.ma) ∧ ∃ obl fx, FinishWords c P σ l0 obl fx z st.data.dmem st') st :=
  (h.finish_drops_steps hpre hLy S S0 I hls hz hp hpT hpC hpA hpD hpS hpK hpO hpRs hpG hpE hpR hpF hd h208 hbud hSr hcpy halloc hmalSd hreSd htls hplt hfree hfreeO hSf).mono
    fun _ h ↦ h.imp_right fun h ↦ ⟨⟨es', h.1⟩, h.2⟩

/-- **`finish`, from its first block to its end** (x86-64). From the cut `AtFin` (3625) the process ends at a failed allocation, or, where the run has more Keccak states than steps, at an allocation failure's entry (`FailStop`), or is at the tail's
start (`DropsDone`, 4690) with the dispatch merged, the pool ready for the next dispatch, and the links' table,
where empty, at the static group.

The premises: `S` is the pool at the cut; `hls` the links' table there; `I` the call's environment there (INPUT facts, `FinInput`); `hz` the callees' stacks; the placed code; the drain's
claims and the C library's contracts. -/
theorem AtFin.finish_drops (h : AtFin c s t yp p n es' bl own σ tb st) (hpre : EntryPre c) (hLy : Layout c)
    (S : AtSite c P σ l0 tb (bl ++ own) st.data.dmem) (S0 : PoolHeld c P σ l0 st.data.dmem) (I : FinInput c P σ l0 tb st.data.dmem)
    (hls : ExecOnce.LinksStatic st.data.dmem c.ma) (hz : z.Fit (c.S + WalkMem.walkFrame) P.Sd)
    {kt kc ka kd ks kk ko kr kg kE kR kF : Nat} (hp : NativeRustcX64.Placed Execute.SegmentsRun.code c.k)
    (hpT : NativeRustcX64.Placed Execute.ExecuteRunClosure02.code kt) (hpC : NativeRustcX64.Placed Execute.FinishClosure2Closure0.code kc)
    (hpA : NativeRustcX64.Placed Execute.RowSetAppend.code ka) (hpD : NativeRustcX64.Placed Execute.TraceRowsClosure0.code kd)
    (hpS : NativeRustcX64.Placed Execute.TraceRowsClosure03.code ks) (hpK : NativeRustcX64.Placed Execute.TraceRowsClosure02.code kk)
    (hpO : NativeRustcX64.Placed DropGlue.RunVec2.oCode ko) (hpRs : NativeRustcX64.Placed DropGlue.RowSet.rsCode kr)
    (hpG : NativeRustcX64.Placed DropGlue.Seg.sCode kg) (hpE : NativeRustcX64.Placed Execute.SegmentsEventGrowOne.code kE)
    (hpR : NativeRustcX64.Placed ReserveCore.code kR) (hpF : NativeRustcX64.Placed FinishGrowCore.code kF)
    (hd : ClaimDrains c.rt P.Sd P.cell P.off) (h208 : 208 ≤ P.Sd) (hbud : c.rt.budget ≤ P.Sd) (hSr : P.Sd + 128 ≤ z.Sr)
    (hcpy : MemcpySpec c.rt z.Sm) (halloc : RustAllocSpec c.rt z.Sa) (hmalSd : MallocSpec c.rt P.Sd) (hreSd : ReallocSpec c.rt P.Sd)
    (htls : TlsGetAddrSpec c.rt z.Sap (P.tbs 0)) (hplt : PltJmp "__tls_get_addr") (hfree : FreeSpec c.rt z.Sap) {Sf : Nat} (hfreeO : FreeSpec c.rt Sf)
    (hSf : Sf + 80 ≤ z.Sap) :
    Eventually (step1 Host.exe) (fun st' ↦ FailStop (¬ yp.2.2.size ≤ yp.2.1.steps) st' ∨
      ∃ es2 bl' own' σ' tb', DropsDone c s t yp p n es2 bl' own' σ' tb' st' ∧ SiteIn c σ' tb' (bl' ++ own') st'.data.dmem ∧
        ExecOnce.LinksStatic st'.data.dmem c.ma) st :=
  (h.finish_drops_words hpre hLy S S0 I hls hz hp hpT hpC hpA hpD hpS hpK hpO hpRs hpG hpE hpR hpF hd h208 hbud hSr hcpy halloc hmalSd hreSd htls hplt hfree hfreeO hSf).mono
    fun _ h ↦ h.imp_right And.left

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.AtFin.dropsDone
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.AtFin.finish_drops
