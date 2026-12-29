module

public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.WorkerData
public import ProverX64V3Clmul.Execute.SegRun.Launch.Effect
public import ProverX64V3Clmul.Execute.SegRun.Top.ColdNext
public import ProverX64V3Clmul.Execute.SegRun.Top.Origin
import ProverAsm.Heavy

/-!
# The launch's facts across the pool's setup in the call (x86-64)

A process with no pool sets it up between 2006 and 2028 (`cold_setup`). The segments' dispatch then runs in the rebased call (`Ctx.rebase`).

- `Orig.rebase`: the entry's facts, for the rebased call;
- `LaunchKeep.setup`, `LNow.setup`: the launch's facts at the setup's end;
- `LIn.setup`: `LIn` of the rebased call, at 2006 with the data that the setup leaves.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Prep

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr VecHdrAt)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg segmentCount)
open ProverX64V3Clmul.Hints (GPowHdr TableMem DlogTableAt TableBlocksOffStack tableNew inRange_off0 inRange_off)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame segRunImageRegions)
open ProverX64V3Clmul.Execute.SegRun (outBytes runBytes)
open ProverX64V3Clmul.Execute.SegWalk (AgreeAt)
open ProverX64V3Clmul.Execute.WalkMem (memBytes)

public section

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat} {es es' : List ProverAsm.Model.Trace.Emit} {bl own lv pn : List Region}
  {σ σ1 : RtState} {tb : Option GPowHdr} {ob : BitVec 64} {pg : Nat → BitVec 64} {r : Fx} {st st1 : MachineState} {W : BitVec 64 → Prop} {d d1 : DataMem}
  {q : BitVec 64}

/-! ## The entry's facts, for the rebased call -/

omit [Host] in
theorem rebase_own [Kraken.Labels] {c : Ctx} (h1 : ¬ c.σ0.own q) (h2 : ¬ InRegions c.bl0 q) : ¬ (c.rebase σ1 pn).σ0.own q := fun h ↦
  h.elim h1 fun ⟨b, hb, _, hin⟩ ↦ h2 ⟨b, hb, hin⟩

omit [Host] in
theorem rebase_blk [Kraken.Labels] {c : Ctx} (h : ¬ InRegions c.bl0 q) : ¬ InRegions (c.rebase σ1 pn).bl0 q := fun ⟨b, hb, hin⟩ ↦
  h ⟨b, (rebase_bl0 hb).1, hin⟩

/-- A new block of the setup holds no byte that the program had at the entry. -/
theorem new_off (so : Sofar c σ lv tb d) (H : SetupStep c W σ d σ1 d1) (hpn : ∀ b ∈ pn, b ∈ σ1.live ∧ b ∉ σ.live) (h1 : ¬ c.σ0.own q)
    (h2 : (c.m0.dmem.get? q).isSome) (h3 : ¬ InRegions c.bl0 q) : ∀ b ∈ pn, ¬ InRange b.1 b.2 q := fun b hb hin ↦
  (so.free_src (H.new b (hpn b hb).1 (hpn b hb).2 q hin)).elim h1 fun h ↦ h.elim (isSome_isNone h2) h3

/-- **The entry's facts for the rebased call.** -/
theorem Orig.rebase (O : Orig c) (so : Sofar c σ lv tb d) (H : SetupStep c W σ d σ1 d1) (hpn : ∀ b ∈ pn, b ∈ σ1.live ∧ b ∉ σ.live) :
    Orig (c.rebase σ1 pn) := by
  have ro : ∀ {rs}, ExecOnce.RoPlaced c.E c.S c.σ0 c.bl0 c.tb0 c.m0 rs →
      ExecOnce.RoPlaced c.E c.S (c.rebase σ1 pn).σ0 (c.rebase σ1 pn).bl0 c.tb0 c.m0 rs := fun h r hr ↦ by
    obtain ⟨a1, a2, a3, a4⟩ := h r hr
    refine ⟨a1, a2, a3, fun i hi ↦ ?_⟩
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := a4 i hi
    have hbl : ¬ InRegions c.bl0 (r.1 + BitVec.ofNat 64 i) := fun ⟨b, hb, hin⟩ ↦ b3 ⟨b, List.mem_append_right _ hb, hin⟩
    refine ⟨b1, rebase_own b2 hbl, fun ⟨b, hb, hin⟩ ↦ ?_, b4, b5, b6, fun b hb ↦ (List.mem_append.1 hb).elim (b7 b) (new_off so H hpn b2 (a1 i hi) hbl b)⟩
    rcases List.mem_append.1 hb with hb | hb
    · exact b3 ⟨b, List.mem_append_left _ hb, hin⟩
    · exact rebase_blk hbl ⟨b, hb, hin⟩
  have T := (so.table _ O.table).1
  refine ⟨O.planWF, O.readsGot, O.roReads, ⟨O.segRo.1, ro O.segRo.2⟩, ⟨O.segPools.1, ro O.segPools.2⟩, ?_⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := O.table
  refine ⟨a1, a2, fun q hq ho ↦ ho.elim (a3 q hq) fun ⟨b, _, hb, hin⟩ ↦ ?_, a4, ?_⟩
  · obtain ⟨hm, -, hno, -, -⟩ := T
    refine (H.new b (hpn b hb).1 (hpn b hb).2 q hin).elim (hno q hq) (isSome_isNone ?_)
    obtain ⟨r, hr, hq⟩ := hq
    rw [List.mem_singleton.1 hr] at hq
    exact ProverAsm.Runtime.BarFix.mapped hm hq
  · have e : (c.rebase σ1 pn).tb0 = c.tb0 := rfl
    rw [e]
    cases h : c.tb0 with
    | none => rw [h] at a5; exact a5
    | some g =>
      rw [h] at a5
      exact ⟨a5.1, a5.2.1, a5.2.2.1, fun b hb ↦ ⟨List.mem_append_left _ (a5.2.2.2.1 b hb).1, (a5.2.2.2.1 b hb).2⟩, a5.2.2.2.2⟩

/-! ## The launch's facts at the setup's end -/

/-- **A safe byte that the setup does not write** is kept. -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.Top.SetupStep.safe_same (H : SetupStep c W σ d σ1 d1) (h : Safe c σ d q) (hw : ¬ W q) : d1.get? q = d.get? q :=
  H.same q fun h' ↦ h'.elim h.1.1 fun h' ↦ h'.elim (isSome_isNone h.1.2) fun h' ↦ h'.elim (fun h' ↦ h.2 (scratchRet_of_scratch h')) hw

/-- A byte of the call's blocks is kept. -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.Top.SetupStep.blk_same (H : SetupStep c W σ d σ1 d1) (so : Sofar c σ lv tb d) (hP : PoolOff c lv d W) {b : Region} (hb : b ∈ lv) (hq : InRange b.1 b.2 q) :
    d1.get? q = d.get? q :=
  H.safe_same (so.live_safe (so.live_of_lv hb) hq) fun hw ↦ (hP q hw).2.1 ⟨b, List.mem_append_right _ hb, hq⟩

/-- **The setup as a dispatch** that writes no output and no page, and builds no `TABLE`. -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.Top.SetupStep.eff (H : SetupStep c W σ d σ1 d1) (hf : ∀ o < 2448, d1.get? (c.R + BitVec.ofNat 64 o) = d.get? (c.R + BitVec.ofNat 64 o))
    (hT : DlogTableAt σ1 d1 tb) : LaunchEff c yp p n ob pg bl own [] W σ tb d σ1 tb d1 where
  kept := H.kept
  same := fun q hq ↦ H.same q fun h ↦ hq (by
    rcases h with h | h | h | h
    exacts [.inl h, .inr (.inr (.inr (.inr (.inr h)))), .inr (.inl h), .inr (.inr (.inr (.inr (.inl h))))])
  frame := fun o ho _ ↦ hf o ho
  own := H.own
  live := H.live
  fresh := fun x hx hn ↦ ⟨(H.rt.2.1.2.2 x hx).2.2.2.2.1, H.new x hx hn⟩
  apart := H.rt.2.1
  nb := ⟨fun _ h ↦ absurd h List.not_mem_nil, .nil⟩
  step := fun _ ↦ rfl
  table := hT
  tableNew := fun b hb ↦ by cases tb <;> exact absurd hb List.not_mem_nil

/-- **What the merge keeps, at the setup's end.** -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.Top.LaunchKeep.setup (hL : Layout c) (hso : Sofar c σ (bl ++ own) tb d) (hK : LaunchKeep c yp p n ob pg es bl own σ tb d) (H : SetupStep c W σ d σ1 d1)
    (hP : PoolOff c (bl ++ own) d W) (hW : ∀ q, W q → ¬ TableMem tb q)
    (hf : ∀ o < 2448, d1.get? (c.R + BitVec.ofNat 64 o) = d.get? (c.R + BitVec.ofNat 64 o)) (hT : DlogTableAt σ1 d1 tb)
    (hstk : TableBlocksOffStack tb (c.virt d1) (c.S + segRunFrame)) : LaunchKeep c yp p n ob pg es bl own σ1 tb d1 := by
  have E : LaunchEff c yp p n ob pg bl own [] W σ tb d σ1 tb d1 := H.eff hf hT
  have A := hK.agree hL hso E hP
  have obj : ∀ r ∈ objRegions c, ∀ q, InRange r.1 r.2 q → ¬ W q := fun r hr q hq hw ↦ (hP q hw).2.1 ⟨r, List.mem_append_left _ hr, hq⟩
  have MK := hK.mergeKeep hL hso E A hstk
  rw [List.append_nil] at MK
  refine ⟨MK, (hK.objs.swapRt E.own E.live E.fresh).agree fun q hq ↦ H.safe_same (ObjsFoot.safe hL hso hK.keep.env.1 hK.objs
    (fun r hr ↦ hso.live_of_lv (List.mem_append_left _ hr)) hq) fun hw ↦ ?_, fun pt hpt i hi ↦ ?_, ?_⟩
  · rcases hq with h | h | h | ⟨x, hx, h⟩ | h | h | ⟨ctrl, h1, h2, h⟩
    · exact obj (c.ma, memBytes) (by simp [objRegions]) q h hw
    · exact obj (c.ra, runBytes) (by simp [objRegions]) q h hw
    · exact obj (c.la, 24) (by simp [objRegions]) q h hw
    · exact (hP q hw).2.1 ⟨x, List.mem_append_right _ (List.mem_append_left _ hx), h⟩
    · exact (hP q hw).1 (.inl h)
    · exact hW q hw h
    · exact (hP q hw).2.2 ctrl h1 h2 h
  · -- the page table's words
    have hpt0 : WordAt d (c.ma + 8#64) 8 pt.toNat := hpt.of_agree fun i hi ↦
      (A.objs (c.ma, memBytes) (by simp [objRegions]) _ (inRange_off (o := 8) (by show 8 + i < 768; omega))).symm
    refine (hK.pages pt hpt0 i hi).of_agree fun k hk ↦ ?_
    obtain ⟨hm, _, _, _, _, _, _, hM, -, -, -, -, -, -, hbl, -⟩ := hK.objs
    have hg := hM.full.mem.pages
    obtain rfl : pt = hm.pt.ptr := BitVec.eq_of_toNat_eq (hpt0.2.symm.trans hg.hdr.2.2)
    have hv : VecHdrAt d c.ma hm.pt yp.1.pages := ⟨hg.hdr.1, hg.hdr.2, hg.len, hg.le⟩
    obtain ⟨b, hb, hin⟩ := vec_elem_in hv hi hk
    have hb' : b ∈ hm.blocks (gless yp.1) := by
      rw [WalkMem.MemHdrs.blocks_eq]
      simp only [WalkMem.MemHdrs.base, List.mem_append]
      exact .inl (.inl (.inl (.inl (.inl hb))))
    exact H.blk_same hso hP (List.mem_append_left _ (by rw [hbl]; simp [hb'])) hin
  · obtain ⟨h, buf, hH, e⟩ := hK.held
    refine ⟨h, buf, hH.agree (fun r hr i hi ↦ ?_) (fun i hi ↦ A.objs (c.ra, runBytes) (by simp [objRegions]) _ (countsLen_in hi)) fun q ⟨b, hb, hin⟩ ↦
      H.blk_same hso hP (List.mem_append_right _ (hH.table_sub hb)) hin, e⟩
    have h1 := heldW_le r hr
    rw [win_add]
    exact hf _ (by omega)

/-- **What the workers need, at the setup's end.** -/
theorem LNow.setup (hso : Sofar c σ (bl ++ own) tb d) (hN : LNow c r yp ob pg bl own d) (H : SetupStep c W σ d σ1 d1) (hP : PoolOff c (bl ++ own) d W)
    (hL : Layout c) (hf : ∀ o < 2448, d1.get? (c.R + BitVec.ofNat 64 o) = d.get? (c.R + BitVec.ofNat 64 o)) : LNow c r yp ob pg bl own d1 := by
  have fr : FrSame c d d1 := fun o _ h ↦ hf o h
  refine { hN with table := hN.table.of_agree fun q hq ↦ ?_, env := fr.env hN.env, parLo := fr.parLo hN.parLo, copy := ?_, countsLen := hN.countsLen.of_agree fun i hi ↦ ?_ }
  · rcases hq with hq | ⟨b, hb, hin⟩
    · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
      have hi' : i < 648 := hi
      rw [show c.R + 1744#64 + BitVec.ofNat 64 i = c.R + BitVec.ofNat 64 (1744 + i) from win_add ..]
      exact hf _ (by omega)
    · exact H.blk_same hso hP (List.mem_append_right _ (hN.tableOwn b hb)) hin
  · obtain ⟨pv, hv, hB, hw⟩ := hN.copy
    refine ⟨pv, SegWalk.VecHdrAt.agree hv (fr.fa 776 24 (by decide) (by decide)), hB, fun i hi ↦ (hw i hi).of_agree fun k hk ↦ ?_⟩
    refine H.blk_same hso hP (List.mem_append_right _ (hB (by omega)).1) ?_
    have hle := hv.2.2.2
    exact inRange_off (show 8 * i + k < 8 * pv.cap.toNat by omega)
  · have hq := countsLen_in (a := c.ra) hi
    exact H.safe_same (hso.obj_safe hL (r := (c.ra, runBytes)) (by simp [objRegions]) hq) fun hw ↦ (hP _ hw).2.1
      ⟨(c.ra, runBytes), List.mem_append_left _ (by simp [objRegions]), hq⟩

/-- **The launch's facts after the pool's setup**, for the rebased call, at 2006 with the setup's data. -/
theorem LIn.setup (L : LIn c s t yp p n es' bl own σ tb ob pg r st) (H : SetupStep c W σ st.data.dmem σ1 st1.data.dmem) (hP : PoolOff c (bl ++ own) st.data.dmem W)
    (hW : ∀ q, W q → ¬ TableMem tb q)
    (hf : ∀ o < 2448, st1.data.dmem.get? (c.R + BitVec.ofNat 64 o) = st.data.dmem.get? (c.R + BitVec.ofNat 64 o))
    (hpn : ∀ b ∈ pn, b ∈ σ1.live ∧ b ∉ σ.live) (so1 : Sofar (c.rebase σ1 pn) σ1 (bl ++ own) tb st1.data.dmem) (hrsp : rspOf st1.data = c.R)
    (hdf : st1.data.df = false) :
    LIn (c.rebase σ1 pn) s t yp p n es' bl own σ1 tb ob pg r ⟨st1.data, Host.addrOf (c.k + 2006)⟩ := by
  have O1 := L.orig.rebase L.sofar H hpn
  have T1 := (so1.table _ O1.table).1
  have K := L.keep.setup L.layout L.sofar H hP hW hf T1 fun g e b hb ↦ so1.stackLive b (table_live T1 e hb)
  have fr : FrSame c st.data.dmem st1.data.dmem := fun o _ h ↦ hf o h
  have fw : ∀ {o v : Nat}, o + 8 ≤ 2448 → WordAt st.data.dmem (c.R + BitVec.ofNat 64 o) 8 v → WordAt st1.data.dmem (c.R + BitVec.ofNat 64 o) 8 v := fun h hw ↦
    hw.of_agree fun i hi ↦ by
      rw [win_add]
      exact hf _ (by omega)
  have hN := L.now.setup L.sofar H hP L.layout hf
  obtain ⟨MK, hO, hPg, h, buf, hH, e⟩ := K
  have E1 : RunEnv (c.rebase σ1 pn) σ1 tb st1.data.dmem := have h := MK.env.1
    ⟨h.shared, h.readsOk, h.jt, h.wconsts, h.roTable, h.constsTable, h.ro, h.consts, h.table, h.errConsts, h.runRo, h.kitSafe⟩
  have E2 : ArgsEnv (c.rebase σ1 pn) σ1 st1.data.dmem := have h := MK.env.2
    ⟨h.table, h.tableWords, h.consts, h.groupPool⟩
  refine ⟨L.layout.rebase, O1, ⟨⟨⟨rfl, hrsp⟩, hdf, ?_, so1⟩, ?_, ?_, ?_, fw (o := 72) (by decide) L.launch.segs, ⟨E1, E2⟩, ?_⟩,
    ⟨hN.inv, hN.table, hN.tableOwn, hN.tablePw, hN.segs2, hN.env, hN.parLo, hN.copy, hN.pgs, hN.countsLen, hN.streamsLen⟩,
    ⟨⟨⟨E1, E2⟩, MK.fit, MK.out, MK.pred, MK.bounds, MK.segs, MK.outVec, MK.table, MK.roTable, MK.disj, MK.objs⟩, hO, hPg, h, buf,
      ⟨hH.table, hH.pages, hH.cursors, hH.steps, hH.args, hH.bounds, hH.flag, hH.len, hH.mem, hH.nodup, hH.off⟩, e⟩, L.pages, L.segs, L.table, L.ow⟩
  · obtain ⟨h1, h2⟩ := L.launch.base.saved
    exact ⟨fun i hi ↦ fw (by simp [savedRegs] at hi; omega) (h1 i hi), fw (o := 2440) (by decide) h2⟩
  · obtain ⟨v, hv, e⟩ := L.launch.pass
    exact ⟨v, ⟨hv.walk, hv.prep, hv.cont⟩, e⟩
  · obtain ⟨hg, h⟩ := L.launch.passE
    exact ⟨⟨hg.counts, hg.cnts, hg.marks, hg.inv, hg.streams, hg.ins⟩, h⟩
  · obtain ⟨it, h⟩ := L.launch.slots
    exact ⟨it, fw (o := 8) (by decide) h.ma, fw (o := 120) (by decide) h.ra, fw (o := 272) (by decide) h.la, fw (o := 320) (by decide) h.res,
      fw (o := 440) (by decide) h.pl, fw (o := 1016) (by decide) h.plan8, fw (o := 760) (by decide) h.plan16, fw (o := 752) (by decide) h.plan40,
      fw (o := 1008) (by decide) h.plan32, fw (o := 976) (by decide) h.links, fw (o := 656) (by decide) h.g, fw (o := 968) (by decide) h.prog,
      fw (o := 1000) (by decide) h.counts, fw (o := 992) (by decide) h.rows, fw (o := 64) (by decide) h.inTask, fw (o := 744) (by decide) h.zero,
      fw (o := 984) (by decide) h.mask, fw (o := 432) (by decide) h.anon⟩
  · obtain ⟨ob', bp, henv, h1, h2, hw⟩ := L.launch.wenv
    refine ⟨ob', bp, fr.env henv, h1, h2, fun j hj ↦ ?_⟩
    have hj : j < segmentCount n c.threads + 1 := hj
    exact (hw j hj).of_agree fun k hk ↦ H.blk_same L.sofar hP (List.mem_append_right _ h2)
      (inRange_off (show 8 * j + k < 8 * (segmentCount n c.threads + 1) by omega))

end

end ProverX64V3Clmul.Execute.SegRun.Top.Prep

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Prep.LIn.setup
