module

public import ProverX64V3Clmul.Execute.SegRun.Top.Fences
public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.CountStep
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvCell
public import ProverAsm.Runtime.LibcWitness.Pool

/-!
# `merge`'s counts in `segments::run` (x86-64): a bucket

`cbucket_step` (`3511`): the bucket's cell's count is the one the segment found or the cell is in `held`, so nothing is
put (`CountBkt.item`: the next item, or the scan's end); else the count is to be put (`CountPut`, `3526`), after
`Mem::grow` (`3550`) if the cell is past `used`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open ProverX64V3Clmul.Runtime (AllocAbort)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState Mem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg Over inRange putCount putCountN putCount_of_none putCount_of_some)
open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (load_of eq64)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegmentsRun (code)

public section

variable [Host] {c : Ctx} {x : CountCtx} {q : CountObj} {g : Nat → BitVec 64} {st st' : MachineState}
  {G j0 v y : Nat}

/-- **A bucket** (`3511`): nothing to put, the scan done (`kE`) or the next item (`kT`); or its count to put (`kP`),
its cell covered; a stop of `Mem::grow` stops the run (`hR`). -/
theorem cbucket_step [ObPin] (hp : PlacedBut 3626 code c.k) (hL : Layout c) (hK : KitImage c)
    (htb0 : DlogTableAt c.σ0 c.m0.dmem c.tb0) (hgrow : MemGrowHoleSpec c.rt (c.S + walkFrame))
    (h : CountSt c x cCountBucket q g st) (hB : CountBkt x st.data G j0 v y) (h46 : g 46 = bucketAt x.ctrl y)
    (hI : ItemsPut x q.m v) {R : MachineState → Prop} (hR : ∀ st', AllocAbort st' → R st')
    (kE : ∀ (g' : Nat → BitVec 64) (st' : MachineState), CountSt c x (evJ 3551) q g' st' →
      ItemsPut x q.m x.items.length → Eventually (step1 Host.exe) R st')
    (kT : ∀ (j1 : Nat) (g' : Nat → BitVec 64) (st' : MachineState), CountSt c x (evJ 3496) q g' st' →
      CountScan x st'.data G j1 (v + 1) → ItemsPut x q.m (v + 1) → Eventually (step1 Host.exe) R st')
    (kP : ∀ (q' : CountObj) (g' : Nat → BitVec 64) (st' : MachineState), CountSt c x (evJ 3526) q' g' st' →
      CountPut c x G j0 v y q.m q'.m st'.data → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hget, hy, hf⟩ := hB.facts
  have hrs : cCountBucket.rs = Serial.baseRs ++ [outR, (46, 48)] := rfl
  have hRg := regions_of h.base hrs
  have hr0 := h.reg0 hrs
  set E := cCountBucket.envAt c.k g st.data with hE
  have hb0 : E.base 0 = c.R - 8#64 := Env.base_eq (n := 2456) (show (cCountBucket.regions g)[0]? = _ from hr0)
  have hb14 : E.base 14 = bucketAt x.ctrl y :=
    (Env.base_eq (n := 48) (show (cCountBucket.regions g)[14]? = _ by rw [hRg]; rfl)).trans h46
  -- the loads
  obtain ⟨w0, w32, w40, w44⟩ := h.tab.entry y hy hf
  have hk32 := wordAt4_lt w0
  have hk64 : x.T.key y < 2 ^ 64 := Nat.lt_trans hk32 (by norm_num)
  have l0 : (Sym.load 14 0 4).eval E = BitVec.ofNat 64 (x.T.key y) := load_of hb14 (by
    rw [show bucketAt x.ctrl y + BitVec.ofNat 64 0 = bucketAt x.ctrl y from BitVec.add_zero _]
    exact w0)
  have l32 : (Sym.load 14 32 4).eval E = BitVec.ofNat 64 (x.T.val y).cell.count := load_of hb14 w32
  have l40 : (Sym.load 14 40 4).eval E = BitVec.ofNat 64 (x.T.val y).init := load_of hb14 w40
  have l44 : (Sym.load 14 44 4).eval E = BitVec.ofNat 64 (x.T.val y).delta := load_of hb14 w44
  have llo : (Sym.load 0 168 4).eval E = BitVec.ofNat 64 x.held.1 := load_of hb0 (by
    rw [show c.R - 8#64 + BitVec.ofNat 64 168 = c.R + BitVec.ofNat 64 160 from frame_add c 160]
    exact h.tab.lo)
  have lhi : (Sym.load 0 44 4).eval E = BitVec.ofNat 64 x.held.2 := load_of hb0 (by
    rw [show c.R - 8#64 + BitVec.ofNat 64 44 = c.R + BitVec.ofNat 64 36 from frame_add c 36]
    exact h.tab.hi)
  have hl32 := wordAt4_lt h.tab.lo
  have hh32 := wordAt4_lt h.tab.hi
  obtain ⟨hm0, _, _, _, hM, -⟩ := h.ev.split hL hK
  have hu64 : q.m.used < 2 ^ 64 := wordAt8_lt hM.full.mem.used
  have lu : (Sym.var 64).eval E = BitVec.ofNat 64 q.m.used :=
    (mem_words h.base h.at2 (r := [outR, (46, 48)]) rfl (by decide) hM).1
  have hov := h.tab.rep y hy hf
  -- the conditions
  have ceq : ∀ {b : Bool}, (SBool.cmp .eq .W32 (.load 14 32 4) (.load 14 40 4)).eval E = b →
      ((x.T.val y).cell.count = (x.T.val y).init ↔ b = true) := fun h ↦
    cond_eq32 l32 l40 (wordAt4_lt w32) (wordAt4_lt w40) h
  have clo : ∀ {b : Bool}, (SBool.and (.not (.cmp .ult .W32 (.load 0 168 4) (.load 14 0 4)))
      (.not (.cmp .eq .W32 (.load 0 168 4) (.load 14 0 4)))).eval E = b → (x.T.key y < x.held.1 ↔ b = true) := fun h ↦
    cond_lo llo l0 hl32 hk32 h
  have chi : ∀ {b : Bool}, (SBool.cmp .ult .W32 (.load 14 0 4) (.load 0 44 4)).eval E = b →
      (x.T.key y < x.held.2 ↔ b = true) := fun h ↦ cond_hi lhi l0 hh32 hk32 h
  have cu : ∀ {b : Bool}, (SBool.or (.cmp .ult .W64 (.var 64) (.load 14 0 4)) (.cmp .eq .W64 (.var 64)
      (.load 14 0 4))).eval E = b → (q.m.used ≤ x.T.key y ↔ b = true) := fun h ↦ cond_used lu l0 hu64 hk64 h
  have off1 : x.T.key y < x.held.1 → inRange x.held (x.T.key y) = false := fun h ↦
    Bool.eq_false_iff.mpr fun h' ↦ by
      have h2 := (inRange_iff.mp h').1
      omega
  have off2 : ¬ x.T.key y < x.held.2 → inRange x.held (x.T.key y) = false := fun h ↦
    Bool.eq_false_iff.mpr fun h' ↦ h (inRange_iff.mp h').2
  have hnew : (x.T.val y).cell.count ≠ (x.T.val y).init → inRange x.held (x.T.key y) = false →
      putCountN (inRange x.held) x.ov (x.T.key y) = some ((x.T.val y).cell.count + (x.T.val y).delta) := fun h1 h2 ↦ by
    unfold putCountN
    rw [hov]
    exact ite_eq_left ⟨h1, h2⟩
  have hskip : (x.T.val y).cell.count = (x.T.val y).init ∨ inRange x.held (x.T.key y) = true →
      ItemsPut x q.m (v + 1) := fun hs ↦ hI.succ hget (putCount_of_none _ _ (by
    unfold putCountN
    rw [hov]
    refine ite_eq_right fun ⟨h1, h2⟩ ↦ ?_
    rcases hs with hs | hs
    · exact h1 hs
    · rw [hs] at h2
      cases h2))
  have hscr : ∀ {S : SState}, writesWithin S [(0, 0, 8), (0, 96, 100)] = true → writesWithin S scrLim = true := fun h ↦
    writes_mono h (by decide)
  obtain ⟨hwl, hw1, hw2⟩ := wCountBucket_within
  obtain ⟨⟨i0, i3⟩, ⟨s1, rbx1, r131, rsp1, rdi1, rsi1⟩, s2, rbx2, r132⟩ := wCountBucket_regs
  -- a leaf past the bucket
  have last : ∀ {S : SState} {st' : MachineState}, Match E S st'.data → writesWithin S scrLim = true →
      st'.pc = Host.addrOf (c.k + 3551) → edgeOk2 [] cCountBucket (evJ 3551) 14 S Serial.writable = true →
      ItemsPut x q.m (v + 1) → v + 1 = x.items.length → Eventually (step1 Host.exe) R st' :=
    fun hm hw hpc hok hI' hl ↦ kE _ _ (h.join hL hrs hm hw hpc hok wCountBucket_cov.1) (hl ▸ hI')
  have more : ∀ {S : SState} {st' : MachineState}, Match E S st'.data → writesWithin S scrLim = true →
      itemKept S = true → st'.pc = Host.addrOf (c.k + 3496) →
      edgeOk2 [] cCountBucket (evJ 3496) 14 S Serial.writable = true → ItemsPut x q.m (v + 1) →
      v + 1 ≠ x.items.length → Eventually (step1 Host.exe) R st' := fun hm hw hi hpc hok hI' hl ↦ by
    have hlt : v < x.items.length := hB.scan.lt
    exact kT _ _ _ (h.join hL hrs hm hw hpc hok wCountBucket_cov.2.1)
      (hB.pass hk32 (itemKept_next hm hi) (by omega)) hI'
  -- the bucket's facts at a leaf that puts it
  have put : ∀ {S : SState} {st' : MachineState}, Match E S st'.data → scanKept S = true →
      S.reg .rbx = some (.load 14 0 4) → S.reg .r13 = some (.load 14 44 4) →
      (∀ z < 4, findWrite 0 (96 + z) S.mem = some (.load 14 32 4, z)) →
      CountBkt x st'.data G j0 v y ∧ reg st'.data .rbx = BitVec.ofNat 64 (x.T.key y) ∧
        reg st'.data .r13 = BitVec.ofNat 64 (x.T.val y).delta ∧
        WordAt st'.data.dmem (c.R + 88#64) 4 (x.T.val y).cell.count := fun hm hs h1 h2 hw ↦ by
    refine ⟨hB.keep (scanKept_same hm hs), (hm.regs _ _ h1).trans l0, (hm.regs _ _ h2).trans l44, ?_⟩
    have hc32 := wordAt4_lt w32
    have h3 := LibcWitness.wordAt_of_write hm (show E.regions[0]? = some (c.R - 8#64, 2456) from hr0) (o := 96) (n := 4)
      (by decide) hw (x := (x.T.val y).cell.count) (by
        rw [l32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := (x.T.val y).cell.count) (by omega)]
        exact Nat.mod_eq_of_lt (by omega))
    rwa [show c.R - 8#64 + BitVec.ofNat 64 96 = c.R + 88#64 from frame_add c 88] at h3
  -- covered: the count's put
  have cover : ∀ {st' : MachineState}, Match E wCountBucket.S2 st'.data → st'.pc = Host.addrOf (c.k + 3526) →
      ¬ q.m.used ≤ x.T.key y → (x.T.val y).cell.count ≠ (x.T.val y).init → inRange x.held (x.T.key y) = false →
      Eventually (step1 Host.exe) R st' := fun hm hpc hu h1 h2 ↦ by
    obtain ⟨p1, p2, p3, p4⟩ := put hm s2 rbx2 r132 hw2
    refine kP q _ _ (h.join hL hrs hm (hscr (hwl _ (by simp))) hpc wCountBucket_edges.2.2.2.1 wCountBucket_cov.2.2.1)
      ⟨p1, ?_, hnew h1 h2, p2, p3, p4⟩
    unfold Mem.ensure
    rw [ite_eq_right hu]
  -- past `used`: `Mem::grow` first
  have grown : ∀ {st1 : MachineState}, Match E wCountBucket.S1 st1.data →
      Stop.Ok E c.k st1 (.call memGrowLabel 3550) → q.m.used ≤ x.T.key y →
      (x.T.val y).cell.count ≠ (x.T.val y).init → inRange x.held (x.T.key y) = false →
      Eventually (step1 Host.exe) R st1 := fun {st1} hm hpc hu h1 h2 ↦ by
    have hw := hscr (hwl wCountBucket.S1 (by simp))
    obtain ⟨p1, p2, p3, p4⟩ := put hm s1 rbx1 r131 hw1
    have hN := hnew h1 h2
    have hTab := h.tabLeaf hrs hm hw
    have h176 := (h.frame hrs hm hw).word h.h176 (by decide)
    refine h.ev.grow hL hK htb0 hgrow h.base h.at2 hrs (by rw [h.o45]; exact h.h176) hm hw rsp1 rdi1 hpc
      (k := x.T.key y) (by
        rw [show reg st1.data .rsi = _ from (hm.regs _ _ rsi1).trans l0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64])
      hk32 hu (fun r b k hr hb z hz ↦ ?_)
      wCountBucket_edges.2.2.1 wCountBucket_cov.2.2.2 (fun s' gs w g' r1 r2 r3 run ks ↦ ?_) hR
      fun bl' σ' tb' g' st2 hg' hE2 hA2 e45 hsv hfr hown hro ↦ ?_
    · -- the bucket is output `j`'s
      rw [hRg] at hb
      have hr' : r = 14 := by
        have := (List.getElem?_eq_some_iff.mp hb).1
        rw [List.length_append, baseRegions_length, List.length_map] at this
        simp only [List.length_cons, List.length_nil] at this
        omega
      subst hr'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (g 46, 48) = some (b, k) from hb))
      rw [h46]
      obtain ⟨r, hr, hin⟩ := h.tab.bucket_in hy hf hz
      exact ⟨r, List.mem_append_left _ hr, hin⟩
    · -- the model
      obtain ⟨e1, e2, e3⟩ := h.tab.seg s' w gs g' r1 r2 r3
      have hk := e3 (x.T.key y) (by rw [hov]; rfl)
      rw [mergeEvs_nil, mergeEvs_nil]
      refine congrArg some ((mergeEnd_put (m := q.m) hk).symm.trans (.trans ?_
        (mergeEnd_put (m := q.m.grow (x.T.key y)) hk)))
      rw [e1, e2, putCount_grow hN hu]
    · -- back at `3550`, then `3526`
      have hs2 : CountSt c x (evJ 3550) ⟨bl', σ', tb', q.m.grow (x.T.key y)⟩ g' st2 := {
        base := hg'
        o45 := e45.trans h.o45
        ev := hE2
        h176 := WordAt.of_agree h176 (hfr 176 8 (by decide))
        tab := hTab.agree (h.ev.slot_own h.h176) (hown x.own (List.subset_append_left _ _))
          (fun a ha ↦ hro a (.inl ha)) (hfr 160 4 (by decide)) (hfr 36 4 (by decide))
        at2 := hA2 }
      have w88 : WordAt st2.data.dmem (c.R + 88#64) 4 (x.T.val y).cell.count :=
        WordAt.of_agree p4 (hfr 88 4 (by decide))
      have hk2 : SameScan st1.data st2.data := ⟨hsv _ rfl, hsv _ rfl, hsv _ rfl, hsv _ rfl⟩
      obtain ⟨m3, s3, b3, d3⟩ := wTJ3550_regs
      refine At2.walkB hp hA2 wTJ3550 ⟨trivial, trivial⟩ ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, trivial⟩
      have hdm : st3.data.dmem = st2.data.dmem := hm3.dmem_eq_ro hA2.wf m3
      refine kP _ _ st3 (hs2.join hL (rest := []) rfl hm3 (writes_nil m3) hpc3 wTJ3550_edges wTJ3550_cov)
        ⟨(p1.keep hk2).keep (scanKept_same hm3 s3), ?_, hN, ?_, ?_, by rw [hdm]; exact w88⟩
      · show q.m.grow (x.T.key y) = _
        unfold Mem.ensure
        rw [ite_eq_left hu]
      · exact (hm3.regs _ _ b3).trans ((hsv _ rfl).trans p2)
      · exact (hm3.regs _ _ d3).trans ((hsv _ rfl).trans p3)
  refine At2.walkB hp h.at2 wCountBucket
    ⟨trivial, trivial, rfl, trivial, trivial, trivial, rfl, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · exact last hm (hscr (hwl _ (by simp))) hpc wCountBucket_edges.1 (hskip (.inl ((ceq hc.2.1).mpr rfl)))
      ((hB.item h.items_lt hc.1).mpr rfl)
  · exact more hm (hscr (hwl _ (by simp))) i0 hpc wCountBucket_edges.2.1 (hskip (.inl ((ceq hc.2.1).mpr rfl)))
      fun hl ↦ absurd ((hB.item h.items_lt hc.1).mp hl) (by decide)
  · exact grown hm hpc ((cu hc.1).mpr rfl) (fun he ↦ absurd ((ceq hc.2.2.1).mp he) (by decide))
      (off1 ((clo hc.2.1).mpr rfl))
  · exact cover hm hpc (fun hu ↦ absurd ((cu hc.1).mp hu) (by decide))
      (fun he ↦ absurd ((ceq hc.2.2.1).mp he) (by decide)) (off1 ((clo hc.2.1).mpr rfl))
  · refine last hm (hscr (hwl _ (by simp))) hpc wCountBucket_edges.2.2.2.2.1 (hskip (.inr (inRange_iff.mpr
      ⟨Nat.not_lt.mp fun h ↦ absurd ((clo hc.2.2.1).mp h) (by decide), (chi hc.2.1).mpr rfl⟩)))
      ((hB.item h.items_lt hc.1).mpr rfl)
  · refine more hm (hscr (hwl _ (by simp))) i3 hpc wCountBucket_edges.2.2.2.2.2 (hskip (.inr (inRange_iff.mpr
      ⟨Nat.not_lt.mp fun h ↦ absurd ((clo hc.2.2.1).mp h) (by decide), (chi hc.2.1).mpr rfl⟩)))
      fun hl ↦ absurd ((hB.item h.items_lt hc.1).mp hl) (by decide)
  · exact grown hm hpc ((cu hc.1).mpr rfl) (fun he ↦ absurd ((ceq hc.2.2.2.1).mp he) (by decide))
      (off2 fun h ↦ absurd ((chi hc.2.1).mp h) (by decide))
  · exact cover hm hpc (fun hu ↦ absurd ((cu hc.1).mp hu) (by decide))
      (fun he ↦ absurd ((ceq hc.2.2.2.1).mp he) (by decide)) (off2 fun h ↦ absurd ((chi hc.2.1).mp h) (by decide))

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
