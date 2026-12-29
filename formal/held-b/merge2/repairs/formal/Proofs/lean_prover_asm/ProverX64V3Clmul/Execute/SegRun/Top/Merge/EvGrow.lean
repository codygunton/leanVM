module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvStore
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.MemStep
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Call
public import ProverX64V3Clmul.Execute.WalkMem.CallHole

/-!
# `Mem::grow` from the merge's events and counts in `segments::run` (x86-64)

`EvAt.grow`: from a leaf of any cut that writes only scratch words (`scrLim`) and calls `Mem::grow` with a cell `k` at or
past `used`, the state at the return's join (`evJ`) with memory `m.grow k`, the callee-saved registers and the frame
kept; or a stop.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open ProverX64V3Clmul.Runtime (AllocAbort)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState Mem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg SegOut Event mergeAll)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Trace (ofNat_toNat')
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Execute.SegRun (slot outBytes)
open ProverX64V3Clmul.Execute.SegWalk (AgreeAt)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (leaf_rsp)

public section

variable [Host] {c : Ctx} {i i' : Nat} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own ab : List Region} {σ : RtState} {tb : Option GPowHdr}
  {l : List Event} {m : Mem GPow} {st st1 : MachineState} {it : BitVec 64} {g : Nat → BitVec 64}

/-- The call's ghosts but the `Mem`'s words are the cut's. -/
private theorem gMem_keep {E : Env} {d : MachineData} {x : Nat} (h1 : x ≠ 64) (h2 : x ≠ 65) (h3 : x ≠ 66) :
    gC [] [] [(3, 8, 65), (3, 16, 66), (3, 736, 64)] E d x = E.vars x := by
  have hn : [(3, 8, 65), (3, 16, 66), (3, 736, 64)].find?
      (fun q : Nat × Nat × Nat ↦ q.2.2 == x) = none := List.find?_eq_none.mpr fun q hq he ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp at he <;> omega
  simp only [gC, hn, List.find?_nil]
  rfl

/-- **`Mem::grow(k)`** from a leaf of the cut `A` that writes only scratch words, each of its
windows in the function's blocks: `EvAt` at the return's join `evJ i'` with memory `m.grow k` (`kB`), the model's step `hstep` given; or a
stop (`hR`). -/
theorem EvAt.grow [ObPin] (hL : Layout c) (hK : KitImage c) (htb0 : DlogTableAt c.σ0 c.m0.dmem c.tb0)
    (hgrow : MemGrowHoleSpec c.rt (c.S + walkFrame)) (h : EvAt c i s t yp p n j es' bl own ab σ tb l m st)
    (hg : BaseG c it g) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH A P g st c.rel) {rest : List (Nat × Nat)}
    (hrs : A.rs = Serial.baseRs ++ outR :: rest) (h176 : WordAt st.data.dmem (c.R + 176#64) 8 (g 45).toNat)
    {S : SState} (hm : Match (A.envAt c.k g st.data) S st1.data) (hw : writesWithin S scrLim = true)
    (hrsp : S.reg .rsp = some (.ptr 0 0)) (hrdi : S.reg .rdi = some (.ptr 3 0))
    (hpc : Stop.Ok (A.envAt c.k g st.data) c.k st1 (.call memGrowLabel i')) {k : Nat}
    (hrsi : (reg st1.data .rsi).toNat = k) (hk : k < 2 ^ 32) (hu : m.used ≤ k)
    (hW : ∀ (r : Nat) (b : BitVec 64) (k : Nat), 14 ≤ r → (A.regions g)[r]? = some (b, k) → ∀ x < k,
      InRegions (own ++ ab) (b + BitVec.ofNat 64 x))
    (hok : callOk2 [] [] [(3, 8, 65), (3, 16, 66), (3, 736, 64)] A (evJ i') 14 S Serial.writable
      [(3, 0, 768)] [] = true)
    (hcov : (A.dirty ++ Serial.writable ++ [(3, 0, 768)]).all
      (covered [] (exOf [] [(3, 8, 65), (3, 16, 66), (3, 736, 64)]) A (evJ i')) = true)
    (hstep : ∀ (s' : WalkState GPow) (gs : List SegOut) (w : WalkState GPow) (g : SegOut),
      ProverAsm.Model.Segments.RunSegs (ProverAsm.Model.Segments.segMachine c.plan) p (Pass.bs n c.threads) 0 yp
        (some (s', gs)) → gs[j]? = some g →
      mergeAll (ProverAsm.Model.Segments.segMachine c.plan) p (Pass.bs n c.threads)
        ((Pass.bs n c.threads).length - 1) 0 s' (gs.take j) = some w →
      ∀ run ks,
        mergeEvs l m run ks (midSeg w.1 g (lastOf j gs.length)) p (bnd n c.threads j) (lastOf j gs.length) =
          mergeEvs l (m.grow k) run ks (midSeg w.1 g (lastOf j gs.length)) p (bnd n c.threads j)
            (lastOf j gs.length))
    {R : MachineState → Prop} (hR : ∀ st', AllocAbort st' → R st')
    (kB : ∀ (bl' : List Region) (σ' : RtState) (tb' : Option GPowHdr) (g' : Nat → BitVec 64) (st' : MachineState),
      BaseG c it g' → EvAt c i' s t yp p n j es' bl' own ab σ' tb' l (m.grow k) st' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH (evJ i') (fun _ _ ↦ True) g' st' c.rel → g' 45 = g 45 →
      (∀ r, calleeSaved r = true → reg st'.data r = reg st1.data r) →
      (∀ o k, o + k ≤ 2448 → AgreeAt st1.data.dmem st'.data.dmem (c.R + BitVec.ofNat 64 o) k) →
      (∀ l : List Region, l ⊆ own ++ ab → ∀ q, InRegions l q →
        st'.data.dmem.get? q = st1.data.dmem.get? q) →
      (∀ q, InRegions c.KS.ro q ∨ c.KS.reads q → st'.data.dmem.get? q = st1.data.dmem.get? q) →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st1 := by
  have hRg := regions_of hg hrs
  set E := A.envAt c.k g st.data with hEd
  have hreg0 : (A.regions g)[0]? = some (c.R - 8#64, 2456) := by rw [hRg]; rfl
  have hb3 : E.base 3 = c.ma := Env.base_eq (n := 768) (show (A.regions g)[3]? = _ by rw [hRg]; rfl)
  -- the state at the call
  have h1 := h.leaf hL hA hreg0 hm hw
  have henv1 := h1.env.env.1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  obtain ⟨hm0, rs, hbl, hrs0, hM, hes, hso1, hrest, hcont⟩ := h1.split hL hK
  dsimp only at henv1 hM hes hso1 hcont
  have hrsp1 : rspOf st1.data = c.R - 8#64 := leaf_rsp hreg0 hm hrsp
  have hrdi1 : reg st1.data .rdi = c.ma := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ hrdi]
    show E.base 3 + BitVec.ofInt 64 0 = _
    rw [hb3, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
  have hpre : MemCallPre c.rt (c.S + walkFrame) σ (reg st1.data .rdi) hm0 (gless m) tb st1.data ∧
      (reg st1.data .rsi).toNat < 2 ^ 32 ∧ (gless m).used ≤ (reg st1.data .rsi).toNat := by
    rw [hrdi1, hrsi]
    exact ⟨memCallPre hL hso1 henv1 hM hes hrsp1 (hm.df.trans h.env.base.df), hk, hu⟩
  -- output `j`'s window is a block of the function's
  obtain ⟨_, gs, _, gj, ob, _, hO, -⟩ := id h1.model
  have hj : j < gs.length := (List.getElem?_eq_some_iff.mp hO.gj').1
  have h176a : WordAt st1.data.dmem (c.R + 176#64) 8 (g 45).toNat :=
    (leaf_frame hA hreg0 (h.env.objs.1.1 (c.R - 8#64, 2456) (by simp)) hm hw).word h176 (by decide)
  have h45 : g 45 = slot ob j := BitVec.eq_of_toNat_eq (h176a.2.symm.trans hO.words.2.2.2.2.2)
  have hreg13 : ∀ (b : BitVec 64) (k : Nat), E.regions[13]? = some (b, k) → b = g 45 ∧ k = 584 := fun b k hb ↦ by
    have hb' : (A.regions g)[13]? = some (b, k) := hb
    rw [hRg] at hb'
    obtain ⟨e1, e2⟩ := Prod.mk.inj (Option.some.inj (show some (g 45, 584) = some (b, k) from hb'))
    exact ⟨e1.symm, e2.symm⟩
  have hwin : ∀ (r : Nat) (b : BitVec 64) (k : Nat), 13 ≤ r → E.regions[r]? = some (b, k) → ∀ i < k,
      MemQuiet c σ tb hm0 (gless m) st1.data.dmem (b + BitVec.ofNat 64 i) := fun r b k hr hb i hi ↦ by
    rcases Nat.eq_or_lt_of_le hr with rfl | hr
    · obtain ⟨rfl, rfl⟩ := hreg13 b k hb
      have hin := List.mem_append_left ab hO.blocks.1
      exact quiet_live hL hso1 (b := (ob, outBytes * gs.length)) (List.mem_append_right _ hin)
        (hrest _ (List.mem_append_right _ hin)) (by rw [h45]; exact slot_in hj hi)
    · obtain ⟨y, hy, hin⟩ := hW r b k hr hb i hi
      exact quiet_live hL hso1 (List.mem_append_right _ hy) (hrest y (List.mem_append_right _ hy)) hin
  have hEr : ∀ r < 13, E.regions[r]? = (Top.baseRegions c)[r]? := fun r hr ↦ by
    show (A.regions g)[r]? = _
    rw [hRg, List.getElem?_append_left (by rw [baseRegions_length]; exact hr)]
  refine (At2.callS (Stp := AllocAbort) (B := evJ i') (H' := NoH)
    (Pc := fun m1 ↦ MemCallPre c.rt (c.S + walkFrame) σ (reg m1 .rdi) hm0 (gless m) tb m1 ∧
      (reg m1 .rsi).toNat < 2 ^ 32 ∧ (gless m).used ≤ (reg m1 .rsi).toNat)
    (Qc := fun m1 m' ↦ MemCallPost c.rt (c.S + walkFrame) σ (reg m1 .rdi) hm0 (gless m) tb
      ((gless m).grow (reg m1 .rsi).toNat) (fun _ ↦ False) [] (fun _ _ ↦ True) m1 m' ∧ HoleKept m1 m')
    (P' := fun g' m' ↦ BaseG c it g' ∧ g' 45 = g 45 ∧ m'.df = false ∧
      (∀ r, calleeSaved r = true → reg m' r = reg st1.data r) ∧ ∃ σ' hm' tb',
      MemBack c σ σ' hm0 hm' (gless m) (gless (m.grow k)) tb tb' (rs ++ (own ++ ab)) st1.data.dmem m'.dmem)
    hA hm hpc (hgrow σ hm0 (gless m) tb) hpre rfl (σ := []) (res := [])
    (resM := [(3, 8, 65), (3, 16, 66), (3, 736, 64)]) (p := 14)
    (lim := Serial.writable) (clim := [(3, 0, 768)]) (cp := [])
    (Rc := MemRc c σ tb hm0 (gless m) st1.data) hok fun st2 hpost ↦ ?_).bind
    fun st2 h2 ↦ h2.elim (fun hA2 ↦ ?_) fun h2 ↦ .done _ (hR st2 h2)
  · obtain ⟨hP, hhole⟩ := hpost
    rw [hrdi1, hrsi] at hP
    obtain ⟨hdf2, σ', hm', tb', hB, hrt⟩ := memBack hL hso1 hrsp1 htb0 hrest hP hhole
    set g' := gC [] [] [(3, 8, 65), (3, 16, 66), (3, 736, 64)] E st2.data
    have hgl : ∀ x, x ≠ 64 → x ≠ 65 → x ≠ 66 → g' x = g x := fun x h1 h2 h3 ↦ gMem_keep h1 h2 h3
    have hg' : BaseG c it g' := baseG_of_low hg fun x hx ↦ hgl x (by omega) (by omega) (by omega)
    have e45 : g' 45 = g 45 := hgl 45 (by decide) (by decide) (by decide)
    have hRr : (evJ i').regions g' = Top.baseRegions c ++ [(g' 45, 584)] :=
      regions_of hg' (C := evJ i') (rest := [outR]) rfl
    have hr0' : ((evJ i').envAt c.k g' st2.data).regions[0]? = some (c.R - 8#64, 2456) := by
      show ((evJ i').regions g')[0]? = _
      rw [hRr]
      rfl
    have hb0' : ((evJ i').envAt c.k g' st2.data).base 0 = c.R - 8#64 := Env.base_eq (n := 2456) hr0'
    have hb13' : ((evJ i').envAt c.k g' st2.data).base 13 = g 45 := by
      rw [← e45]
      exact Env.base_eq (n := 584) (show ((evJ i').regions g')[13]? = _ by rw [hRr]; rfl)
    have h176b : WordAt st2.data.dmem (c.R + 176#64) 8 (g 45).toNat :=
      WordAt.of_agree h176a fun x hx ↦ (hB.quiet _ (quiet_frame hL hso1 henv1
        (p := c.R + 176#64 + BitVec.ofNat 64 x) (inRange_off (show 176 + x < 2448 by omega)))).1
    have heff := memCall_eff hL hK (E := E) (B := evJ i') (g' := g') (pn := 14) hEr hwin
      (fun r b k hr x hx ↦ hk1 _ (hA.wf.mapped r b k hr x hx)) hso1 henv1 hrsp1 hB hrt
    refine ⟨heff, (fun q hq ↦ by cases hq), fresh2_none (by show (Serial.baseRs ++ [outR]).length ≤ 14; decide), fun q hq ↦ ?_, fun q hq ↦ ?_, fun a ha ↦ ?_,
      hg', e45, hdf2, heff.saved, σ', hm', tb', hB⟩
    · -- the alias: output `j` at the frame's word `176`
      obtain rfl : q = outAl := List.mem_singleton.mp hq
      show ((evJ i').envAt c.k g' st2.data).load 0 (176 + 8) 8 =
        ((evJ i').envAt c.k g' st2.data).base 13 + BitVec.ofInt 64 0
      rw [frame_load hb0' h176b, hb13', ofNat_toNat',
        show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
    · -- the bounds: the spills' and the constants' alignment
      have hq' : q ∈ Serial.spillAligned ++ evAligned := hq
      rcases List.mem_append.mp hq' with hq' | hq'
      · exact spill_ok hg' hL hr0' (show ((evJ i').regions g')[10]? = _ by rw [hRr]; rfl)
          (show ((evJ i').regions g')[11]? = _ by rw [hRr]; rfl) q hq'
      · exact evAligned_ok hL hg' hr0' q hq'
    · -- the frame
      exact (covered_cov (H := fun _ ↦ False) (H' := fun _ ↦ False) (gC_gok _ _ _ _ _) hcov
        (fun _ h ↦ h) a ha).elim .inl fun h ↦ .inr (.inl h)
  · -- past the call
    obtain ⟨hg', e45, hdf2, hsv, σ', hm', tb', hB⟩ := hA2.p
    have hsoF : Sofar c σ' (hm'.blocks (gless (m.grow k)) ++ rs ++ own ++ ab) tb' st2.data.dmem :=
      Sofar.congr hB.after fun b ↦ by
        simp only [List.mem_append]
        tauto
    have hE2 : EvAt c i' s t yp p n j es' (hm'.blocks (gless (m.grow k)) ++ rs) own ab σ' tb' l (m.grow k) st2 :=
      hcont hB ⟨List.suffix_refl _, h.room⟩ hstep (base_of_at2 hA2 rfl hL hdf2 hsoF)
    refine kB _ σ' tb' _ st2 hg' hE2 { hA2 with p := trivial } e45 hsv (fun o k ho x hx ↦ ?_)
      (fun l hl q ⟨b, hb, hin⟩ ↦ (hB.quiet q (quiet_live hL hso1 (List.mem_append_right _ (hl hb))
        (hrest b (List.mem_append_right _ (hl hb))) hin)).1) fun q hq ↦ (hB.quiet q (quiet_ro hso1 (hK q hq))).1
    exact (hB.quiet _ (quiet_frame hL hso1 henv1 (by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_off0 (show o + x < 2448 by omega)))).1

end

#guard_axioms EvAt.grow

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
