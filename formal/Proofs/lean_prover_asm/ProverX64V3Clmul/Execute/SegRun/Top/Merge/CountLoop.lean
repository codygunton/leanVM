module

public import ProverX64V3Clmul.Execute.SegRun.Top.Fences
public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.CountBucket
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.CountCell

/-!
# `merge`'s counts in `segments::run` (x86-64): the scan

`counts_walk`: from the counts' cut (`3480`, `EvAt.toCounts`) to `3551`, every full bucket's count put; or a stop of
`Mem::grow`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open ProverX64V3Clmul.Runtime (AllocAbort)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState Mem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg Over)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Trace (ofNat_toNat')
open ProverX64V3Clmul.Execute.SegRun.Worker (CtrlAt notGrp_low16)
open ProverX64V3Clmul.Execute.SegRun (slot)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (load_of)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegmentsRun (code)

public section

variable [Host] {c : Ctx} {x : CountCtx} {q : CountObj} {g : Nat → BitVec 64} {st : MachineState}

/-- **The scan from its head** (`3496`): by induction on the full buckets left. -/
theorem cscan_walk [ObPin] (hp : PlacedBut 3626 code c.k) (hL : Layout c) (hK : KitImage c)
    (htb0 : Hints.DlogTableAt c.σ0 c.m0.dmem c.tb0) (hgrow : MemGrowHoleSpec c.rt (c.S + walkFrame))
    {R : MachineState → Prop} (hR : ∀ st', AllocAbort st' → R st')
    (kE : ∀ (q' : CountObj) (g' : Nat → BitVec 64) (st' : MachineState), CountSt c x (evJ 3551) q' g' st' →
      ItemsPut x q'.m x.items.length → Eventually (step1 Host.exe) R st') :
    ∀ (N v G j0 : Nat) (q : CountObj) (g : Nat → BitVec 64) (st : MachineState), x.items.length ≤ v + N →
      CountSt c x (evJ 3496) q g st → CountScan x st.data G j0 v → ItemsPut x q.m v →
      Eventually (step1 Host.exe) R st := by
  intro N
  induction N with
  | zero =>
    intro v G j0 q g st hN _ hS _
    have h : v < x.items.length := hS.lt
    omega
  | succ N ih =>
    intro v G j0 q g st hN h hS hI
    have kB : ∀ (G j0 y : Nat) (g' : Nat → BitVec 64) (st' : MachineState), CountSt c x cCountBucket q g' st' →
        CountBkt x st'.data G j0 v y → g' 46 = bucketAt x.ctrl y → Eventually (step1 Host.exe) R st' :=
      fun G j0 y g' st' h1 h2 h3 ↦ cbucket_step hp hL hK htb0 hgrow h1 h2 h3 hI hR (kE q)
        (fun j1 g2 st2 k1 k2 k3 ↦ ih (v + 1) G j1 q g2 st2 (by omega) k1 k2 k3) fun q' g2 st2 k1 k2 ↦
          cpage_step hp hL hK k1 k2 fun _ g3 st3 l1 l2 ↦ ccell_step hp hL hK l1 l2 hI kE
            fun j1 q3 g4 st4 l3 l4 l5 ↦ ih (v + 1) G j1 q3 g4 st4 (by omega) l3 l4 l5
    exact ctest_step hp hL hK h hS (kB G j0) fun g' st' h1 h2 h3 h4 ↦
      cgroups_walk hp hL hK kB (x.T.mask + 1) G j0 g' st' (by omega) h1 h2 h3 h4

variable {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat} {es' : List ProverAsm.Model.Trace.Emit}
  {bl own ab : List Region} {σ : RtState} {tb : Option GPowHdr} {m : Mem GPow} {it : BitVec 64}

/-- **The counts made serial** (`3480` to `3551`): every full bucket of output `j`'s overlay passed (`kE`), or a stop of
`Mem::grow` (`hR`). -/
theorem counts_walk [ObPin] (hp : PlacedBut 3626 code c.k) (hL : Layout c) (hK : KitImage c)
    (htb0 : Hints.DlogTableAt c.σ0 c.m0.dmem c.tb0) (hgrow : MemGrowHoleSpec c.rt (c.S + walkFrame))
    (hg : BaseG c it g) (h : EvAt c 3480 s t yp p n j es' bl own ab σ tb [] m st)
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cCounts0 (fun _ _ ↦ True) g st c.rel) {R : MachineState → Prop}
    (hR : ∀ st', AllocAbort st' → R st')
    (kE : ∀ (x : CountCtx) (q : CountObj) (g' : Nat → BitVec 64) (st' : MachineState),
      x.s = s → x.t = t → x.yp = yp → x.p = p → x.n = n → x.j = j → x.es' = es' → x.own = own → x.ab = ab →
      CountSt c x (evJ 3551) q g' st' → ItemsPut x q.m x.items.length → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hrs : cCounts0.rs = Serial.baseRs ++ [outR, (46, 16)] := rfl
  have hRg := regions_of hg hrs
  set E := cCounts0.envAt c.k g st.data with hE
  have hb0 : E.base 0 = c.R - 8#64 := Env.base_eq (n := 2456) (show (cCounts0.regions g)[0]? = _ by rw [hRg]; rfl)
  have hb13 : E.base 13 = g 45 := Env.base_eq (n := 584) (show (cCounts0.regions g)[13]? = _ by rw [hRg]; rfl)
  have hb14 : E.base 14 = g 46 := Env.base_eq (n := 16) (show (cCounts0.regions g)[14]? = _ by rw [hRg]; rfl)
  -- output `j` and the window
  have h176 : WordAt st.data.dmem (c.R + 176#64) 8 (g 45).toNat := by
    obtain ⟨_, gs, _, _, ob, _, hO, -⟩ := id h.model
    have hw := hO.words.2.2.2.2
    have e := hA.m.aliases (fl 176 8) 13 0 rfl
    have e1 : (fl 176 8).eval E = slot ob j :=
      (frame_load hb0 (o := 176) hw).trans (ofNat_toNat' _)
    have e2 : g 45 = slot ob j := by
      have e3 : (fl 176 8).eval E = g 45 := by
        rw [show (fl 176 8).eval E = E.base 13 + BitVec.ofInt 64 0 from e, hb13]
        exact BitVec.add_zero _
      exact e3.symm.trans e1
    rw [e2]
    exact hw
  obtain ⟨ctrl, T, ov, held, F⟩ := h.countF h176
  have w54 := out_word hg hA (rest := [(46, 16)]) rfl (o := 408) (v := 54) (by decide)
  have e54 : g 54 = ctrl := BitVec.eq_of_toNat_eq (w54.2.symm.trans F.tab.ctrlW.2)
  have e46 : g 46 = ctrl := by
    have e : ovC.eval E = E.base 14 + BitVec.ofInt 64 0 := hA.m.aliases ovC 14 0 rfl
    rw [hb14] at e
    exact (BitVec.add_zero _).symm.trans (e.symm.trans e54)
  let x : CountCtx := ⟨s, t, yp, p, n, j, es', own, ab, it, g 45, ctrl, T, ov, held⟩
  have hSt : CountSt c x cCounts0 ⟨bl, σ, tb, m⟩ g st := ⟨hg, rfl, h, h176, F, hA⟩
  have hit : WordAt st.data.dmem (g 45 + BitVec.ofNat 64 432) 8 x.items.length := by
    have h := F.tab.itemsW
    rw [BitVec.add_assoc] at h
    exact h
  have hitE : (Sym.load 13 432 8).eval E = BitVec.ofNat 64 x.items.length := load_of hb13 hit
  have hlen := hSt.items_lt
  obtain ⟨m0, m1, r14, rbp, r15, r12⟩ := wCounts0_regs
  refine At2.walkB hp hA wCounts0 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- no entry
    have h0 : x.items.length = 0 := (cond_test0 hitE hlen hc.1).mpr rfl
    refine kE x _ _ st' rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (hSt.join hL hrs hm (writes_nil m0) hpc wCounts0_edges.1 wCounts0_cov.1) fun y hy ↦ ?_
    rw [h0] at hy
    exact absurd hy (by simp)
  · -- the first group
    have h0 : ¬ x.items.length = 0 := fun h ↦ absurd ((cond_test0 hitE hlen hc.1).mp h) (by decide)
    have hgrp : CtrlAt E 14 (oview T) (16 * 0) := fun i hi ↦ by
      show st.data.dmem.get? (E.base 14 + BitVec.ofNat 64 i) = some (T.ctrl (0 + i))
      rw [hb14, e46, Nat.zero_add]
      have hlt : i < T.mask + 16 := by omega
      exact F.tab.bytes i hlt
    have hSc : CountScan x st'.data 0 0 0 := by
      refine DScan.start (Nat.pos_of_ne_zero h0) ((hm.regs _ _ r14).trans hitE) ?_ ((hm.regs _ _ r15).trans e54) ?_
      · have h := notGrp_low16 F.tab.shape (G := 0) (Nat.zero_le _) hgrp
        show (st'.data.regs.get64 .rbp).toNat % 2 ^ 16 = _
        rw [hm.regs _ _ rbp]
        exact h
      · show st'.data.regs.get64 .r12 = _
        rw [hm.regs _ _ r12]
        show BinOp.apply .add .W64 (g 54) (BitVec.ofNat 64 16) = _
        rw [e54, ProverX64V3Clmul.Trace.add_apply]
    exact cscan_walk hp hL hK htb0 hgrow hR (fun q' g' st2 k1 k2 ↦
        kE x q' g' st2 rfl rfl rfl rfl rfl rfl rfl rfl rfl k1 k2) x.items.length 0 0 0 _ _ st'
      (by omega) (hSt.join hL hrs hm (writes_nil m1) hpc wCounts0_edges.2 wCounts0_cov.2) hSc
      fun y hy ↦ absurd hy (by simp)

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
