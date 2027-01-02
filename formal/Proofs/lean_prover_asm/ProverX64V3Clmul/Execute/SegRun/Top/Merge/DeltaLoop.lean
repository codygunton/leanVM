module

public import ProverX64V3Clmul.Execute.SegRun.Top.Fences
public import ProverAsm.Runtime.LibcWitness.Pool
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.DeltaBucket

/-!
# `merge`'s deltas in `segments::run` (x86-64): the write, and the whole scan

- `dsub_step` (`2717`): memory's count below the one the segment found is the failure (`cFailA`,
  `¬ DeltaOk`); else the bucket's `delta` is written (`cDeltaNext`);
- `dnext_step` (`2722`): the last bucket, the scan is over (`cEnsure`); else the head;
- `delta_walk`: from `cDelta0` to `cEnsure` or `cFailA`, by induction on the full buckets left.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open ProverX64V3Clmul.Execute.SegmentsRun (code)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState Mem Cell)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg Over memCell inRange)

open ProverX64V3Clmul.Hints (GPowHdr)

open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (load_of eq64)

open ProverX64V3Clmul.Execute.WalkMem (MemHdrs)

public section

/-- **`cmp`, `sub` at 32 bits**: the difference of two counts, the second not the larger. -/
theorem sub32_ofNat {a b : Nat} (ha : a < 2 ^ 32) (hba : b ≤ a) :
    (BinOp.apply .sub .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)).toNat = a - b := by
  simp only [BinOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_sub,
    BitVec.toNat_ofNat]
  omega

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {tb : Option GPowHdr}
  {lines : Nat → BitVec 64 × Nat} {it : BitVec 64} {g : Nat → BitVec 64} {st : MachineState}

section

variable {m1 : MachineData} {ctrl : BitVec 64} {T : ProverAsm.Model.Segments.RawTable Over}
  {mm : Mem GPow} {hd : MemHdrs} {held : Nat × Nat} {G j0 v i : Nat}

/-- Memory's counts are 32-bit words. -/
theorem DeltaF.count_lt {d : DataMem} {o : BitVec 64}
    (F : DeltaF c p n j yp bl own d o ctrl T mm hd held) (k : Nat) :
    (memCell mm k).count < 2 ^ 32 := by
  by_cases h : k < mm.used
  · rw [memCell_lt h]
    exact wordAt4_lt (F.pages.cell k (Nat.lt_of_lt_of_le h F.usedLe)).count
  · rw [memCell_ge (Nat.not_lt.mp h)]
    exact Nat.two_pow_pos 32

/-- **The write** (`2717` to `2722`): the count below `init` is the failure (`kF`), else `delta` is
written (`kN`). -/
theorem dsub_step [ObPin] (hp : PlacedBut 3626 code c.k) (hL : Layout c) (hg : BaseG c it g)
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cDeltaSub
      (DeltaAt c s t yp p n j es' bl own tb lines m1 ctrl T mm hd held (passed T v)
        (DSubQ T mm held ctrl G j0 v i)) g st c.rel) {R : MachineState → Prop}
    (kF : ∀ (g' : Nat → BitVec 64) (st' : MachineState),
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cFailA
        (DeltaAt c s t yp p n j es' bl own tb lines m1 ctrl T mm hd held (passed T v)
          fun _ _ ↦ ¬ DeltaOk c p n j yp) g' st' c.rel → Eventually (step1 Host.exe) R st')
    (kN : ∀ (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cDeltaNext
        (DeltaAt c s t yp p n j es' bl own tb lines m1 ctrl T mm hd held (passed T (v + 1))
          (DNextQ T mm held ctrl G j0 v i)) g' st' c.rel → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hD := hA.p
  have F := hD.facts
  obtain ⟨hSc, B, hin, h89⟩ := id hD.cut
  obtain ⟨hget, hi, hf, -⟩ := B.facts hSc
  obtain ⟨-, -, -, h176, _, _, hH, -⟩ := id hD.start
  have h0 := F.tab.mask_ne hSc.lt
  have hrs : cDeltaSub.rs = Serial.baseRs ++ [outR, (46, 48)] := rfl
  have hreg14 : (cDeltaSub.regions g)[14]? = some (g 46, 48) := by rw [regions_of hg hrs]; rfl
  have hb14 : (cDeltaSub.envAt c.k g st.data).base 14 = g 46 := Env.base_eq (n := 48) hreg14
  have e46 : g 46 = bucketAt ctrl i := B.win
  have hiw := (hD.entry hi hf).2
  have hi32 := wordAt4_lt hiw
  have hini : (Sym.load 14 40 4).eval (cDeltaSub.envAt c.k g st.data) =
      BitVec.ofNat 64 (T.val i).init := load_of hb14 (by rw [e46]; exact hiw)
  have hc32 := F.count_lt (T.key i)
  have hcd : ∀ {b : Bool}, (SBool.cmp .ult .W32 (.var 89) (.load 14 40 4)).eval
      (cDeltaSub.envAt c.k g st.data) = b →
      ((memCell mm (T.key i)).count < (T.val i).init ↔ b = true) := fun h ↦
    cond_hi hini (k := .var 89) h89 hi32 hc32 h
  refine At2.walkB hp hA wDeltaSub ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- below: the check fails
    exact kF _ st' (delta_next (B := cFailA) (Q' := fun _ _ ↦ ¬ DeltaOk c p n j yp) hL hg hA hm
      wDeltaSub_mem (rest := []) (al := []) (bd := []) rfl rfl rfl hpc (σ := [])
      (fun q hq ↦ absurd hq List.not_mem_nil) wDeltaSub_edges.1 wDeltaSub_cov.1 rfl rfl
      (fresh_none rfl) (fun q hq ↦ absurd hq List.not_mem_nil)
      (fun q hq ↦ absurd hq List.not_mem_nil) (F.bad i hi hf hin ((hcd hc.1).mpr rfl)))
  · -- the write
    have hle : (T.val i).init ≤ (memCell mm (T.key i)).count :=
      Nat.not_lt.mp fun h ↦ absurd ((hcd hc.1).mp h) (by decide)
    have hW := hD.winBucket hL h0 hi
    have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
    have hs := hm.sameOutside_within hA.wf wDeltaSub_within
    have hs' : ∀ q, ¬ InRange (bucketAt ctrl i + 44#64) 4 q →
        st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ hs q fun ⟨x, hx, b, sz, hr, h1, h2⟩ ↦ by
      obtain rfl := List.mem_singleton.mp hx
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hreg14.symm.trans hr))
      refine hq ?_
      have hnw : NoWrap (g 46) 48 := by rw [B.win]; exact hW.ok.noWrap
      have hnw' : (g 46).toNat + 48 ≤ 2 ^ 64 := hnw
      rw [← e46]
      have e : (g 46 + 44#64).toNat = (g 46).toNat + 44 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rw [Sym.inRange_iff (by omega), e]
      exact ⟨h1, by omega⟩
    have hw : WordAt st'.data.dmem (bucketAt ctrl i + 44#64) 4
        ((memCell mm (T.key i)).count - (T.val i).init) := by
      have e : ((Sym.bin .sub .W32 (.var 89) (.load 14 40 4)).eval
          (cDeltaSub.envAt c.k g st.data)).toNat =
          (memCell mm (T.key i)).count - (T.val i).init := by
        show (BinOp.apply .sub .W32 (g 89) ((Sym.load 14 40 4).eval
          (cDeltaSub.envAt c.k g st.data))).toNat = _
        rw [h89, hini, sub32_ofNat hc32 hle]
      rw [← e46]
      exact ProverAsm.Runtime.LibcWitness.wordAt_of_write hm
        (show (cDeltaSub.envAt c.k g st.data).regions[14]? = _ from hreg14) (o := 44) (n := 4)
        (by decide) wDeltaSub_store (by
          rw [e]
          exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _)
            (hc32.trans_eq (by norm_num))))
    have hwr : DeltaWr m1.dmem st'.data.dmem ctrl T (deltaD mm held (passed T (v + 1))) := by
      rw [passed_succ hget]
      exact hD.wr.write (hH.tab_noWrap F h0) hi hf hin
        (fun i' hi' hf' he ↦ F.uniq i' hi' i hi hf' hf he) hk hs' hw
    have hD' : DeltaAt c s t yp p n j es' bl own tb lines m1 ctrl T mm hd held (passed T (v + 1))
        (DNextQ T mm held ctrl G j0 v i) g st'.data :=
      ⟨hD.start, hD.word, F, hm.df.trans hD.df, hwr, hSc, B, fun _ ↦ hle⟩
    have h := win_next_of (B := cDeltaNext)
      (P' := DeltaAt c s t yp p n j es' bl own tb lines m1 ctrl T mm hd held (passed T (v + 1))
        (DNextQ T mm held ctrl G j0 v i)) hL hg hA hm (rest := []) (al := []) (bd := []) rfl rfl rfl
      hpc (σ := []) (fun q hq ↦ absurd hq List.not_mem_nil) wDeltaSub_edges.2 (fun a ha ↦ ?_)
      (by rw [gOf_nil]; exact hD'.frame (o := 176) h176 (by decide)) (fresh_none rfl)
      (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil)
      (by rw [gOf_nil]; exact hD')
    · rw [gOf_nil] at h
      exact kN g st' hg h
    · -- the bucket is outer memory of the next cut
      obtain ⟨q, hq, b, sz, hr, h1, h2⟩ := ha
      rw [← List.append_assoc] at hq
      rcases List.mem_append.mp hq with hq | hq
      · exact (covered_cov (H := fun _ ↦ False) (H' := fun _ ↦ False) (fun _ _ ↦ rfl)
          wDeltaSub_cov.2 (fun _ h ↦ h) a (.inl ⟨q, hq, b, sz, hr, h1, h2⟩)).elim .inl
          fun h ↦ False.elim h
      · obtain rfl := List.mem_singleton.mp hq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hreg14.symm.trans hr))
        have hnw : (g 46).toNat + 48 ≤ 2 ^ 64 := by rw [B.win]; exact hW.ok.noWrap
        have h1' : (g 46).toNat + 0 ≤ a.toNat := h1
        have h2' : a.toNat < (g 46).toNat + 48 := h2
        have e : a = g 46 + BitVec.ofNat 64 (a.toNat - (g 46).toNat) := by
          apply BitVec.eq_of_toNat_eq
          have := a.isLt
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]
          omega
        rw [e, B.win]
        exact .inr (hW.ok.out _ (by rw [← B.win]; omega))

/-- **The next item** (`2722`): the last bucket is done (`kE`), or the head after one more (`kT`). -/
theorem dnext_step [ObPin] (hp : PlacedBut 3626 code c.k) (hL : Layout c) (hg : BaseG c it g)
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cDeltaNext
      (DeltaAt c s t yp p n j es' bl own tb lines m1 ctrl T mm hd held (passed T (v + 1))
        (DNextQ T mm held ctrl G j0 v i)) g st c.rel) {R : MachineState → Prop}
    (kE : ∀ (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cEnsure
        (DeltaAt c s t yp p n j es' bl own tb lines m1 ctrl T mm hd held
          (passed T (oview T).fullList.length) (DEndQ T mm held)) g' st' c.rel →
      Eventually (step1 Host.exe) R st')
    (kT : ∀ (j1 : Nat) (g' : Nat → BitVec 64) (st' : MachineState),
      v + 1 < (oview T).fullList.length → BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cDeltaTest
        (DeltaAt c s t yp p n j es' bl own tb lines m1 ctrl T mm hd held (passed T (v + 1))
          (DTestQ T mm held ctrl G j1 (v + 1))) g' st' c.rel → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hD := hA.p
  have F := hD.facts
  obtain ⟨hSc, B, hok⟩ := id hD.cut
  have hlen : (oview T).fullList.length < 2 ^ 64 := wordAt8_lt F.tab.itemsW
  have hlt := hSc.lt
  have h80 : BinOp.apply .sub .W64 (g 80) (BitVec.ofNat 64 1) =
      BitVec.ofNat 64 ((oview T).fullList.length - (v + 1)) := by
    rw [sub_apply64, hSc.items, show (oview T).fullList.length - v =
      (oview T).fullList.length - (v + 1) + 1 by omega, BitVec.ofNat_add, BitVec.add_sub_cancel]
  have hcd : ∀ {b : Bool}, (SBool.cmp .eq .W64 (.bin .sub .W64 (.var 80) (.lit 1)) (.lit 0)).eval
      (cDeltaNext.envAt c.k g st.data) = b →
      ((oview T).fullList.length - (v + 1) = 0 ↔ b = true) := fun h ↦ by
    subst h
    show _ ↔ CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (g 80) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 0) = true
    rw [h80, eq64 (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hlen) (by norm_num), decide_eq_true_iff]
  refine At2.walkB hp hA wDeltaNext ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the last bucket
    have hl := (hcd hc.1).mpr rfl
    have e : (oview T).fullList.length = v + 1 := by omega
    have h := delta_next (B := cEnsure) (Q' := DEndQ T mm held) hL hg hA hm wDeltaNext_mem
      (rest := []) (al := []) (bd := []) rfl rfl rfl hpc (σ := [])
      (fun q hq ↦ absurd hq List.not_mem_nil) wDeltaNext_edges.1 wDeltaNext_cov.1 rfl rfl
      (fresh_none rfl) (fun q hq ↦ absurd hq List.not_mem_nil)
      (fun q hq ↦ absurd hq List.not_mem_nil) (hSc.all B hok (Nat.le_of_eq e))
    exact kE _ st' (hg.of_gOf (σ := []) (env := cDeltaNext.envAt c.k g st.data)
      (fun q hq ↦ absurd hq List.not_mem_nil) fun _ ↦ rfl) (by rw [e]; exact h)
  · -- one more
    have hl : ¬ (oview T).fullList.length - (v + 1) = 0 := fun h ↦
      absurd ((hcd hc.1).mp h) (by decide)
    have hmore : v + 1 < (oview T).fullList.length := by omega
    exact kT _ _ st' hmore (hg.of_gOf (σ := wDeltaNext_σ0) (env := cDeltaNext.envAt c.k g st.data)
      (by decide) fun _ ↦ rfl) (delta_next (B := cDeltaTest)
      (Q' := DTestQ T mm held ctrl G (tz (g 81) + 1) (v + 1)) hL hg hA hm wDeltaNext_mem (rest := [])
      (al := []) (bd := []) rfl rfl rfl hpc (by decide) wDeltaNext_edges.2 wDeltaNext_cov.2 rfl rfl
      (fresh_none rfl) (fun q hq ↦ absurd hq List.not_mem_nil)
      (fun q hq ↦ absurd hq List.not_mem_nil)
      (hSc.pass B hok hmore (sub_apply64 _ _) rfl rfl rfl))

/-- **The scan from its head**: by induction on the full buckets left. -/
theorem dscan_walk [ObPin] (hp : PlacedBut 3626 code c.k) (hL : Layout c) (hKR : KitRoOff c)
    {R : MachineState → Prop}
    (kF : ∀ (K : List Nat) (g' : Nat → BitVec 64) (st' : MachineState),
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cFailA
        (DeltaAt c s t yp p n j es' bl own tb lines m1 ctrl T mm hd held K
          fun _ _ ↦ ¬ DeltaOk c p n j yp) g' st' c.rel → Eventually (step1 Host.exe) R st')
    (kE : ∀ (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cEnsure
        (DeltaAt c s t yp p n j es' bl own tb lines m1 ctrl T mm hd held
          (passed T (oview T).fullList.length) (DEndQ T mm held)) g' st' c.rel →
      Eventually (step1 Host.exe) R st') :
    ∀ (N v G j0 : Nat) (g : Nat → BitVec 64) (st : MachineState),
      (oview T).fullList.length ≤ v + N → BaseG c it g →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cDeltaTest
        (DeltaAt c s t yp p n j es' bl own tb lines m1 ctrl T mm hd held (passed T v)
          (DTestQ T mm held ctrl G j0 v)) g st c.rel → Eventually (step1 Host.exe) R st := by
  intro N
  induction N with
  | zero =>
    intro v G j0 g st hN hg hA
    have h : v < (oview T).fullList.length := (show DScan T mm held ctrl g G j0 v from hA.p.cut).lt
    omega
  | succ N ih =>
    intro v G j0 g st hN hg hA
    have kN : ∀ (G i j0 : Nat) (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
        At2 c.k c.m0 Serial.frameSize (Out c) NoH cDeltaNext
          (DeltaAt c s t yp p n j es' bl own tb lines m1 ctrl T mm hd held (passed T (v + 1))
            (DNextQ T mm held ctrl G j0 v i)) g' st' c.rel → Eventually (step1 Host.exe) R st' :=
      fun G i j0 g' st' hg' h ↦ dnext_step hp hL hg' h kE fun j1 g2 st2 _ hg2 h2 ↦
        ih (v + 1) G j1 g2 st2 (by omega) hg2 h2
    have kS : ∀ (G i j0 : Nat) (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
        At2 c.k c.m0 Serial.frameSize (Out c) NoH cDeltaSub
          (DeltaAt c s t yp p n j es' bl own tb lines m1 ctrl T mm hd held (passed T v)
            (DSubQ T mm held ctrl G j0 v i)) g' st' c.rel → Eventually (step1 Host.exe) R st' :=
      fun G i j0 g' st' hg' h ↦ dsub_step hp hL hg' h (kF _) (kN G i j0)
    have kB : ∀ (G i j0 : Nat) (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
        At2 c.k c.m0 Serial.frameSize (Out c) NoH cDeltaBucket
          (DeltaAt c s t yp p n j es' bl own tb lines m1 ctrl T mm hd held (passed T v)
            (DBucketQ T mm held ctrl G j0 v i)) g' st' c.rel → Eventually (step1 Host.exe) R st' :=
      fun G i j0 g' st' hg' h ↦ dbucket_step hp hL hg' h (kN G i j0) (kS G i j0)
        fun g2 st2 hg2 h2 ↦ dpage_step hp hL hg2 h2 fun g3 st3 hg3 h3 ↦
          dcell_step hp hL hg3 h3 (kS G i j0)
    exact test_step hp hL hKR hg hA (fun i g' st' hg' h ↦ kB G i j0 g' st' hg' h)
      fun g' st' hg' h ↦ dgroups_walk hp hL hKR kB (T.mask + 1) G j0 g' st' (by omega) hg' h

end

/-- **The delta scan** (`2698` to `2758` or `4339`): a cell whose count in memory is below the one the
segment found is the failure (`kF`); else every delta is written and `ensure` is next (`kE`). -/
theorem delta_walk [ObPin] (hp : PlacedBut 3626 code c.k) (hL : Layout c) (hKR : KitRoOff c) (hg : BaseG c it g)
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cDelta0
      (DeltaP c s t yp p n j es' bl own tb lines) g st c.rel) {R : MachineState → Prop}
    (kF : ∀ (m1 : MachineData) (ctrl : BitVec 64) (T : ProverAsm.Model.Segments.RawTable Over)
      (mm : Mem GPow) (hd : MemHdrs) (held : Nat × Nat) (K : List Nat) (g' : Nat → BitVec 64)
      (st' : MachineState), At2 c.k c.m0 Serial.frameSize (Out c) NoH cFailA
        (DeltaAt c s t yp p n j es' bl own tb lines m1 ctrl T mm hd held K
          fun _ _ ↦ ¬ DeltaOk c p n j yp) g' st' c.rel → Eventually (step1 Host.exe) R st')
    (kE : ∀ (m1 : MachineData) (ctrl : BitVec 64) (T : ProverAsm.Model.Segments.RawTable Over)
      (mm : Mem GPow) (hd : MemHdrs) (held : Nat × Nat) (g' : Nat → BitVec 64)
      (st' : MachineState), BaseG c it g' → At2 c.k c.m0 Serial.frameSize (Out c) NoH cEnsure
        (DeltaAt c s t yp p n j es' bl own tb lines m1 ctrl T mm hd held
          (passed T (oview T).fullList.length) (DEndQ T mm held)) g' st' c.rel →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  delta0_step hp hL hg hA kE fun m1 ctrl T mm hd held g' st' hg' h ↦
    dscan_walk hp hL hKR (kF m1 ctrl T mm hd held)
      (kE m1 ctrl T mm hd held) (oview T).fullList.length 0 0 0 g' st' (by omega) hg' h

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
