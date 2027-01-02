module

public import ProverX64V3Clmul.Execute.SegRun.Top.Fences
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeldArg
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeldOver

/-!
# `merge`'s check of the next segment's first frame in `segments::run` (x86-64): the scan

The loop over `held`'s cells (`cHeldLoop`): the two probes, the comparison (`cmp_step`), and the end
(`cEndScan`, `EndP`): the cell it stopped at, `held`'s end reached exactly when the check passed.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open ProverX64V3Clmul.Execute.SegmentsRun (code)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState Cell)

open ProverAsm.Model.Hints (GPow)

open ProverX64V3Clmul.Hints (GPowHdr)

open ProverAsm.Model.Segments (foldHash Prediction Arg SegOut RunSegs mergeAll segMachine
  segmentCount predArgs cellRange)

open ProverAsm.Model.Segments.RawTable (foldHash_lt)

open ProverX64V3Clmul.Execute.SegRun (CellAt)

open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (load_of eq64)

open ProverX64V3Clmul.Execute.SegWalk.GLog (BitInv HasEmpty bitInv_start)

open ProverX64V3Clmul.Execute.WalkMem.Spread (grpL zeroOf eval_zeroOf)

open ProverX64V3Clmul.Pool.Fixups (byteV movmsk_cmpeq_lt toNat_ofNat_toNat)

@[expose] public section

/-- **How the scan ended**: at cell `k` (ghost `90`), `held`'s end `hi` in the frame's word `36`; the
end reached and the check passed, or not reached and failed. -/
def StopQ [Host] (c : Ctx) (yp : WalkState GPow) (p : Prediction Arg) (n j : Nat)
    (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  ∃ k hi : Nat, g 90 = BitVec.ofNat 64 k ∧ k < 2 ^ 32 ∧ WordAt d (c.R + 36#64) 4 hi ∧
    (hi ≤ k ∧ HeldOk c p n j yp ∨ k < hi ∧ ¬ HeldOk c p n j yp)

/-- At `cEndScan`. -/
def EndP [ObPin] [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n j : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (tb : Option GPowHdr)
    (lines : Nat → BitVec 64 × Nat) : (Nat → BitVec 64) → MachineData → Prop := fun g m ↦
  MapP c s t yp p n j es' bl own tb lines g m ∧ StopQ c yp p n j g m.dmem

end

public section

/-- The larger of two `u32`s, as the code computes it. -/
theorem eval_max [Host] {E : Env} {a b : Sym} {lo hi : Nat}
    (ha : a.eval E = BitVec.ofNat 64 hi) (hb : b.eval E = BitVec.ofNat 64 lo) (h1 : lo < 2 ^ 32)
    (h2 : hi < 2 ^ 32) :
    (Sym.ite (.and (.not (.cmp .ult .W32 a b)) (.not (.cmp .eq .W32 a b))) a b).eval E =
      BitVec.ofNat 64 (max lo hi) := by
  have hl : ∀ {v : Nat}, v < 2 ^ 32 → low .W32 (BitVec.ofNat 64 v) = BitVec.ofNat 32 v := fun hv ↦
      by
    apply BitVec.eq_of_toNat_eq
    simp only [toNat_low, BitVec.toNat_ofNat, Width.bits]
    omega
  simp only [Sym.eval, SBool.eval, ha, hb]
  rw [ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get.ult32 (hl h2) (hl h1) h2 h1, eq32_apply h2 h1]
  rcases Nat.lt_trichotomy lo hi with h | h | h
  · have e1 : ¬ hi < lo := by omega
    have e2 : ¬ hi = lo := by omega
    simp [e1, e2, Nat.max_eq_right (Nat.le_of_lt h)]
  · subst h
    simp
  · simp [h, Nat.max_eq_left (Nat.le_of_lt h)]

variable [Host]

namespace HX

variable {x : HX} {k : Nat} {g : Nat → BitVec 64} {st : MachineState} {R : MachineState → Prop}

/-- At `cEndScan`: the cell the scan stopped at. -/
@[expose] def EndQ (x : HX) : (Nat → BitVec 64) → MachineData → Prop := fun g _ ↦
  ∃ k, g 90 = BitVec.ofNat 64 k ∧ k < 2 ^ 32 ∧ (x.hi ≤ k ∧ HeldOk x.c x.p x.n x.j x.yp ∨
    k < x.hi ∧ ¬ HeldOk x.c x.p x.n x.j x.yp)

/-- **The comparison**: the next cell (`kL`) or the scan's end at a difference (`kE`). -/
theorem cmp_step [ObPin] (hp : PlacedBut 3626 code x.c.k) (hL : Layout x.c) (HE : x.E)
    (hA : x.At cCmpCells (x.CmpQ k) g st) (kE : x.Co cEndScan x.EndQ R)
    (kL : x.Co cHeldLoop (fun g _ ↦ x.Lp (k + 1) g) R) : Eventually (step1 Host.exe) R st := by
  obtain ⟨-, -, -, -, -, -, -, -, hI, h1, h2⟩ := id hA.2.p
  have hfin := HE.fin_lt
  have hk1 : k + 1 < 2 ^ 32 := Nat.lt_of_le_of_lt hI.2 hfin
  have fail : ∀ {S : SState} {st' : MachineState},
      Match (cCmpCells.envAt x.c.k g st.data) S st'.data → S.mem = [] →
      st'.pc = Host.addrOf (x.c.k + cEndScan.i) →
      edgeOk2 [] cCmpCells cEndScan 14 S Serial.writable = true → x.ov k ≠ x.ar k →
      Eventually (step1 Host.exe) R st' := fun {S st'} hm hmem hpc hok hne ↦ by
    have hhi : k < x.hi := by
      have h3 := hI.2
      have h4 := hI.1.2.2.1
      unfold HX.fin at h3
      rcases Nat.lt_or_ge k x.hi with h | h
      · exact h
      · exact absurd h3 (Nat.not_lt.mpr (Nat.max_le.mpr ⟨h4, h⟩))
    refine kE _ st' (HX.next (B := cEndScan) hL hA hm hmem (rest := []) (ro := []) (al := []) rfl
        rfl
      rfl rfl (by decide) (by decide) hpc (σ := []) (fun q hq ↦ absurd hq List.not_mem_nil) hok
          wCmpCells_cov.1
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun q hq ↦ absurd hq List.not_mem_nil)
      (fun q hq ↦ absurd hq List.not_mem_nil)
      ⟨k, hI.1.1, Nat.lt_trans (Nat.lt_succ_self k) hk1, .inr ⟨hhi, fun h ↦ hne ?_⟩⟩)
    obtain ⟨s', gs, hrs, hgj, hl⟩ := HE.run
    exact h s' gs x.G hrs hgj hl k (List.mem_range'_1.mpr ⟨hI.1.2.2.1, by
      show k < x.lo + (x.hi - x.lo)
      have := hI.1.2.2.1
      omega⟩)
  refine At2.walkB hp hA.2 wCmpCells
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the counts differ
    exact fail hm wCmpCells_mem.1 hpc wCmpCells_edges.1 fun e ↦ absurd ((cond_ne32 hc.1).mp
      (congrArg (fun y : BitVec 64 ↦ y.toNat % 2 ^ 32) (h1.congr h2 e).2.2.2)) (by decide)
  · -- the first lanes differ
    exact fail hm wCmpCells_mem.2.1 hpc wCmpCells_edges.2.1 fun e ↦
      absurd ((cond_ne64 hc.1).mp (h1.congr h2 e).1) (by decide)
  · -- the second lanes differ
    exact fail hm wCmpCells_mem.2.2.1 hpc wCmpCells_edges.2.2.1 fun e ↦
      absurd ((cond_ne64 hc.1).mp (h1.congr h2 e).2.1) (by decide)
  · -- the third lanes differ
    exact fail hm wCmpCells_mem.2.2.2.1 hpc wCmpCells_edges.2.2.2.1 fun e ↦
      absurd ((cond_ne64 hc.1).mp (h1.congr h2 e).2.2.1) (by decide)
  · -- equal: the next cell
    have heq : x.ov k = x.ar k := h1.ext h2 ((cond_ne64 hc.2.2.2.1).mpr rfl)
      ((cond_ne64 hc.2.2.1).mpr rfl) ((cond_ne64 hc.2.1).mpr rfl) ((cond_ne32 hc.2.2.2.2.1).mpr rfl)
      ((cond_state (E := cCmpCells.envAt x.c.k g st.data) (a := .var 104)
        (k := .var 114) h1.s h2.s hc.1).mpr rfl)
    have e90 : gOf [(90, .un .trunc .W32 (.bin .add .W64 (.var 90) (.lit 1)))]
        (cCmpCells.envAt x.c.k g st.data) 90 = BitVec.ofNat 64 (k + 1) := by
      show UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (g 90) (BitVec.ofNat 64 1)) = _
      rw [hI.1.1, ProverX64V3Clmul.Trace.add_apply, ← BitVec.ofNat_add, trunc32_apply hk1]
    exact kL _ st' (HX.next (B := cHeldLoop) hL hA hm wCmpCells_mem.2.2.2.2 (rest := []) (ro := [])
        (al := []) rfl rfl rfl
      rfl (by decide) (by decide) hpc
      (σ := [(90, .un .trunc .W32 (.bin .add .W64 (.var 90) (.lit 1)))]) (by decide)
      wCmpCells_edges.2.2.2.2.1 wCmpCells_cov.2.2.2.2.1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil)
      ⟨e90, hI.1.2.1, Nat.le_succ_of_le hI.1.2.2.1, hI.2, fun i h3 h4 ↦
        (Nat.lt_succ_iff_lt_or_eq.mp h4).elim (hI.1.2.2.2.2 i h3) fun e ↦ e ▸ heq⟩)
  · -- the states differ
    exact fail hm wCmpCells_mem.2.2.2.2 hpc wCmpCells_edges.2.2.2.2.2 fun e ↦
      absurd ((cond_state (E := cCmpCells.envAt x.c.k g st.data) (a := .var 104)
        (k := .var 114) h1.s h2.s hc.1).mp
        (congrArg Cell.state e)) (by decide)

/-- **The loop's head**: the end (`kE`), or cell `k`: the overlay's probe (`kO`), the arguments' if
the overlay is empty (`kA`), the comparison if both are (`kC`). -/
theorem loop_step [ObPin] (hp : PlacedBut 3626 code x.c.k) (hL : Layout x.c) (HE : x.E)
    (hA : x.At cHeldLoop (fun g _ ↦ x.Lp k g) g st) (kE : x.Co cEndScan x.EndQ R)
    (kO : ∀ n, x.Co cOvProbe0
      (x.Ov0Q k (x.OT.mask + 1) n (foldHash k &&& x.OT.mask) 0) R)
    (kA : ∀ n, x.Co cArgProbe0 (x.Ar0Q k (x.T.mask + 1) n (foldHash k &&& x.T.mask) 0) R)
    (kC : x.Co cCmpCells (x.CmpQ k) R) : Eventually (step1 Host.exe) R st := by
  obtain ⟨-, hd, e45, -, -, -, -, -, hI⟩ := id hA.2.p
  have hfin := HE.fin_lt
  have hk32 : k < 2 ^ 32 := Nat.lt_of_le_of_lt hI.2.2.2.1 hfin
  have hb13 : (cHeldLoop.envAt x.c.k g st.data).base 13 = g 45 :=
    Env.base_eq (n := 584) (show (cHeldLoop.regions g)[13]? = _ from rfl)
  set E := cHeldLoop.envAt x.c.k g st.data
  have hw : WordAt st.data.dmem (g 45 + BitVec.ofNat 64 432) 8 x.OT.fullList.length := by
    rw [hd, e45]
    exact HE.overW
  have hlen : (SBool.cmp .eq .W64 (.load 13 432 8) (.lit 0)).eval E =
      decide (x.OT.fullList.length = 0) := by
    show CmpOp.apply .eq .W64 ((Sym.load 13 432 8).eval E) (BitVec.ofNat 64 0) = _
    rw [load_of (env := E) hb13 hw, eq64 (wordAt8_lt hw) (by norm_num)]
  have hend : (SBool.cmp .eq .W32 (.var 90) (.var 91)).eval E = decide (k = x.fin) := by
    show CmpOp.apply .eq .W32 (g 90) (g 91) = _
    rw [hI.1, hI.2.1, eq32_apply hk32 hfin]
  have hin : (SBool.cmp .eq .W32 (.var 90) (.var 91)).eval E = false → x.In k g := fun h ↦ by
    rw [hend, decide_eq_false_iff_not] at h
    exact ⟨hI, Nat.lt_of_le_of_ne hI.2.2.2.1 h⟩
  have hkey : (Sym.un .trunc .W32 (.var 90)).eval E = BitVec.ofNat 64 k := by
    show UnOp.apply .trunc .W32 (g 90) = _
    rw [hI.1, trunc32_apply hk32]
  have e90 : (Sym.un .trunc .W32 (.var 90)).eval E = g 90 := hkey.trans hI.1.symm
  have empty : (SBool.cmp .eq .W64 (.load 13 432 8) (.lit 0)).eval E = true →
      x.ov k = Cell.unwritten := fun h ↦ by
    rw [hlen, decide_eq_true_eq] at h
    rw [HX.ov, HE.overE h k]
    rfl
  refine At2.walkB hp hA.2 wHeldLoop ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the end: every cell equal
    have h1 : (SBool.cmp .eq .W32 (.var 90) (.var 91)).eval E = true := hc.1
    rw [hend, decide_eq_true_eq] at h1
    have e : gOf [(90, .un .trunc .W32 (.var 91))] E 90 = BitVec.ofNat 64 k := by
      show UnOp.apply .trunc .W32 (g 91) = _
      rw [hI.2.1, trunc32_apply hfin, h1]
    refine kE _ st' (HX.next (B := cEndScan) hL hA hm wHeldLoop_mem.1 (rest := []) (ro := []) (al
        := []) rfl rfl
      rfl rfl (by decide) (by decide) hpc (σ := [(90, .un .trunc .W32 (.var 91))]) (by decide)
      wHeldLoop_edges.1 wHeldLoop_cov.1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil)
      ⟨k, e, hk32, .inl ⟨by rw [h1]; exact Nat.le_max_right _ _, ?_⟩⟩)
    obtain ⟨s', gs, hrs, hgj, -⟩ := HE.run
    refine heldOk_of_model hrs hgj fun i hi ↦ ?_
    obtain ⟨h3, h4⟩ := List.mem_range'_1.mp hi
    refine hI.2.2.2.2 i h3 ?_
    have h5 : i < x.hi := by
      show i < x.G.2.1.next.2
      omega
    rw [h1]
    exact Nat.lt_of_lt_of_le h5 (Nat.le_max_right _ _)
  · -- both maps empty
    have hv := empty hc.2.1
    have hv' : x.ar k = Cell.unwritten := by
      rw [HX.ar, HE.argE ((items_cond HE hA hc.1).mpr rfl) k]
      rfl
    refine kC _ st' (to_cmp hL hA hm wHeldLoop_mem.2.1 hpc (σ := wHeldLoop_σ1) (by decide)
        wHeldLoop_edges.2.1
      wHeldLoop_cov.2.1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      ⟨(hin hc.2.2.1).congr e90 rfl, ?_, ?_⟩)
    · rw [hv]
      exact CellVals.zero
    · rw [hv']
      exact CellVals.zero
  · -- the overlay empty: the arguments' probe
    obtain ⟨n, h⟩ := to_arg hL HE hA hm wHeldLoop_mem.2.2.1 hpc (σ := wHeldLoop_σ2) (by decide)
      wHeldLoop_edges.2.2.1 wHeldLoop_cov.2.2.1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (s := .un .trunc .W32 (.var 90)) hkey rfl rfl rfl ((hin hc.2.2.1).congr e90 rfl)
      (fun h ↦ absurd ((items_cond HE hA hc.1).mp h) (by decide))
      (by rw [empty hc.2.1]; exact CellVals.zero)
    exact kA n _ st' h
  · -- the overlay's probe
    have h1 : (SBool.cmp .eq .W64 (.load 13 432 8) (.lit 0)).eval E = false := hc.1
    rw [hlen, decide_eq_false_iff_not] at h1
    obtain ⟨n, hP⟩ := Pr.start HE.over.ends k
    refine kO n _ st' (HX.next (B := cOvProbe0) hL hA hm wHeldLoop_mem.2.2.2 (rest := []) (ro :=
        []) (al := []) rfl rfl
      rfl rfl (by decide) (by decide) hpc (σ := wHeldLoop_σ3) (by decide) wHeldLoop_edges.2.2.2
      wHeldLoop_cov.2.2.2 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun q hq ↦ absurd hq
          List.not_mem_nil)
      (fun q hq ↦ absurd hq List.not_mem_nil)
      ⟨⟨(hin hc.2.1).congr e90 rfl, HE.overNe h1,
        (hm.regs .rdx _ wHeldLoop_regs.1).trans hkey, hm.regs .r8 _ wHeldLoop_regs.2, hP, rfl,
        h2S_bytes (s := .un .trunc .W32 (.var 90)) hkey hk32⟩, ?_⟩)
    show ((foldS (.un .trunc .W32 (.var 90))).eval E).toNat &&& _ = _
    rw [eval_foldS hkey hk32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (foldHash_lt k)]

/-- **The scan** from its head, by induction on the cells left. -/
theorem loop_walk [ObPin] (hp : PlacedBut 3626 code x.c.k) (hL : Layout x.c) (HE : x.E)
    (kE : x.Co cEndScan x.EndQ R) :
    ∀ N k, x.fin - k < N → x.Co cHeldLoop (fun g _ ↦ x.Lp k g) R := by
  intro N
  induction N with
  | zero => exact fun _ h ↦ absurd h (Nat.not_lt_zero _)
  | succ N ih =>
    intro k hN g st hA
    have kC : x.Co cCmpCells (x.CmpQ k) R := fun g1 st1 h1 ↦ by
      obtain ⟨-, -, -, -, -, -, -, -, hI, -, -⟩ := id h1.2.p
      have := hI.2
      exact cmp_step hp hL HE h1 kE (ih (k + 1) (by omega))
    have kA : ∀ n, x.Co cArgProbe0 (x.Ar0Q k (x.T.mask + 1) n (foldHash k &&& x.T.mask) 0) R :=
      fun n ↦ ar_walk hp hL HE kC n _ _ _
    exact loop_step hp hL HE hA kE (fun n ↦ ov_walk hp hL HE kA kC n _ _ _) kA kC

end HX

/-- **A word of output `j` a template knows** (`outW`: region 13's word `o` is the ghost `v`). -/
theorem out_word {c : Ctx} {it : BitVec 64} {g : Nat → BitVec 64} (hg : BaseG c it g) {C : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {st : MachineState}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH C P g st c.rel) {rest : List (Nat × Nat)}
    (hrs : C.rs = Serial.baseRs ++ outR :: rest) {o v : Nat}
    (hw : (⟨13, o, 8, .var v⟩ : Write) ∈ C.words) :
    WordAt st.data.dmem (g 45 + BitVec.ofNat 64 o) 8 (g v).toNat := wordAt_full8 fun i hi ↦ by
  have hb : (C.envAt c.k g st.data).base 13 = g 45 :=
    Env.base_eq (n := 584) (show (C.regions g)[13]? = _ by rw [regions_of hg hrs]; rfl)
  have k : st.data.dmem.get? ((C.envAt c.k g st.data).base 13 + BitVec.ofNat 64 (o + i)) =
      some (Sym.byteOf (g v) i) := sc_known hA hw (j := i) hi
  rwa [hb, BitVec.ofNat_add, ← BitVec.add_assoc] at k

variable {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {tb : Option GPowHdr}
  {lines : Nat → BitVec 64 × Nat} {it : BitVec 64} {g : Nat → BitVec 64} {st : MachineState}

/-- **The scan of `held`'s cells** (`2543` to `2683`), output `j` not the last. -/
theorem held_scan [ObPin] (hp : PlacedBut 3626 code c.k) (hL : Layout c) (hg : BaseG c it g)
    (hne : j + 1 ≠ segmentCount n c.threads)
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cArgsRet
      (MapP c s t yp p n j es' bl own tb lines) g st c.rel) {R : MachineState → Prop}
    (kE : ∀ (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cEndScan (EndP c s t yp p n j es' bl own tb lines)
        g' st' c.rel → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨oc, OT, T, G, HE, e68, e69, hoc, hom⟩ := MapP.env hL hA.p hne it
  let x : HX := ⟨c, s, t, yp, p, n, j, es', bl, own, tb, lines, it, st.data.dmem, g 45, oc, OT, g
      67,
    T, G⟩
  have HE : x.E := HE
  have w54 := out_word hg hA (rest := []) rfl (o := 408) (v := 54) (by decide)
  have w55 := out_word hg hA (rest := []) rfl (o := 416) (v := 55) (by decide)
  have e54 : g 54 = oc := BitVec.eq_of_toNat_eq (w54.2.symm.trans hoc.2)
  have e55 : g 55 = BitVec.ofNat 64 OT.mask := by
    rw [← ProverX64V3Clmul.Trace.ofNat_toNat' (g 55), ← w55.2]
    exact congrArg _ hom.2
  have hX : x.At cArgsRet (fun _ _ ↦ True) g st :=
    ⟨hg, { hA with p := ⟨hA.p, rfl, rfl, e54, e55, rfl, e68, e69, trivial⟩ }⟩
  have hb0 : (cArgsRet.envAt c.k g st.data).base 0 = c.R - 8#64 :=
    Env.base_eq (n := 2456) (show (cArgsRet.regions g)[0]? = _ by
      rw [regions_of hg (rest := [outR]) rfl]
      rfl)
  have hlo : (Sym.load 0 168 4).eval (cArgsRet.envAt c.k g st.data) = BitVec.ofNat 64 x.lo :=
    load_of hb0 (by
      rw [show c.R - 8#64 + BitVec.ofNat 64 168 = c.R + BitVec.ofNat 64 160 from frame_add c 160]
      exact HE.loW)
  have hhi : (Sym.load 0 44 4).eval (cArgsRet.envAt c.k g st.data) = BitVec.ofNat 64 x.hi :=
    load_of hb0 (by
      rw [show c.R - 8#64 + BitVec.ofNat 64 44 = c.R + BitVec.ofNat 64 36 from frame_add c 36]
      exact HE.hiW)
  have kE' : x.Co cEndScan x.EndQ R := fun g' st' ⟨hg', h⟩ ↦ by
    obtain ⟨hM, hd, -, -, -, -, -, -, k, h1, h2, h3⟩ := id h.p
    refine kE g' st' hg' { h with p := ⟨hM, k, x.hi, h1, h2, ?_, h3⟩ }
    rw [hd]
    exact HE.hiW
  refine At2.walkB hp hA wArgsRet ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  exact HX.loop_walk (x := x) hp hL HE kE' _ x.lo (Nat.lt_succ_self _) _ st'
    (HX.next (B := cHeldLoop) hL hX hm wArgsRet_mem (rest := []) (ro := []) (al := []) rfl rfl rfl
        rfl
      (by decide) (by decide) hpc (σ := wArgsRet_σ0) (by decide) wArgsRet_edges wArgsRet_cov
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun q hq ↦ absurd hq List.not_mem_nil)
      (fun q hq ↦ absurd hq List.not_mem_nil)
      ⟨hlo, eval_max hhi hlo (wordAt4_lt HE.loW) (wordAt4_lt HE.hiW), Nat.le_refl _,
        Nat.le_max_left _ _, fun i h1 h2 ↦ absurd h1 (Nat.not_le.mpr h2)⟩)

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
