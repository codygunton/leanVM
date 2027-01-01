module

public import ProverX64V3Clmul.Execute.SegRun.Own.LoopA

/-!
# `Prediction::own` (x86-64): the second block's loops

- `allocB_step`: after the second `malloc`, a stop on a null pointer, else `B`'s vector loop (eight
  entries or more) or its scalar loop;
- `vecB_step`, `oneB_step`: the loops over `B`, then the result (`fin`, `fin_of_loop`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Own

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Execute.PredictionOwn (code)

public section

variable {A : Type} {c : Call A}

/-! ## The cuts' shapes -/

theorem vecB_rs : vecB.rs = baseRs ++ winRs 38 64 := rfl
theorem vecB_labels : vecB.labels = baseLabels := rfl
theorem oneB_rs : oneB.rs = baseRs ++ winRs 41 8 := rfl
theorem oneB_labels : oneB.labels = baseLabels := rfl
theorem fin_rs : fin.rs = baseRs ++ [] := rfl
theorem vecB_ro : vecB.ro = baseRo ++ [6, 7] := rfl
theorem oneB_ro : oneB.ro = baseRo ++ [6, 7] := rfl
theorem vecB_born : vecB.born = [8] := rfl
theorem oneB_born : oneB.born = [8] := rfl
theorem vecB_bounds : vecB.bounds = spillAligned := rfl
theorem oneB_bounds : oneB.bounds = spillAligned := rfl
theorem vecB_aliases : vecB.aliases =
    [(at8 24 (.var 36), 6, 0), (at8 23 (.var 36), 7, 0), (at8 35 (.var 36), 8, 0)] := rfl
theorem oneB_aliases : oneB.aliases =
    [(at8 24 (.var 37), 6, 0), (at8 23 (.var 37), 7, 0), (at8 35 (.var 37), 8, 0)] := rfl

variable [Host] {k : Nat}

/-- **`B`'s entries are done**: from a leaf of `B`'s loops, the result's cut `fin`, both blocks
live. -/
theorem fin_of_loop (he : Entry c) {A0 : Cut2} {w sz j : Nat}
    (hrs : A0.rs = baseRs ++ winRs w sz) (hlab : A0.labels = baseLabels)
    (hdirty : A0.dirty = [(0, 0, frameSize)]) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) (heap c j) A0 P g st c.fr.rel) (hbase : Base c g st.data)
    (hpos : 0 < c.nn) (ha0 : g 21 ≠ 0) (hb0 : g 35 ≠ 0) {σ' : RtState}
    (hrt : RtNow c σ' [(g 35, c.blk), (g 21, c.blk)] st.data) {o : Nat}
    (hw : WinAt c g w sz (g 35) o) {S : SState} (hm : Match (A0.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + fin.i))
    (hok : edgeOk2 [] A0 fin 6 S [(0, 0, frameSize), (8, 0, sz)] = true)
    (hcv : [(0, 0, frameSize)].all (covered [] [] A0 fin) = true) :
    At2 k c.m0 frameSize (Out c) (heap c 7) fin (Pf c) (gOf [] (A0.envAt k g st.data)) st' c.fr.rel := by
  have hbg : BaseG c g := BaseG.of hrs hlab hA
  have hq : (g 35, c.blk) ∈ [(g 35, c.blk), (g 21, c.blk)] := List.mem_cons_self ..
  have hrt1 : RtNow c σ' [(g 35, c.blk), (g 21, c.blk)] st'.data :=
    RtNow.leaf_win he hrs hA hrt hw hq hm (edgeOk2_within hok)
  have hE8 : (A0.envAt k g st.data).regions[8]? = some (g (w + 2), sz) :=
    win_get hrs g (i := 2) (by decide)
  refine At2.next (B := fin) (P' := Pf c) (H' := heap c 7) hA hm hpc hok (fresh2_none (by decide))
    (fun q hq => by cases hq) (align_ok he (reg0_of fin_rs hbg.g17)) ?_
    ⟨⟨hm.df.trans hbase.df, hbase.g22, hbase.g23, hbase.g24, hbase.g25, hbase.g26⟩,
      ⟨σ', .inr ⟨hpos, ha0, hb0, hrt1⟩⟩⟩
  rw [hdirty]
  exact cov_win (fun a h => covered_all (fun _ _ => rfl) hcv h) hE8 hrt hq (hw.within hrt hq)
    fun _ h => h

/-- **After the second `malloc`**: a stop on a null pointer; else `B`'s vector loop from its start
with eight entries or more, its scalar loop with fewer. -/
theorem allocB_step (he : Entry c) {ρ : RunCfg} (hρ : On ρ c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) (heap c 4) allocB (Pb c) g st c.fr.rel) (hp : Placed code k) :
    Goal ρ k c 4 g st := by
  obtain ⟨-, hokV, hcvV, hokO, hcvO⟩ := ok_allocB
  have hP := hA.p
  have hbase := hP.base
  have hbg : BaseG c g := BaseG.of allocB_rs allocB_labels hA
  have hnn : c.nn < 2 ^ 60 := he.cursors
  have hnn64 : c.nn < 2 ^ 64 := Nat.lt_trans hnn (by decide)
  have hpos := hP.pos
  refine At2.walkE hρ.ok hp hA (hρ.cut0 he allocB_rs allocB_labels (fun _ h => h) hA) wAllocB ⟨rfl, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => .done _ (.inl (.inr (hρ.abort _ (handle_abort hm ok_stops.2 hpc
        (let ⟨_, h⟩ := hP.rt; (h.resolve_right fun h => h.1 ((cond_nz hc.2.1).mpr rfl)).2.2))))),
      fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  all_goals
    have hB0 : g 35 ≠ 0 := fun h0 => absurd ((cond_nz hc.2.1).mp h0) (by decide)
    obtain ⟨σ', hrt⟩ := hP.rt
    have hrt0 : RtNow c σ' [(g 35, c.blk), (g 21, c.blk)] st.data := by
      rcases hrt with ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd h hB0
      · exact h
    have hrt1 : RtNow c σ' [(g 35, c.blk), (g 21, c.blk)] st'.data :=
      RtNow.leaf hA hrt0 hm (by first | exact edgeOk2_within hokV | exact edgeOk2_within hokO)
        (frame_writes he allocB_rs hA hrt0)
    have hq : (g 35, c.blk) ∈ [(g 35, c.blk), (g 21, c.blk)] := List.mem_cons_self ..
  · -- the vector loop from entry 0
    have hm : Match (allocB.envAt k g st.data) wAllocB.S1 st'.data := hm
    have hpc : st'.pc = Host.addrOf (k + vecB.i) := hpc
    have h8 : 8 ≤ c.nn := (cond_ge8 hbase.g22 hnn64 hc.1).mpr rfl
    set σ := ((36, .lit 0) :: winσ (.lit 0) 38 35 : List (Nat × Sym)) with hσ
    set E := allocB.envAt k g st.data with hE
    have hgl : ∀ j, j < 36 → gOf σ E j = g j := fun j hj => gOf_lt (by decide) hj E
    have hbg' : BaseG c (gOf σ E) := hbg.gOf (by decide) rfl
    have g36 : gOf σ E 36 = 0#64 := rfl
    have h8' : gOf σ E 36 * 8#64 = BitVec.ofNat 64 (8 * (gOf σ E 36).toNat) := mul8 _ (by rw [g36]; decide)
    have g38 : gOf σ E 38 = g 24 + gOf σ E 36 * 8#64 := eval_at8 E 24 _
    have g39 : gOf σ E 39 = g 23 + gOf σ E 36 * 8#64 := eval_at8 E 23 _
    have g40 : gOf σ E 40 = g 35 + gOf σ E 36 * 8#64 := eval_at8 E 35 _
    have hwin : WinAt c (gOf σ E) 38 64 (g 35) (8 * (gOf σ E 36).toNat) :=
      ⟨⟨by rw [g38, h8', hbase.g24], by rw [g39, h8', hbase.g23], by rw [g40, h8']⟩, by decide,
        by rw [g36, show (0#64 : BitVec 64).toNat = 0 from rfl]; simp only [Call.blk]; omega⟩
    have hB : At2 k c.m0 frameSize (Out c) (heap c 5) vecB (Pvb c) (gOf σ E) st' c.fr.rel :=
      At2.next_win (A0 := allocB) (B := vecB) (S := wAllocB.S1) (σ := σ) (lim := lim0)
        (H' := heap c 5) (P' := Pvb c) he hA hm hpc hokV vecB_rs vecB_ro vecB_born vecB_bounds
        hbg' hwin hrt1 hq (hA.kept.trans (hm.kept_ro hA.wf))
        (aliases_at8 vecB_rs vecB_aliases (by rw [g38, hgl 24 (by decide)])
          (by rw [g39, hgl 23 (by decide)]) (by rw [g40, hgl 35 (by decide)]))
        (covered_cov (fun _ _ => rfl) hcvV fun _ h => h)
        ⟨⟨hm.df.trans hbase.df, by rw [hgl 22 (by decide)]; exact hbase.g22,
            by rw [hgl 23 (by decide)]; exact hbase.g23, by rw [hgl 24 (by decide)]; exact hbase.g24,
            by rw [hgl 25 (by decide)]; exact hbase.g25, by rw [hgl 26 (by decide)]; exact hbase.g26⟩,
          h8, by rw [hgl 21 (by decide)]; exact hP.a0, by rw [hgl 35 (by decide)]; exact hB0,
          ⟨σ', by rw [hgl 21 (by decide), hgl 35 (by decide)]; exact hrt1⟩,
          by rw [g36]; rfl, by rw [g36]; simp only [BitVec.toNat_ofNat]; omega,
          by rw [hgl 35 (by decide)]; exact hwin.win⟩
    exact .done _ (.inr ⟨5, _, hB, by simp only [μ]; exact ph_lt (by decide) (by decide) (Nat.sub_le _ _) 0⟩)
  · -- the scalar loop from entry 0
    have hm : Match (allocB.envAt k g st.data) wAllocB.S2 st'.data := hm
    have hpc : st'.pc = Host.addrOf (k + oneB.i) := hpc
    set σ := ((37, .lit 0) :: winσ (.lit 0) 41 35 : List (Nat × Sym)) with hσ
    set E := allocB.envAt k g st.data with hE
    have hgl : ∀ j, j < 37 → gOf σ E j = g j := fun j hj => gOf_lt (by decide) hj E
    have hbg' : BaseG c (gOf σ E) := hbg.gOf (by decide) rfl
    have g37 : gOf σ E 37 = 0#64 := rfl
    have h8' : gOf σ E 37 * 8#64 = BitVec.ofNat 64 (8 * (gOf σ E 37).toNat) := mul8 _ (by rw [g37]; decide)
    have g41 : gOf σ E 41 = g 24 + gOf σ E 37 * 8#64 := eval_at8 E 24 _
    have g42 : gOf σ E 42 = g 23 + gOf σ E 37 * 8#64 := eval_at8 E 23 _
    have g43 : gOf σ E 43 = g 35 + gOf σ E 37 * 8#64 := eval_at8 E 35 _
    have hwin : WinAt c (gOf σ E) 41 8 (g 35) (8 * (gOf σ E 37).toNat) :=
      ⟨⟨by rw [g41, h8', hbase.g24], by rw [g42, h8', hbase.g23], by rw [g43, h8']⟩, by decide,
        by rw [g37, show (0#64 : BitVec 64).toNat = 0 from rfl]; simp only [Call.blk]; omega⟩
    have hB : At2 k c.m0 frameSize (Out c) (heap c 6) oneB (Pob c) (gOf σ E) st' c.fr.rel :=
      At2.next_win (A0 := allocB) (B := oneB) (S := wAllocB.S2) (σ := σ) (lim := lim0)
        (H' := heap c 6) (P' := Pob c) he hA hm hpc hokO oneB_rs oneB_ro oneB_born oneB_bounds
        hbg' hwin hrt1 hq (hA.kept.trans (hm.kept_ro hA.wf))
        (aliases_at8 oneB_rs oneB_aliases (by rw [g41, hgl 24 (by decide)])
          (by rw [g42, hgl 23 (by decide)]) (by rw [g43, hgl 35 (by decide)]))
        (covered_cov (fun _ _ => rfl) hcvO fun _ h => h)
        ⟨⟨hm.df.trans hbase.df, by rw [hgl 22 (by decide)]; exact hbase.g22,
            by rw [hgl 23 (by decide)]; exact hbase.g23, by rw [hgl 24 (by decide)]; exact hbase.g24,
            by rw [hgl 25 (by decide)]; exact hbase.g25, by rw [hgl 26 (by decide)]; exact hbase.g26⟩,
          by rw [hgl 21 (by decide)]; exact hP.a0, by rw [hgl 35 (by decide)]; exact hB0,
          ⟨σ', by rw [hgl 21 (by decide), hgl 35 (by decide)]; exact hrt1⟩,
          by rw [g37]; exact hpos, by rw [hgl 35 (by decide)]; exact hwin.win⟩
    exact .done _ (.inr ⟨6, _, hB, by simp only [μ]; exact ph_lt (by decide) (by decide) (Nat.sub_le _ _) 0⟩)

/-! ## `B`'s loops -/

/-- **`B`'s vector loop**: the next eight entries, the scalar loop for the rest, or the result. -/
theorem vecB_step (he : Entry c) {ρ : RunCfg} (hρ : On ρ c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) (heap c 5) vecB (Pvb c) g st c.fr.rel) (hp : Placed code k) :
    Goal ρ k c 5 g st := by
  obtain ⟨hok0, hcv0, hokF, hcvF, hok1, hcv1⟩ := ok_vecB
  have hP := hA.p
  have hbase := hP.base
  have hbg : BaseG c g := BaseG.of vecB_rs vecB_labels hA
  have hnn : c.nn < 2 ^ 60 := he.cursors
  obtain ⟨σ', hrt⟩ := hP.rt
  have hq : (g 35, c.blk) ∈ [(g 35, c.blk), (g 21, c.blk)] := List.mem_cons_self ..
  have hi8 := hP.i8
  have hil := hP.ilt
  have hn8 := hP.nn8
  have hwin : WinAt c g 38 64 (g 35) (8 * (g 36).toNat) :=
    ⟨hP.win, by decide, by simp only [Call.blk]; omega⟩
  set E := vecB.envAt k g st.data with hE
  have hE8 : E.regions[8]? = some (g 40, 64) := win_get vecB_rs g (i := 2) (by decide)
  have hW := hwin.within hrt hq
  have hL : endBS.eval E = BitVec.ofNat 64 (8 * (c.nn / 8)) := eval_endB hbase.g22 hnn
  refine At2.walkE hρ.ok hp hA (hρ.cut_win he vecB_rs vecB_labels vecB_ro rfl hA hwin hrt hq) wVecB ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, _, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the next eight entries
    have hm : Match E wVecB.S0 st'.data := hm
    have hpc : st'.pc = Host.addrOf (k + vecB.i) := hpc
    have hne : endBS.eval E ≠ (Sym.bin .add .W64 (.lit 8) (.var 36)).eval E := fun h =>
      absurd ((cond_neq hc.1).mp h) (by decide)
    set σ := ((36, .bin .add .W64 (.lit 8) (.var 36)) ::
      winσ (.bin .add .W64 (.lit 8) (.var 36)) 38 35 : List (Nat × Sym)) with hσ
    have hgl : ∀ j, j < 36 → gOf σ E j = g j := fun j hj => gOf_lt (by decide) hj E
    have hbg' : BaseG c (gOf σ E) := hbg.gOf (by decide) rfl
    have hx' : gOf σ E 36 = BitVec.ofNat 64 ((g 36).toNat + 8) := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (g 36) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show Width.W64.bits = 64 from rfl]
      omega
    have hlt : (g 36).toNat + 16 ≤ 8 * (c.nn / 8) := by
      have h' : (g 36).toNat + 8 ≠ 8 * (c.nn / 8) := fun h => hne (by
        rw [hL, ← h, ← hx']; rfl)
      omega
    have hX64 : (g 36).toNat + 8 < 2 ^ 64 := by omega
    have h36 : (gOf σ E 36).toNat = (g 36).toNat + 8 := by
      rw [hx', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hX64]
    have h8' : gOf σ E 36 * 8#64 = BitVec.ofNat 64 (8 * (gOf σ E 36).toNat) := mul8 _ (by omega)
    have g38 : gOf σ E 38 = g 24 + gOf σ E 36 * 8#64 := eval_at8 E 24 _
    have g39 : gOf σ E 39 = g 23 + gOf σ E 36 * 8#64 := eval_at8 E 23 _
    have g40 : gOf σ E 40 = g 35 + gOf σ E 36 * 8#64 := eval_at8 E 35 _
    have hwin' : WinAt c (gOf σ E) 38 64 (g 35) (8 * (gOf σ E 36).toNat) :=
      ⟨⟨by rw [g38, h8', hbase.g24], by rw [g39, h8', hbase.g23], by rw [g40, h8']⟩, by decide,
        by rw [h36]; simp only [Call.blk]; omega⟩
    have hrt1 : RtNow c σ' [(g 35, c.blk), (g 21, c.blk)] st'.data :=
      RtNow.leaf_win he vecB_rs hA hrt hwin hq hm (edgeOk2_within hok0)
    have hB : At2 k c.m0 frameSize (Out c) (heap c 5) vecB (Pvb c) (gOf σ E) st' c.fr.rel :=
      At2.next_win (A0 := vecB) (B := vecB) (S := wVecB.S0) (σ := σ) (lim := limV)
        (H' := heap c 5) (P' := Pvb c) he hA hm hpc hok0 vecB_rs vecB_ro vecB_born vecB_bounds
        hbg' hwin' hrt1 hq (hA.kept.trans (hm.kept_ro hA.wf))
        (aliases_at8 vecB_rs vecB_aliases (by rw [g38, hgl 24 (by decide)])
          (by rw [g39, hgl 23 (by decide)]) (by rw [g40, hgl 35 (by decide)]))
        (cov_win (fun a h => covered_all (fun _ _ => rfl) hcv0 h) hE8 hrt hq hW fun _ h => h)
        ⟨⟨hm.df.trans hbase.df, by rw [hgl 22 (by decide)]; exact hbase.g22,
            by rw [hgl 23 (by decide)]; exact hbase.g23, by rw [hgl 24 (by decide)]; exact hbase.g24,
            by rw [hgl 25 (by decide)]; exact hbase.g25, by rw [hgl 26 (by decide)]; exact hbase.g26⟩,
          hn8, by rw [hgl 21 (by decide)]; exact hP.a0, by rw [hgl 35 (by decide)]; exact hP.b0,
          ⟨σ', by rw [hgl 21 (by decide), hgl 35 (by decide)]; exact hrt1⟩,
          by rw [h36]; omega, by rw [h36]; omega, by rw [hgl 35 (by decide)]; exact hwin'.win⟩
    refine .done _ (.inr ⟨5, _, hB, ?_⟩)
    simp only [μ]
    rw [h36]
    exact ph_loop 5 (by omega) (by omega)
  · -- the result
    have hm : Match E wVecB.S1 st'.data := hm
    have hpc : st'.pc = Host.addrOf (k + fin.i) := hpc
    exact .done _ (.inr ⟨7, _, fin_of_loop he vecB_rs vecB_labels rfl hA hbase (by omega) hP.a0
      hP.b0 hrt hwin hm hpc hokF hcvF, by simp only [μ]; exact ph_lt0 (by decide) (by decide) _⟩)
  · -- the scalar loop for the rest
    have hm : Match E wVecB.S1 st'.data := hm
    have hpc : st'.pc = Host.addrOf (k + oneB.i) := hpc
    have hne : (Sym.var 22).eval E ≠ endBS.eval E := fun h =>
      absurd ((cond_eq hc.1).mp h) (by decide)
    have hlt : 8 * (c.nn / 8) < c.nn := by
      have h' : c.nn ≠ 8 * (c.nn / 8) := fun h => hne (by
        rw [hL]; show g 22 = _; rw [hbase.g22, ← h])
      omega
    set σ := ((37, endBS) :: winσ endBS 41 35 : List (Nat × Sym)) with hσ
    have hgl : ∀ j, j < 37 → gOf σ E j = g j := fun j hj => gOf_lt (by decide) hj E
    have hbg' : BaseG c (gOf σ E) := hbg.gOf (by decide) rfl
    have g37 : gOf σ E 37 = BitVec.ofNat 64 (8 * (c.nn / 8)) := hL
    have h37 : (gOf σ E 37).toNat = 8 * (c.nn / 8) := by
      rw [g37, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have h8' : gOf σ E 37 * 8#64 = BitVec.ofNat 64 (8 * (gOf σ E 37).toNat) := mul8 _ (by omega)
    have g41 : gOf σ E 41 = g 24 + gOf σ E 37 * 8#64 := eval_at8 E 24 _
    have g42 : gOf σ E 42 = g 23 + gOf σ E 37 * 8#64 := eval_at8 E 23 _
    have g43 : gOf σ E 43 = g 35 + gOf σ E 37 * 8#64 := eval_at8 E 35 _
    have hwin' : WinAt c (gOf σ E) 41 8 (g 35) (8 * (gOf σ E 37).toNat) :=
      ⟨⟨by rw [g41, h8', hbase.g24], by rw [g42, h8', hbase.g23], by rw [g43, h8']⟩, by decide,
        by simp only [Call.blk]; omega⟩
    have hrt1 : RtNow c σ' [(g 35, c.blk), (g 21, c.blk)] st'.data :=
      RtNow.leaf_win he vecB_rs hA hrt hwin hq hm (edgeOk2_within hok1)
    have hB : At2 k c.m0 frameSize (Out c) (heap c 6) oneB (Pob c) (gOf σ E) st' c.fr.rel :=
      At2.next_win (A0 := vecB) (B := oneB) (S := wVecB.S1) (σ := σ) (lim := limV)
        (H' := heap c 6) (P' := Pob c) he hA hm hpc hok1 oneB_rs oneB_ro oneB_born oneB_bounds
        hbg' hwin' hrt1 hq (hA.kept.trans (hm.kept_ro hA.wf))
        (aliases_at8 oneB_rs oneB_aliases (by rw [g41, hgl 24 (by decide)])
          (by rw [g42, hgl 23 (by decide)]) (by rw [g43, hgl 35 (by decide)]))
        (cov_win (fun a h => covered_all (fun _ _ => rfl) hcv1 h) hE8 hrt hq hW fun _ h => h)
        ⟨⟨hm.df.trans hbase.df, by rw [hgl 22 (by decide)]; exact hbase.g22,
            by rw [hgl 23 (by decide)]; exact hbase.g23, by rw [hgl 24 (by decide)]; exact hbase.g24,
            by rw [hgl 25 (by decide)]; exact hbase.g25, by rw [hgl 26 (by decide)]; exact hbase.g26⟩,
          by rw [hgl 21 (by decide)]; exact hP.a0, by rw [hgl 35 (by decide)]; exact hP.b0,
          ⟨σ', by rw [hgl 21 (by decide), hgl 35 (by decide)]; exact hrt1⟩,
          by rw [h37]; exact hlt, by rw [hgl 35 (by decide)]; exact hwin'.win⟩
    exact .done _ (.inr ⟨6, _, hB, by simp only [μ]; exact ph_lt (by decide) (by decide) (Nat.sub_le _ _) _⟩)

/-- **`B`'s scalar loop**: the next entry, or the result. -/
theorem oneB_step (he : Entry c) {ρ : RunCfg} (hρ : On ρ c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) (heap c 6) oneB (Pob c) g st c.fr.rel) (hp : Placed code k) :
    Goal ρ k c 6 g st := by
  obtain ⟨hok0, hcv0, hokF, hcvF⟩ := ok_oneB
  have hP := hA.p
  have hbase := hP.base
  have hbg : BaseG c g := BaseG.of oneB_rs oneB_labels hA
  have hnn : c.nn < 2 ^ 60 := he.cursors
  obtain ⟨σ', hrt⟩ := hP.rt
  have hq : (g 35, c.blk) ∈ [(g 35, c.blk), (g 21, c.blk)] := List.mem_cons_self ..
  have hi := hP.ilt
  have hwin : WinAt c g 41 8 (g 35) (8 * (g 37).toNat) :=
    ⟨hP.win, by decide, by simp only [Call.blk]; omega⟩
  set E := oneB.envAt k g st.data with hE
  have hE8 : E.regions[8]? = some (g 43, 8) := win_get oneB_rs g (i := 2) (by decide)
  have hW := hwin.within hrt hq
  refine At2.walkE hρ.ok hp hA (hρ.cut_win he oneB_rs oneB_labels oneB_ro rfl hA hwin hrt hq) wOneB ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · -- the next entry
    have hm : Match E wOneB.S0 st'.data := hm
    have hpc : st'.pc = Host.addrOf (k + oneB.i) := hpc
    have hne : (Sym.var 22).eval E ≠ (inc 37).eval E := fun h =>
      absurd ((cond_neq hc.1).mp h) (by decide)
    set σ := ((37, inc 37) :: winσ (inc 37) 41 35 : List (Nat × Sym)) with hσ
    have hgl : ∀ j, j < 37 → gOf σ E j = g j := fun j hj => gOf_lt (by decide) hj E
    have hbg' : BaseG c (gOf σ E) := hbg.gOf (by decide) rfl
    have g37 : gOf σ E 37 = BitVec.ofNat 64 ((g 37).toNat + 1) := by
      rw [show gOf σ E 37 = g 37 + 1#64 from eval_inc 37]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have hlt : (g 37).toNat + 1 < c.nn := by
      have h' : c.nn ≠ (g 37).toNat + 1 := fun h => hne (by
        show g 22 = gOf σ E 37; rw [g37, hbase.g22, h])
      omega
    have h37 : (gOf σ E 37).toNat = (g 37).toNat + 1 := by
      rw [g37, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have h8' : gOf σ E 37 * 8#64 = BitVec.ofNat 64 (8 * (gOf σ E 37).toNat) := mul8 _ (by omega)
    have g41 : gOf σ E 41 = g 24 + gOf σ E 37 * 8#64 := eval_at8 E 24 _
    have g42 : gOf σ E 42 = g 23 + gOf σ E 37 * 8#64 := eval_at8 E 23 _
    have g43 : gOf σ E 43 = g 35 + gOf σ E 37 * 8#64 := eval_at8 E 35 _
    have hwin' : WinAt c (gOf σ E) 41 8 (g 35) (8 * (gOf σ E 37).toNat) :=
      ⟨⟨by rw [g41, h8', hbase.g24], by rw [g42, h8', hbase.g23], by rw [g43, h8']⟩, by decide,
        by simp only [Call.blk]; omega⟩
    have hrt1 : RtNow c σ' [(g 35, c.blk), (g 21, c.blk)] st'.data :=
      RtNow.leaf_win he oneB_rs hA hrt hwin hq hm (edgeOk2_within hok0)
    have hB : At2 k c.m0 frameSize (Out c) (heap c 6) oneB (Pob c) (gOf σ E) st' c.fr.rel :=
      At2.next_win (A0 := oneB) (B := oneB) (S := wOneB.S0) (σ := σ) (lim := limO)
        (H' := heap c 6) (P' := Pob c) he hA hm hpc hok0 oneB_rs oneB_ro oneB_born oneB_bounds
        hbg' hwin' hrt1 hq (hA.kept.trans (hm.kept_ro hA.wf))
        (aliases_at8 oneB_rs oneB_aliases (by rw [g41, hgl 24 (by decide)])
          (by rw [g42, hgl 23 (by decide)]) (by rw [g43, hgl 35 (by decide)]))
        (cov_win (fun a h => covered_all (fun _ _ => rfl) hcv0 h) hE8 hrt hq hW fun _ h => h)
        ⟨⟨hm.df.trans hbase.df, by rw [hgl 22 (by decide)]; exact hbase.g22,
            by rw [hgl 23 (by decide)]; exact hbase.g23, by rw [hgl 24 (by decide)]; exact hbase.g24,
            by rw [hgl 25 (by decide)]; exact hbase.g25, by rw [hgl 26 (by decide)]; exact hbase.g26⟩,
          by rw [hgl 21 (by decide)]; exact hP.a0, by rw [hgl 35 (by decide)]; exact hP.b0,
          ⟨σ', by rw [hgl 21 (by decide), hgl 35 (by decide)]; exact hrt1⟩,
          by rw [h37]; exact hlt, by rw [hgl 35 (by decide)]; exact hwin'.win⟩
    refine .done _ (.inr ⟨6, _, hB, ?_⟩)
    simp only [μ]
    rw [h37]
    exact ph_loop 6 (by omega) (by omega)
  · -- the result
    have hm : Match E wOneB.S0 st'.data := hm
    have hpc : st'.pc = Host.addrOf (k + fin.i) := hpc
    exact .done _ (.inr ⟨7, _, fin_of_loop he oneB_rs oneB_labels rfl hA hbase (by omega) hP.a0
      hP.b0 hrt hwin hm hpc hokF hcvF, by simp only [μ]; exact ph_lt0 (by decide) (by decide) _⟩)

end

end ProverX64V3Clmul.Execute.SegRun.Own
