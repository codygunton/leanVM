module

public import ProverX64V3Clmul.Execute.SegRun.Own.Win
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `Prediction::own` (x86-64): the first block's loops

- `allocA_step`: after the first `malloc`, a stop on a null pointer, else `A`'s vector loop (eight
  entries or more) or its scalar loop;
- `vecA_step`, `oneA_step`: the loops over `A`, then the second `malloc`'s return at `allocB`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Own

open ProverX64V3Clmul.Runtime (AllocAbort)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Execute.PredictionOwn (code)

public section

variable {A : Type} {c : Call A}

/-! ## The cuts' shapes -/

theorem allocA_rs : allocA.rs = baseRs ++ [] := rfl
theorem allocA_labels : allocA.labels = baseLabels := rfl
theorem vecA_rs : vecA.rs = baseRs ++ winRs 28 64 := rfl
theorem vecA_labels : vecA.labels = baseLabels := rfl
theorem oneA_rs : oneA.rs = baseRs ++ winRs 32 8 := rfl
theorem oneA_labels : oneA.labels = baseLabels := rfl
theorem allocB_rs : allocB.rs = baseRs ++ [] := rfl
theorem allocB_labels : allocB.labels = baseLabels := rfl
theorem vecA_ro : vecA.ro = baseRo ++ [6, 7] := rfl
theorem oneA_ro : oneA.ro = baseRo ++ [6, 7] := rfl
theorem vecA_born : vecA.born = [8] := rfl
theorem oneA_born : oneA.born = [8] := rfl
theorem vecA_bounds : vecA.bounds = spillAligned := rfl
theorem oneA_bounds : oneA.bounds = spillAligned := rfl
theorem vecA_aliases : vecA.aliases = [(.bin .add .W64 (.var 24) (.var 27), 6, 0),
    (.bin .add .W64 (.var 23) (.var 27), 7, 0), (.bin .add .W64 (.var 21) (.var 27), 8, 0)] := rfl
theorem oneA_aliases : oneA.aliases =
    [(at8 24 (.var 31), 6, 0), (at8 23 (.var 31), 7, 0), (at8 21 (.var 31), 8, 0)] := rfl

/-! ## The leaves' conditions -/

section
variable [Host] {E : Env}

/-- A pointer tested against null (`test %r, %r`). -/
theorem cond_nz {j : Nat} {b : Bool}
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0)).eval E = b) :
    E.vars j = 0 ↔ b = true := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
    at h
  subst h
  simp only [beq_iff_eq]
  exact ⟨fun h => by rw [h]; rfl, fun h => by simpa using h⟩

/-- The count tested against `8` (`cmp $8, %r`). -/
theorem cond_ge8 {j n : Nat} (hj : E.vars j = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) {b : Bool}
    (h : (SBool.cmp .ult .W64 (.var j) (.lit 8)).not.eval E = b) : 8 ≤ n ↔ b = true := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, hj, BitVec.ult, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn] at h
  subst h
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
  rfl

/-- An equality test (`cmp`, `je`). -/
theorem cond_eq {a b : Sym} {bb : Bool} (h : (SBool.cmp .eq .W64 a b).eval E = bb) :
    a.eval E = b.eval E ↔ bb = true := by
  simp only [SBool.eval, CmpOp.apply, low_W64] at h
  subst h
  simp

/-- An inequality test (`cmp`, `jne`). -/
theorem cond_neq {a b : Sym} {bb : Bool} (h : (SBool.cmp .eq .W64 a b).not.eval E = bb) :
    a.eval E = b.eval E ↔ bb = false := by
  simp only [SBool.eval, CmpOp.apply, low_W64] at h
  subst h
  simp

theorem eval_inc (j : Nat) : (inc j).eval E = E.vars j + 1#64 := by
  simp only [inc, Sym.eval, BinOp.apply, low_W64, ext_W64]

end

theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b :=
  ⟨fun h => by
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this,
    fun h => h ▸ rfl⟩

theorem ofNat_add (a b : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]

variable [Host] {k : Nat}

/-- **A call of `handle_error`** with the alignment `8` after a refused request: a failed allocation. -/
theorem handle_abort {E : Env} {S : SState} {st' : MachineState} {i : Nat} (hm : Match E S st'.data) (hdi : S.reg .rdi = some (.lit 8))
    (hpc : Stop.Ok E k st' (.call "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error" i)) (href : Host.refuses) : AllocAbort st' :=
  .of_raw hpc.1 (by
    rw [show reg st'.data .rdi = _ from hm.regs .rdi _ hdi]
    show (8#64 : BitVec 64) ≠ 0
    decide) href

/-- **After the first `malloc`**: a stop on a null pointer; else `A`'s vector loop from its start
with eight entries or more, its scalar loop with fewer. -/
theorem allocA_step (he : Entry c) {ρ : RunCfg} (hρ : On ρ c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) (heap c 1) allocA (Pa c) g st c.fr.rel) (hp : Placed code k) :
    Goal ρ k c 1 g st := by
  obtain ⟨-, hokV, hcvV, hokO, hcvO⟩ := ok_allocA
  have hP := hA.p
  have hbg : BaseG c g := BaseG.of allocA_rs allocA_labels hA
  have hnn : c.nn < 2 ^ 60 := he.cursors
  have hnn64 : c.nn < 2 ^ 64 := Nat.lt_trans hnn (by decide)
  have hpos := hP.pos
  have hk : ∀ {d : MachineData} {S : SState}, Match (allocA.envAt k g st.data) S d →
      c.fr.Keeps d := fun hm => hA.kept.trans (hm.kept_ro hA.wf)
  refine At2.walkE hρ.ok hp hA (hρ.cut0 he allocA_rs allocA_labels (fun _ h => h) hA) wAllocA ⟨rfl, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => .done _ (.inl (.inr (hρ.abort _ (handle_abort hm ok_stops.1 hpc
        (let ⟨_, h⟩ := hP.rt; (h.resolve_right fun h => h.1 ((cond_nz hc.1).mpr rfl)).2.2))))),
      fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  all_goals
    have hA0 : g 21 ≠ 0 := fun h0 => absurd ((cond_nz hc.2.1).mp h0) (by decide)
    obtain ⟨σ', hrt⟩ := hP.rt
    have hrt0 : RtNow c σ' [(g 21, c.blk)] st.data := by
      rcases hrt with ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd h hA0
      · exact h
    have hrt1 : RtNow c σ' [(g 21, c.blk)] st'.data :=
      RtNow.leaf hA hrt0 hm (by first | exact edgeOk2_within hokV | exact edgeOk2_within hokO)
        (frame_writes he allocA_rs hA hrt0)
  · -- the vector loop from byte offset 0
    have hm : Match (allocA.envAt k g st.data) wAllocA.S1 st'.data := hm
    have hpc : st'.pc = Host.addrOf (k + vecA.i) := hpc
    have h8 : 8 ≤ c.nn := (cond_ge8 hP.base.g22 hnn64 hc.1).mpr rfl
    set E := allocA.envAt k g st.data with hE
    have hgl : ∀ j, j < 27 → gOf (σVecA (.lit 0)) E j = g j := fun j hj => gOf_lt (by decide) hj E
    have hbg' : BaseG c (gOf (σVecA (.lit 0)) E) := hbg.gOf (by decide) rfl
    have g27 : gOf (σVecA (.lit 0)) E 27 = 0#64 := rfl
    have g28 : gOf (σVecA (.lit 0)) E 28 = c.hd.ptr + 0#64 := by
      rw [← hP.base.g24]; exact eval_addv E 24 (.lit 0)
    have g29 : gOf (σVecA (.lit 0)) E 29 = c.hc.ptr + 0#64 := by
      rw [← hP.base.g23]; exact eval_addv E 23 (.lit 0)
    have g30 : gOf (σVecA (.lit 0)) E 30 = g 21 + 0#64 := eval_addv E 21 (.lit 0)
    have hwin : WinAt c (gOf (σVecA (.lit 0)) E) 28 64 (g 21) 0 :=
      ⟨⟨g28, g29, g30⟩, by decide, by simp only [Call.blk]; omega⟩
    have hB : At2 k c.m0 frameSize (Out c) (heap c 2) vecA (Pv c) (gOf (σVecA (.lit 0)) E) st' c.fr.rel :=
      At2.next_win (A0 := allocA) (B := vecA) (S := wAllocA.S1) (σ := σVecA (.lit 0)) (lim := lim0)
        (H' := heap c 2) (P' := Pv c) he hA hm hpc hokV vecA_rs vecA_ro vecA_born vecA_bounds
      hbg' hwin hrt1 (List.mem_singleton_self _) (hk hm)
      (aliases_add vecA_rs vecA_aliases (by rw [g28, g27, hgl 24 (by decide), hP.base.g24])
        (by rw [g29, g27, hgl 23 (by decide), hP.base.g23])
        (by rw [g30, g27, hgl 21 (by decide)]))
      (covered_cov (fun _ _ => rfl) hcvV fun _ h => h)
      ⟨⟨hm.df.trans hP.base.df, by rw [hgl 22 (by decide)]; exact hP.base.g22,
          by rw [hgl 23 (by decide)]; exact hP.base.g23, by rw [hgl 24 (by decide)]; exact hP.base.g24,
          by rw [hgl 25 (by decide)]; exact hP.base.g25, by rw [hgl 26 (by decide)]; exact hP.base.g26⟩,
        h8, by rw [hgl 21 (by decide)]; exact hA0, ⟨σ', by rw [hgl 21 (by decide)]; exact hrt1⟩,
        by rw [g27]; rfl, by rw [g27]; simp only [BitVec.toNat_ofNat]; omega,
        by rw [hgl 21 (by decide), g27]; exact ⟨g28, g29, g30⟩⟩
    exact .done _ (.inr ⟨2, _, hB, by simp only [μ]; exact ph_lt (by decide) (by decide) (Nat.sub_le _ _) 0⟩)
  · -- the scalar loop from entry 0
    have hm : Match (allocA.envAt k g st.data) wAllocA.S2 st'.data := hm
    have hpc : st'.pc = Host.addrOf (k + oneA.i) := hpc
    have h8 : c.nn < 8 := Nat.lt_of_not_le fun h => absurd ((cond_ge8 hP.base.g22 hnn64 hc.1).mp h)
      (by decide)
    set σ := ((31, .lit 0) :: winσ (.lit 0) 32 21 : List (Nat × Sym)) with hσ
    set E := allocA.envAt k g st.data with hE
    have hgl : ∀ j, j < 31 → gOf σ E j = g j := fun j hj => gOf_lt (by decide) hj E
    have hbg' : BaseG c (gOf σ E) := hbg.gOf (by decide) rfl
    have g31 : gOf σ E 31 = 0#64 := rfl
    have g32 : gOf σ E 32 = c.hd.ptr + 0#64 * 8#64 := by
      rw [← hP.base.g24]; exact eval_at8 E 24 (.lit 0)
    have g33 : gOf σ E 33 = c.hc.ptr + 0#64 * 8#64 := by
      rw [← hP.base.g23]; exact eval_at8 E 23 (.lit 0)
    have g34 : gOf σ E 34 = g 21 + 0#64 * 8#64 := eval_at8 E 21 (.lit 0)
    have hwin : WinAt c (gOf σ E) 32 8 (g 21) 0 :=
      ⟨⟨by rw [g32]; rfl, by rw [g33]; rfl, by rw [g34]; rfl⟩, by decide,
        by simp only [Call.blk]; omega⟩
    have hB : At2 k c.m0 frameSize (Out c) (heap c 3) oneA (Po c) (gOf σ E) st' c.fr.rel :=
      At2.next_win (A0 := allocA) (B := oneA) (S := wAllocA.S2) (σ := σ) (lim := lim0)
        (H' := heap c 3) (P' := Po c) he hA hm hpc hokO oneA_rs oneA_ro oneA_born oneA_bounds
      hbg' hwin hrt1 (List.mem_singleton_self _) (hk hm)
      (aliases_at8 oneA_rs oneA_aliases (by rw [g32, g31, hgl 24 (by decide), hP.base.g24])
        (by rw [g33, g31, hgl 23 (by decide), hP.base.g23])
        (by rw [g34, g31, hgl 21 (by decide)]))
      (covered_cov (fun _ _ => rfl) hcvO fun _ h => h)
      ⟨⟨hm.df.trans hP.base.df, by rw [hgl 22 (by decide)]; exact hP.base.g22,
          by rw [hgl 23 (by decide)]; exact hP.base.g23, by rw [hgl 24 (by decide)]; exact hP.base.g24,
          by rw [hgl 25 (by decide)]; exact hP.base.g25, by rw [hgl 26 (by decide)]; exact hP.base.g26⟩,
        by rw [hgl 21 (by decide)]; exact hA0, ⟨σ', by rw [hgl 21 (by decide)]; exact hrt1⟩,
        by rw [g31]; exact hpos,
        by rw [hgl 21 (by decide), g31]; exact hwin.win⟩
    exact .done _ (.inr ⟨3, _, hB, by simp only [μ]; exact ph_lt (by decide) (by decide) (Nat.sub_le _ _) 0⟩)

/-! ## The second `malloc` -/

omit [Host] in
theorem gC_rax35 [Kraken.Labels] {env : Env} {d : MachineData} {i : Nat} (hi : i ≠ 35) :
    gC [] [(.rax, 35)] [] env d i = env.vars i := by
  simp [gC, sv, show (35 == i) = false from by simpa using Ne.symm hi]
  rfl

/-- **The second `malloc(8 n)`**, from a leaf of `A`'s loops (a cut with windows at `w`): the
return at `allocB`, `B` (ghost 35) handed out or a null pointer. -/
theorem mallocB (he : Entry c) {ρ : RunCfg} (hρ : On ρ c) {A0 : Cut2} {w sz j : Nat}
    (hrs : A0.rs = baseRs ++ winRs w sz) (hlab : A0.labels = baseLabels)
    (hdirty : A0.dirty = [(0, 0, frameSize)]) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) (heap c j) A0 P g st c.fr.rel) (hbase : Base c g st.data)
    (hpos : 0 < c.nn) (ha0 : g 21 ≠ 0) {σ' : RtState} (hrt : RtNow c σ' [(g 21, c.blk)] st.data)
    {o : Nat} (hw : WinAt c g w sz (g 21) o) {S : SState} {st1 : MachineState}
    (hm : Match (A0.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A0.envAt k g st.data) k st1 (.call "malloc" 135))
    (hok : callOk2 [] [(.rax, 35)] [] A0 allocB 6 S [(0, 0, frameSize), (8, 0, sz)] [] [] = true)
    (hcv : [(0, 0, frameSize)].all (covered [] (exOf [(.rax, 35)] []) A0 allocB) = true)
    (hrsp : S.reg .rsp = some (.ptr 0 0)) (hrdi : S.reg .rdi = some n8S) :
    Eventually ρ.tr
      (fun st2 => ∃ g', At2 k c.m0 frameSize (Out c) (heap c 4) allocB (Pb c) g' st2 c.fr.rel) st1 := by
  have hnn : c.nn < 2 ^ 60 := he.cursors
  have hbg : BaseG c g := BaseG.of hrs hlab hA
  have hq : (g 21, c.blk) ∈ [(g 21, c.blk)] := List.mem_singleton_self _
  have hk1 : c.fr.Keeps st1.data := hA.kept.trans (hm.kept_ro hA.wf)
  have hb : rspOf st1.data = c.base := by
    rw [rsp_of hrs hA hm hrsp]; exact BitVec.add_zero _
  have hrt1 : RtNow c σ' [(g 21, c.blk)] st1.data :=
    RtNow.leaf_win he hrs hA hrt hw hq hm (callOk2_within hok)
  have hrdi' : (reg st1.data .rdi).toNat = c.blk := by
    show (st1.data.regs.get64 .rdi).toNat = _
    rw [hm.regs .rdi _ hrdi, eval_n8 hbase.g22 hnn]
  have hPc : (RtPre c.rt c.S σ' st1.data ∧ 0 < (reg st1.data .rdi).toNat ∧ CallRule st1.data) ∧ ρ.OnStk c.S st1.data :=
    ⟨⟨he.rtPre_call hrt1 hb hk1, by rw [hrdi']; simp only [Call.blk]; omega, (by call_rule hm.df.trans hbase.df)⟩, hρ.onStk he hb⟩
  have hE8 : (A0.envAt k g st.data).regions[8]? = some (g (w + 2), sz) :=
    win_get hrs g (i := 2) (by decide)
  have hW := hw.within hrt1 hq
  refine (At2.callR (B := allocB) (P' := Pb c) (H' := heap c 4) hA hm hpc (hρ.malloc σ') hPc rfl
    (σ := []) (res := [(.rax, 35)]) (resM := []) (p := 6) (lim := [(0, 0, frameSize), (8, 0, sz)])
    (clim := []) (cp := []) (Rc := rtFoot c σ' st1.data (fun _ ↦ False)) hok
    fun st2 ⟨⟨σ'', hal⟩, hdf2⟩ => ?_).monoR fun st2 h => ⟨_, h⟩
  rw [hrdi'] at hal
  have hg : ∀ i, i ≠ 35 → gC [] [(.rax, 35)] [] (A0.envAt k g st.data) st2.data i = g i :=
    fun i hi => gC_rax35 hi
  have hg35 : gC [] [(.rax, 35)] [] (A0.envAt k g st.data) st2.data 35 = reg st2.data .rax := by
    simp [gC]
  have hcov : ∀ a, InLim (A0.envAt k g st.data) (A0.dirty ++ [(0, 0, frameSize), (8, 0, sz)] ++ []) a ∨
      heap c j g a →
      InLim (allocB.envAt k (gC [] [(.rax, 35)] [] (A0.envAt k g st.data) st2.data) st2.data)
        allocB.dirty a ∨ heap c 4 (gC [] [(.rax, 35)] [] (A0.envAt k g st.data) st2.data) a := by
    rw [List.append_nil, hdirty]
    exact cov_win (fun a h => covered_all (gC_gok _ _ _ _ _) hcv h) hE8 hrt1 hq hW fun _ h => h
  refine ⟨callEff_regs he hrt1 hb hk1 (fun _ h => h.elim) (fun _ _ _ _ _ _ _ h => h) (fun _ h => h) hal.1
      (regsOk_win he hrs hbg hw hrt1 hq)
      (fun r b n hr i hi => hm.kept_ro hA.wf _ (hA.wf.mapped r b n hr i hi)),
    (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq),
    align_ok he (reg0_of allocB_rs (by rw [hg 17 (by decide)]; exact hbg.g17)),
    fun a h => (hcov a h).elim .inl fun h => .inr (.inl h), ?_⟩
  refine ⟨⟨hdf2, by rw [hg 22 (by decide)]; exact hbase.g22, by rw [hg 23 (by decide)]; exact hbase.g23,
      by rw [hg 24 (by decide)]; exact hbase.g24, by rw [hg 25 (by decide)]; exact hbase.g25,
      by rw [hg 26 (by decide)]; exact hbase.g26⟩, hpos, by rw [hg 21 (by decide)]; exact ha0,
    ⟨σ'', ?_⟩⟩
  rw [hg35, hg 21 (by decide)]
  rcases hal.2 with ⟨h0, hlive⟩ | ⟨h0, hH, -, hlive⟩
  · exact .inl ⟨h0, RtNow.same hrt1 hk1 hal.1 hlive.1 hal.2.2, hlive.2⟩
  · exact .inr ⟨h0, RtNow.alloc he hrt1 hk1 hal.1 hH hlive hal.2.2⟩

/-! ## `A`'s loops -/

/-- **`A`'s vector loop**: the next eight entries, the scalar loop for the rest, or the second
`malloc`. -/
theorem vecA_step (he : Entry c) {ρ : RunCfg} (hρ : On ρ c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 frameSize (Out c) (heap c 2) vecA (Pv c) g st c.fr.rel)
    (hp : Placed code k) : Goal ρ k c 2 g st := by
  obtain ⟨hok0, hcv0, hok1, hcv1, hokC, hcvC, hrspC, hrdiC⟩ := ok_vecA
  have hP := hA.p
  have hbase := hP.base
  have hbg : BaseG c g := BaseG.of vecA_rs vecA_labels hA
  have hnn : c.nn < 2 ^ 60 := he.cursors
  have hnn64 : c.nn < 2 ^ 64 := Nat.lt_trans hnn (by decide)
  obtain ⟨σ', hrt⟩ := hP.rt
  have hq : (g 21, c.blk) ∈ [(g 21, c.blk)] := List.mem_singleton_self _
  have hX := hP.x64
  have hXl := hP.xlt
  have hn8 := hP.nn8
  have hg27 : g 27 = BitVec.ofNat 64 (g 27).toNat := BitVec.eq_of_toNat_eq (by simp)
  have hwin : WinAt c g 28 64 (g 21) (g 27).toNat :=
    ⟨by rw [← hg27]; exact hP.win, by decide, by simp only [Call.blk]; omega⟩
  set E := vecA.envAt k g st.data with hE
  have hE8 : E.regions[8]? = some (g 30, 64) := win_get vecA_rs g (i := 2) (by decide)
  have hW := hwin.within hrt hq
  have hL : endAS.eval E = BitVec.ofNat 64 (64 * (c.nn / 8)) := eval_endA hbase.g22 hnn
  refine At2.walkE hρ.ok hp hA (hρ.cut_win he vecA_rs vecA_labels vecA_ro rfl hA hwin hrt hq) wVecA ⟨trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · -- the next eight entries
    have hm : Match E wVecA.S0 st'.data := hm
    have hpc : st'.pc = Host.addrOf (k + vecA.i) := hpc
    have hne : endAS.eval E ≠ (Sym.bin .add .W64 (.lit 64) (.var 27)).eval E := fun h =>
      absurd ((cond_neq hc.1).mp h) (by decide)
    set σ := σVecA (.bin .add .W64 (.lit 64) (.var 27)) with hσ
    have hgl : ∀ j, j < 27 → gOf σ E j = g j := fun j hj => gOf_lt (by decide) hj E
    have hbg' : BaseG c (gOf σ E) := hbg.gOf (by decide) rfl
    have hx' : gOf σ E 27 = BitVec.ofNat 64 ((g 27).toNat + 64) := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 64) (g 27) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hg27, ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (g 27).isLt, Nat.add_comm]
    have hlt : (g 27).toNat + 128 ≤ 64 * (c.nn / 8) := by
      have h' : (g 27).toNat + 64 ≠ 64 * (c.nn / 8) := fun h => hne (by
        rw [hL, ← h, ← hx']; rfl)
      omega
    have hX64 : (g 27).toNat + 64 < 2 ^ 64 := by omega
    have g28 : gOf σ E 28 = c.hd.ptr + gOf σ E 27 := by
      rw [← hbase.g24]; exact eval_addv E 24 _
    have g29 : gOf σ E 29 = c.hc.ptr + gOf σ E 27 := by
      rw [← hbase.g23]; exact eval_addv E 23 _
    have g30 : gOf σ E 30 = g 21 + gOf σ E 27 := eval_addv E 21 _
    have hwin' : WinAt c (gOf σ E) 28 64 (g 21) ((g 27).toNat + 64) :=
      ⟨by rw [← hx']; exact ⟨g28, g29, g30⟩, by decide, by simp only [Call.blk]; omega⟩
    have hrt1 : RtNow c σ' [(g 21, c.blk)] st'.data :=
      RtNow.leaf_win he vecA_rs hA hrt hwin hq hm (edgeOk2_within hok0)
    have hB : At2 k c.m0 frameSize (Out c) (heap c 2) vecA (Pv c) (gOf σ E) st' c.fr.rel :=
      At2.next_win (A0 := vecA) (B := vecA) (S := wVecA.S0) (σ := σ) (lim := limV)
        (H' := heap c 2) (P' := Pv c) he hA hm hpc hok0 vecA_rs vecA_ro vecA_born vecA_bounds
        hbg' hwin' hrt1 hq (hA.kept.trans (hm.kept_ro hA.wf))
        (aliases_add vecA_rs vecA_aliases (by rw [g28, hgl 24 (by decide), hbase.g24])
          (by rw [g29, hgl 23 (by decide), hbase.g23]) (by rw [g30, hgl 21 (by decide)]))
        (cov_win (fun a h => covered_all (fun _ _ => rfl) hcv0 h) hE8 hrt hq hW fun _ h => h)
        ⟨⟨hm.df.trans hbase.df, by rw [hgl 22 (by decide)]; exact hbase.g22,
            by rw [hgl 23 (by decide)]; exact hbase.g23, by rw [hgl 24 (by decide)]; exact hbase.g24,
            by rw [hgl 25 (by decide)]; exact hbase.g25, by rw [hgl 26 (by decide)]; exact hbase.g26⟩,
          hn8, by rw [hgl 21 (by decide)]; exact hP.a0, ⟨σ', by rw [hgl 21 (by decide)]; exact hrt1⟩,
          by rw [hx', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hX64]; omega,
          by rw [hx', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hX64]; omega,
          by rw [hgl 21 (by decide)]; exact ⟨g28, g29, g30⟩⟩
    refine .done _ (.inr ⟨2, _, hB, ?_⟩)
    simp only [μ]
    rw [hx', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hX64]
    exact ph_loop 2 (by omega) (by omega)
  · -- the scalar loop for the rest
    have hm : Match E wVecA.S1 st'.data := hm
    have hpc : st'.pc = Host.addrOf (k + oneA.i) := hpc
    have hI : n8floorS.eval E = BitVec.ofNat 64 (8 * (c.nn / 8)) := eval_n8floor hbase.g22 hnn
    have hne : (Sym.var 22).eval E ≠ n8floorS.eval E := fun h =>
      absurd ((cond_neq hc.1).mp h) (by decide)
    have hlt : 8 * (c.nn / 8) < c.nn := by
      have h' : c.nn ≠ 8 * (c.nn / 8) := fun h => hne (by
        rw [hI]; show g 22 = _; rw [hbase.g22, ← h])
      omega
    set σ := ((31, n8floorS) :: winσ n8floorS 32 21 : List (Nat × Sym)) with hσ
    have hgl : ∀ j, j < 31 → gOf σ E j = g j := fun j hj => gOf_lt (by decide) hj E
    have hbg' : BaseG c (gOf σ E) := hbg.gOf (by decide) rfl
    have g31 : gOf σ E 31 = BitVec.ofNat 64 (8 * (c.nn / 8)) := hI
    have h31 : (gOf σ E 31).toNat = 8 * (c.nn / 8) := by
      rw [g31, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have h8 : gOf σ E 31 * 8#64 = BitVec.ofNat 64 (8 * (gOf σ E 31).toNat) := mul8 _ (by omega)
    have g32 : gOf σ E 32 = g 24 + gOf σ E 31 * 8#64 := eval_at8 E 24 _
    have g33 : gOf σ E 33 = g 23 + gOf σ E 31 * 8#64 := eval_at8 E 23 _
    have g34 : gOf σ E 34 = g 21 + gOf σ E 31 * 8#64 := eval_at8 E 21 _
    have hwin' : WinAt c (gOf σ E) 32 8 (g 21) (8 * (gOf σ E 31).toNat) :=
      ⟨⟨by rw [g32, h8, hbase.g24], by rw [g33, h8, hbase.g23], by rw [g34, h8]⟩, by decide,
        by simp only [Call.blk]; omega⟩
    have hrt1 : RtNow c σ' [(g 21, c.blk)] st'.data :=
      RtNow.leaf_win he vecA_rs hA hrt hwin hq hm (edgeOk2_within hok1)
    have hB : At2 k c.m0 frameSize (Out c) (heap c 3) oneA (Po c) (gOf σ E) st' c.fr.rel :=
      At2.next_win (A0 := vecA) (B := oneA) (S := wVecA.S1) (σ := σ) (lim := limV)
        (H' := heap c 3) (P' := Po c) he hA hm hpc hok1 oneA_rs oneA_ro oneA_born oneA_bounds
        hbg' hwin' hrt1 hq (hA.kept.trans (hm.kept_ro hA.wf))
        (aliases_at8 oneA_rs oneA_aliases (by rw [g32, hgl 24 (by decide)])
          (by rw [g33, hgl 23 (by decide)]) (by rw [g34, hgl 21 (by decide)]))
        (cov_win (fun a h => covered_all (fun _ _ => rfl) hcv1 h) hE8 hrt hq hW fun _ h => h)
        ⟨⟨hm.df.trans hbase.df, by rw [hgl 22 (by decide)]; exact hbase.g22,
            by rw [hgl 23 (by decide)]; exact hbase.g23, by rw [hgl 24 (by decide)]; exact hbase.g24,
            by rw [hgl 25 (by decide)]; exact hbase.g25, by rw [hgl 26 (by decide)]; exact hbase.g26⟩,
          by rw [hgl 21 (by decide)]; exact hP.a0, ⟨σ', by rw [hgl 21 (by decide)]; exact hrt1⟩,
          by rw [h31]; exact hlt, by rw [hgl 21 (by decide)]; exact hwin'.win⟩
    exact .done _ (.inr ⟨3, _, hB, by simp only [μ]; exact ph_lt (by decide) (by decide) (Nat.sub_le _ _) _⟩)
  · -- the second `malloc`
    have hm : Match E wVecA.S2 st1.data := hm
    have hpc : Stop.Ok E k st1 (.call "malloc" 135) := hpc
    exact (mallocB he hρ vecA_rs vecA_labels rfl hA hbase (by omega) hP.a0 hrt hwin hm hpc hokC
      hcvC hrspC hrdiC).monoR fun st2 ⟨g', h⟩ => .inr ⟨4, g', h, by simp only [μ]; exact ph_lt0 (by decide) (by decide) _⟩

/-- **`A`'s scalar loop**: the next entry, or the second `malloc`. -/
theorem oneA_step (he : Entry c) {ρ : RunCfg} (hρ : On ρ c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 frameSize (Out c) (heap c 3) oneA (Po c) g st c.fr.rel)
    (hp : Placed code k) : Goal ρ k c 3 g st := by
  obtain ⟨hok0, hcv0, hokC, hcvC, hrspC, hrdiC⟩ := ok_oneA
  have hP := hA.p
  have hbase := hP.base
  have hbg : BaseG c g := BaseG.of oneA_rs oneA_labels hA
  have hnn : c.nn < 2 ^ 60 := he.cursors
  obtain ⟨σ', hrt⟩ := hP.rt
  have hq : (g 21, c.blk) ∈ [(g 21, c.blk)] := List.mem_singleton_self _
  have hi := hP.ilt
  have hwin : WinAt c g 32 8 (g 21) (8 * (g 31).toNat) :=
    ⟨hP.win, by decide, by simp only [Call.blk]; omega⟩
  set E := oneA.envAt k g st.data with hE
  have hE8 : E.regions[8]? = some (g 34, 8) := win_get oneA_rs g (i := 2) (by decide)
  have hW := hwin.within hrt hq
  refine At2.walkE hρ.ok hp hA (hρ.cut_win he oneA_rs oneA_labels oneA_ro rfl hA hwin hrt hq) wOneA ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · -- the next entry
    have hm : Match E wOneA.S0 st'.data := hm
    have hpc : st'.pc = Host.addrOf (k + oneA.i) := hpc
    have hne : (Sym.var 22).eval E ≠ (inc 31).eval E := fun h =>
      absurd ((cond_neq hc.1).mp h) (by decide)
    set σ := ((31, inc 31) :: winσ (inc 31) 32 21 : List (Nat × Sym)) with hσ
    have hgl : ∀ j, j < 31 → gOf σ E j = g j := fun j hj => gOf_lt (by decide) hj E
    have hbg' : BaseG c (gOf σ E) := hbg.gOf (by decide) rfl
    have g31 : gOf σ E 31 = BitVec.ofNat 64 ((g 31).toNat + 1) := by
      rw [show gOf σ E 31 = g 31 + 1#64 from eval_inc 31]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have hlt : (g 31).toNat + 1 < c.nn := by
      have h' : c.nn ≠ (g 31).toNat + 1 := fun h => hne (by
        show g 22 = gOf σ E 31; rw [g31, hbase.g22, h])
      omega
    have h31 : (gOf σ E 31).toNat = (g 31).toNat + 1 := by
      rw [g31, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have h8 : gOf σ E 31 * 8#64 = BitVec.ofNat 64 (8 * (gOf σ E 31).toNat) := mul8 _ (by omega)
    have g32 : gOf σ E 32 = g 24 + gOf σ E 31 * 8#64 := eval_at8 E 24 _
    have g33 : gOf σ E 33 = g 23 + gOf σ E 31 * 8#64 := eval_at8 E 23 _
    have g34 : gOf σ E 34 = g 21 + gOf σ E 31 * 8#64 := eval_at8 E 21 _
    have hwin' : WinAt c (gOf σ E) 32 8 (g 21) (8 * (gOf σ E 31).toNat) :=
      ⟨⟨by rw [g32, h8, hbase.g24], by rw [g33, h8, hbase.g23], by rw [g34, h8]⟩, by decide,
        by simp only [Call.blk]; omega⟩
    have hrt1 : RtNow c σ' [(g 21, c.blk)] st'.data :=
      RtNow.leaf_win he oneA_rs hA hrt hwin hq hm (edgeOk2_within hok0)
    have hB : At2 k c.m0 frameSize (Out c) (heap c 3) oneA (Po c) (gOf σ E) st' c.fr.rel :=
      At2.next_win (A0 := oneA) (B := oneA) (S := wOneA.S0) (σ := σ) (lim := limO)
        (H' := heap c 3) (P' := Po c) he hA hm hpc hok0 oneA_rs oneA_ro oneA_born oneA_bounds
        hbg' hwin' hrt1 hq (hA.kept.trans (hm.kept_ro hA.wf))
        (aliases_at8 oneA_rs oneA_aliases (by rw [g32, hgl 24 (by decide)])
          (by rw [g33, hgl 23 (by decide)]) (by rw [g34, hgl 21 (by decide)]))
        (cov_win (fun a h => covered_all (fun _ _ => rfl) hcv0 h) hE8 hrt hq hW fun _ h => h)
        ⟨⟨hm.df.trans hbase.df, by rw [hgl 22 (by decide)]; exact hbase.g22,
            by rw [hgl 23 (by decide)]; exact hbase.g23, by rw [hgl 24 (by decide)]; exact hbase.g24,
            by rw [hgl 25 (by decide)]; exact hbase.g25, by rw [hgl 26 (by decide)]; exact hbase.g26⟩,
          by rw [hgl 21 (by decide)]; exact hP.a0, ⟨σ', by rw [hgl 21 (by decide)]; exact hrt1⟩,
          by rw [h31]; exact hlt, by rw [hgl 21 (by decide)]; exact hwin'.win⟩
    refine .done _ (.inr ⟨3, _, hB, ?_⟩)
    simp only [μ]
    rw [h31]
    exact ph_loop 3 (by omega) (by omega)
  · -- the second `malloc`
    have hm : Match E wOneA.S1 st1.data := hm
    have hpc : Stop.Ok E k st1 (.call "malloc" 135) := hpc
    exact (mallocB he hρ oneA_rs oneA_labels rfl hA hbase (by omega) hP.a0 hrt hwin hm hpc hokC
      hcvC hrspC hrdiC).monoR fun st2 ⟨g', h⟩ => .inr ⟨4, g', h, by simp only [μ]; exact ph_lt0 (by decide) (by decide) _⟩

end

end ProverX64V3Clmul.Execute.SegRun.Own
