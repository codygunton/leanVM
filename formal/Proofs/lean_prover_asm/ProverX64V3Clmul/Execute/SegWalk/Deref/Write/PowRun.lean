module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.PowSteps
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Run
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.Cert

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64), the write: from its entry to `put`'s

From the write's entry (`ent`, 6503) the mode's dispatch, then for `Pc` and `Fp` `g_note(k)` and
`g_pow(k)` (`PowSteps`'s steps along `Walks`' walks) to `put`'s entry (`pcOut`, `fpOut`) with
`POut`, or `Cell`'s entry (`cellEnt`) with the entry's facts:

- `KSyms` for each mode's `k` (`kPc`, `kPc'`, `kFp`): `pc + 2` in RBP, `fp` at `64(%rsp)`;
- `pc_cov`, `fp_cov`: from the product's cut, the insert, the cover test again, the product;
- `ent_run`: the dispatch.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.Write

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH covers_iff)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (Gh PF Stepped gE retOk_of trunc_eval)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Semantics (DerefMode)

@[expose] public section

/-- The mode byte's test against `b`. -/
def modeT (b : Nat) : SBool :=
  SBool.cmp .eq .W32 (.un (.zext .W8) .W32 (.un (.bytes 0 1) .W64 (.var 55))) (.lit b)

/-- The cover test `k / 64 < strides.len()`. -/
def covT (kHi : Sym) : SBool := SBool.cmp .ult .W64 kHi (.var 57)

end

public section

variable [Host] {E : RunCfg} {k : Nat} {W : WCtx}

/-! ## The cuts' RSP -/

omit [Host] in
theorem rsp_cuts : ent.S.reg .rsp = some (.ptr 0 8) ∧ pcCov.S.reg .rsp = some (.ptr 0 8) ∧
    pcIns.S.reg .rsp = some (.ptr 0 8) ∧ pcPow.S.reg .rsp = some (.ptr 0 8) ∧
    fpCov.S.reg .rsp = some (.ptr 0 8) ∧ fpIns.S.reg .rsp = some (.ptr 0 8) ∧
    fpPow.S.reg .rsp = some (.ptr 0 8) := by decide +kernel

/-! ## The tests' values -/

omit [Host] in
theorem mode1_eval [Kraken.Labels] {env : Env} (hg : Gh (px W) env.vars) :
    (modeT 1).eval env = decide (W.mode = .pc) := by
  show CmpOp.apply .eq .W32 (UnOp.apply (.zext .W8) .W32 (UnOp.apply (.bytes 0 1) .W64
    (env.vars 55))) (BitVec.ofNat 64 1) = _
  rw [(wgh hg).mode]
  generalize W.mode = md
  cases md <;> rfl

omit [Host] in
theorem mode2_eval [Kraken.Labels] {env : Env} (hg : Gh (px W) env.vars) :
    (modeT 2).eval env = decide (W.mode = .fp) := by
  show CmpOp.apply .eq .W32 (UnOp.apply (.zext .W8) .W32 (UnOp.apply (.bytes 0 1) .W64
    (env.vars 55))) (BitVec.ofNat 64 2) = _
  rw [(wgh hg).mode]
  generalize W.mode = md
  cases md <;> rfl

/-- The strides' count is a word. -/
theorem ns_lt (H : WPre W) : W.s.mem.g.strides.size < 2 ^ 64 := by
  have := FrameAddress.wordAt_lt H.on.held.gpow.1.2.2.1
  simpa using this

/-- **The cover test** under the write's ghosts. -/
theorem covT_eval (H : WPre W) {j : Nat} {kHi kLo : Sym} (hK : KSyms W j kHi kLo)
    (hj : j < 2 ^ 32) {env : Env} (hg : Gh (px W) env.vars) :
    (covT kHi).eval env = W.s.mem.g.covers j := by
  rw [covT, cover_eval (hK.hi env hg) (by omega) (wgh hg).ns (ns_lt H)]
  cases h : W.s.mem.g.covers j
  · exact decide_eq_false fun h' ↦ absurd ((covers_iff _ _).2 h') (by rw [h]; decide)
  · exact decide_eq_true ((covers_iff _ _).1 h)

/-! ## Each mode's `k` -/

omit [Host] in
theorem kPc [Kraken.Labels] (hpc2 : W.c.pc + 2 < 2 ^ 32) :
    KSyms W (W.c.pc + 2) kHiPc kLoPc where
  hi env hg := shr64_eval (wgh hg).pc2 (by omega)
  lo env hg := andT_eval (wgh hg).pc2 (by omega)

omit [Host] in
theorem kPc' [Kraken.Labels] (hpc2 : W.c.pc + 2 < 2 ^ 32) :
    KSyms W (W.c.pc + 2) kHiPc kLoPc' where
  hi env hg := shr64_eval (wgh hg).pc2 (by omega)
  lo env hg := and64_eval (wgh hg).pc2 (by omega)

theorem kFp (H : WPre W) : KSyms W W.c.fp kHiFp kLoFp where
  hi env hg := shrT_eval (wgh hg).fp (fp_lt H)
  lo env hg := and64_eval (wgh hg).fp (by have := fp_lt H; omega)

/-! ## From the product's cut to `put`'s entry -/

/-- **`Pc`'s `k` covered**: the insert, the cover test again, the product, to `put`'s entry. -/
theorem pc_cov (hR : E.Ok) (hF : E.Full) (hI : HIn E (pctx W)) (hp : Placed code k) (hcs : CacheSound W.s) (hCi : CacheInsertE E W.c.rt W.c.S) (H : WPre W)
    (hpc2 : W.c.pc + 2 < 2 ^ 32) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k W.m 8 (Out (pctx W)) NoH pcCov (PCov W (W.c.pc + 2)) g st) :
    Eventually E.tr
      (fun st ↦ AtW k W pcOut (POut W (W.c.pc + 2)) st ∨ E.Stp st) st := by
  have ⟨⟨hg0, _⟩, hcv0, h59, h60⟩ := hA.p
  refine At2.walkE hR hp hA (cutCov hR hI H rfl rfl hg0 hcv0 h59 h60 _) wPC ⟨retOk_of (A := pcCov) rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  refine (ins_step (A := pcCov) (B := pcIns) hF hI H hcs hCi hpc2 rfl rfl rfl rsp_cuts.2.1 rfl rfl rfl hA hm hpc rfl rfl ok_PC.1 ok_PC.2.1
    ok_PC.2.2.1 ok_PC.2.2.2.1 ok_PC.2.2.2.2.1 ok_PC.2.2.2.2.2.1
    (fun env hg ↦ trunc_eval (wgh hg).pc2 hpc2) ok_PC.2.2.2.2.2.2).bindR fun st2 h ↦ ?_
  rcases h with ⟨g2, hB⟩ | h
  · obtain ⟨⟨hg2, -, -⟩, hcv, -⟩ := hB.p
    refine At2.walkE hR hp hB (cutW hR hI rfl rfl hg2 _) wPI ⟨trivial, trivial, trivial⟩
      ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, fun st3 ⟨_, hcd, _⟩ ↦ ?_, trivial⟩
    · obtain ⟨g3, hC⟩ := pow_step (A := pcIns) (B := pcPow) H (kPc' hpc2) hpc2 rfl rsp_cuts.2.2.1 rfl rfl rfl rfl rfl hB hm3 hpc3
        ok_PI.1 ok_PI.2
      have ⟨⟨⟨hg3, _⟩, _⟩, h59, h60⟩ := hC.p
      refine At2.walkE hR hp hC (cutCov hR hI H rfl rfl hg3 hcv h59 h60 _) wPP ⟨trivial, trivial⟩ ⟨fun st4 ⟨hm4, _, hpc4⟩ ↦ ?_, trivial⟩
      exact .done _ (.inl (out_step (A := pcPow) (B := pcOut) H rfl rfl rsp_cuts.2.2.2.1 rfl rfl rfl hC hm4 hpc4 ok_PP.1 ok_PP.2.1))
    · have h : (covT kHiPc).eval (pcIns.envAt k g2 st2.data) = false := hcd.1
      rw [covT_eval H (kPc' hpc2) hpc2 hg2, hcv] at h
      exact absurd h (by decide)
  · exact .done _ (.inr h)

/-- **`Fp`'s `k` covered**: the insert, the cover test again, the product, to `put`'s entry. -/
theorem fp_cov (hR : E.Ok) (hF : E.Full) (hI : HIn E (pctx W)) (hp : Placed code k) (hcs : CacheSound W.s) (hCi : CacheInsertE E W.c.rt W.c.S) (H : WPre W)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k W.m 8 (Out (pctx W)) NoH fpCov (PCov W W.c.fp) g st) :
    Eventually E.tr (fun st ↦ AtW k W fpOut (POut W W.c.fp) st ∨ E.Stp st) st := by
  have hfp := fp_lt H
  have ⟨⟨hg0, _⟩, hcv0, h59, h60⟩ := hA.p
  refine At2.walkE hR hp hA (cutCov hR hI H rfl rfl hg0 hcv0 h59 h60 _) wFC ⟨retOk_of (A := fpCov) rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  refine (ins_step (A := fpCov) (B := fpIns) hF hI H hcs hCi hfp rfl rfl rfl rsp_cuts.2.2.2.2.1 rfl rfl rfl hA hm hpc rfl rfl ok_FC.1 ok_FC.2.1
    ok_FC.2.2.1 ok_FC.2.2.2.1 ok_FC.2.2.2.2.1 ok_FC.2.2.2.2.2.1
    (fun env hg ↦ ?_) ok_FC.2.2.2.2.2.2).bindR fun st2 h ↦ ?_
  · show UnOp.apply (.bytes 0 4) .W64 (env.vars 53) = _
    rw [(wgh hg).fp]
    apply BitVec.eq_of_toNat_eq
    simp only [UnOp.apply, NativeRustcX64.Sym.bytesOf, BitVec.toNat_ofNat]
    omega
  rcases h with ⟨g2, hB⟩ | h
  · obtain ⟨⟨hg2, -, -⟩, hcv, -⟩ := hB.p
    refine At2.walkE hR hp hB (cutW hR hI rfl rfl hg2 _) wFI ⟨trivial, trivial, trivial⟩
      ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, fun st3 ⟨_, hcd, _⟩ ↦ ?_, trivial⟩
    · obtain ⟨g3, hC⟩ := pow_step (A := fpIns) (B := fpPow) H (kFp H) hfp rfl rsp_cuts.2.2.2.2.2.1 rfl rfl rfl rfl rfl hB hm3 hpc3
        ok_FI.1 ok_FI.2
      have ⟨⟨⟨hg3, _⟩, _⟩, h59, h60⟩ := hC.p
      refine At2.walkE hR hp hC (cutCov hR hI H rfl rfl hg3 hcv h59 h60 _) wFP ⟨trivial, trivial⟩ ⟨fun st4 ⟨hm4, _, hpc4⟩ ↦ ?_, trivial⟩
      exact .done _ (.inl (out_step (A := fpPow) (B := fpOut) H rfl rfl rsp_cuts.2.2.2.2.2.2 rfl rfl rfl hC hm4 hpc4 ok_FP.1 ok_FP.2.1))
    · have h : (covT kHiFp).eval (fpIns.envAt k g2 st2.data) = false := hcd.1
      rw [covT_eval H (kFp H) hfp hg2, hcv] at h
      exact absurd h (by decide)
  · exact .done _ (.inr h)

/-! ## The dispatch -/

/-- **From the write's entry**: `Pc`'s and `Fp`'s `g_note(k)`, `g_pow(k)` to `put`'s entry with
`POut`, or `Cell`'s entry with the entry's facts, or a stop entry. -/
theorem ent_run (hR : E.Ok) (hF : E.Full) (hI : HIn E (pctx W)) (hp : Placed code k) (hcs : CacheSound W.s) (hCi : CacheInsertE E W.c.rt W.c.S) (H : WPre W)
    (hpc2 : W.c.pc + 2 < 2 ^ 32) :
    Eventually E.tr
      (fun st ↦ (W.mode = .pc ∧ AtW k W pcOut (POut W (W.c.pc + 2)) st) ∨
        (W.mode = .fp ∧ AtW k W fpOut (POut W W.c.fp) st) ∨
        (W.mode = .cell ∧ AtW k W cellEnt (PEnt W) st) ∨ E.Stp st)
      ⟨W.m, Host.addrOf (k + 6503)⟩ := by
  have hA := ent_at (k := k) H
  have hg : Gh (px W) (ent.envAt k (gE (px W)) W.m).vars := gE_gh H
  have hfp := fp_lt H
  have hlim : ∀ q ∈ lim24, q.1 = 0 ∧ 32 ≤ q.2.1 ∧ q.2.2 ≤ 40 := by decide
  have m1 := mode1_eval hg
  have m2 := mode2_eval hg
  have cP := covT_eval H (kPc hpc2) hpc2 hg
  have cF := covT_eval H (kFp H) hfp hg
  refine At2.walkE hR hp hA (cutW hR hI rfl rfl hg _) wE ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨_, hcd, _⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨_, hcd, _⟩ ↦ ?_,
      fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · -- `Fp`, `k` not covered: the segment given up
    have h1 : (!(covT kHiFp).eval (ent.envAt k (gE (px W)) W.m)) = true := hcd.1
    have h3 : (modeT 2).eval (ent.envAt k (gE (px W)) W.m) = true := hcd.2.2.1
    rw [cF] at h1
    rw [m2] at h3
    refine .done _ (.inr (.inl ⟨of_decide_eq_true h3, abandon_step (A := ent) (B := fpOut) H (by simpa using h1) rfl
      rsp_cuts.1 rfl rfl rfl hA hm hpc ok_EFpOut.1 ok_EFpOut.2.1 ok_EFpOut.2.2 hlim⟩))
  · have h1 : (!(covT kHiFp).eval (ent.envAt k (gE (px W)) W.m)) = false := hcd.1
    have h2 : (!(covT kHiFp).eval (ent.envAt k (gE (px W)) W.m)) = true := hcd.2.1
    exact absurd (h1.symm.trans h2) (by decide)
  · -- `Fp`, `k` covered
    have h1 : (!(covT kHiFp).eval (ent.envAt k (gE (px W)) W.m)) = false := hcd.1
    have h3 : (modeT 2).eval (ent.envAt k (gE (px W)) W.m) = true := hcd.2.1
    rw [cF] at h1
    rw [m2] at h3
    obtain ⟨g', hC⟩ := cov_step (A := ent) (B := fpCov) H (kFp H) hfp (by simpa using h1) rfl rsp_cuts.1 rfl rfl rfl rfl rfl hA
      hm hpc ok_EFp.1 ok_EFp.2 hlim
    exact (fp_cov hR hF hI hp hcs hCi H hC).monoR fun _ h ↦
      h.elim (fun h ↦ .inr (.inl ⟨of_decide_eq_true h3, h⟩)) fun h ↦ .inr (.inr (.inr h))
  · -- `Cell`
    have h1 : (!(modeT 1).eval (ent.envAt k (gE (px W)) W.m)) = true := hcd.1
    have h2 : (modeT 2).eval (ent.envAt k (gE (px W)) W.m) = false := hcd.2.1
    rw [m1] at h1
    rw [m2] at h2
    have hc : W.mode = .cell := by
      revert h1 h2
      generalize W.mode = md
      cases md <;> decide
    obtain ⟨hg0, hdf, hst⟩ := hA.p
    have hg' := gh_over (k := k) (B := ent) (σ := []) (by simp) hg0 (d := W.m)
    refine .done _ (.inr (.inr (.inl ⟨hc, _, w_leaf (A := ent) (B := cellEnt) H rfl (.inl rfl) hA hm hpc ok_ECell.1
      ok_ECell.2 hg' (fun q hq ↦ by cases hq) ⟨hg', hm.df.trans hdf,
        stepped_lim H (rest := []) rfl rsp_cuts.1 hA hg0 hst rfl hm
          (FrameAddress.edgeOk2_lim ok_ECell.1) hlim⟩⟩)))
  · -- `Pc`, `k` not covered: the segment given up
    have h1 : (!(covT kHiPc).eval (ent.envAt k (gE (px W)) W.m)) = true := hcd.1
    have h3 : (!(modeT 1).eval (ent.envAt k (gE (px W)) W.m)) = false := hcd.2.2.1
    rw [cP] at h1
    rw [m1] at h3
    refine .done _ (.inl ⟨by simpa using h3, abandon_step (A := ent) (B := pcOut) H (by simpa using h1) rfl
      rsp_cuts.1 rfl rfl rfl hA hm hpc ok_EPcOut.1 ok_EPcOut.2.1 ok_EPcOut.2.2 hlim⟩)
  · have h1 : (!(covT kHiPc).eval (ent.envAt k (gE (px W)) W.m)) = false := hcd.1
    have h2 : (!(covT kHiPc).eval (ent.envAt k (gE (px W)) W.m)) = true := hcd.2.1
    exact absurd (h1.symm.trans h2) (by decide)
  · -- `Pc`, `k` covered
    have h1 : (!(covT kHiPc).eval (ent.envAt k (gE (px W)) W.m)) = false := hcd.1
    have h3 : (!(modeT 1).eval (ent.envAt k (gE (px W)) W.m)) = false := hcd.2.1
    rw [cP] at h1
    rw [m1] at h3
    obtain ⟨g', hC⟩ := cov_step (A := ent) (B := pcCov) H (kPc hpc2) hpc2 (by simpa using h1) rfl rsp_cuts.1 rfl rfl rfl rfl
      rfl hA hm hpc ok_EPc.1 ok_EPc.2 hlim
    exact (pc_cov hR hF hI hp hcs hCi H hpc2 hC).monoR fun _ h ↦
      h.elim (fun h ↦ .inl ⟨by simpa using h3, h⟩) fun h ↦ .inr (.inr (.inr h))

end

end ProverX64V3Clmul.Execute.SegWalk.Deref.Write
