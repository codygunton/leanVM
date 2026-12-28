module

public import ProverX64V3Clmul.Execute.SegWalk.HintRun
public import ProverX64V3Clmul.Execute.SegWalk.BitDecomposeExp.Obs.Head

/-!
# `walk::<Segment>`'s `BitDecomposeExp` handler (x86-64), from the observe done

From the observe done (`obs`, the word `w` in ghosts `24` to `26`): `w` not in `K` (`errK`,
`NotInK`, the error exit 10190), else the hint read again (`hintD`) and `bounded_dlog(848(%rsp),
w.c0, nbits)` (`ObsKit.dlog_leaf`); no logarithm (`errD`, `NotAGPower`, the error exit 10233), else
the hint again (`hintH`) and the bits' base (`hintH_run`).

- `k_eq_zero`, `notK_eval`, `tagD_eval`: the code's tests of `in_k` and of `bounded_dlog`'s tag;
- `errK_done`, `errD_done`: from `errK`, `errD` to the error exits 10190, 10233;
- `afterDlog_run`, `hintD_run`, `obs_run`: from `bounded_dlog`'s return, from its call, from the
  observe done: the handler's end (`Done`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.BitDecomposeExp.Obs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH toNat_ofNat_lt)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF LPre hintF_leaf lookup_none)
open ProverX64V3Clmul.Execute.SegWalk.PutEach (kept)
open ProverX64V3Clmul.Execute.SegWalk.GetKit (OW OD so sl so_seg_own)
open ProverX64V3Clmul.Execute.SegWalk.ObsKit (Done err_done hint_val gOf_nk frame_edge err_leafG
  err_exit PDL)
open ProverAsm.Model.Execute (Fault maxCells inK)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Prover (Exec.BitsDest)
open LeanVM.Parameters (K E)

public section

/-! ## The tests -/

/-- A `K` word is `0` when its lane is. -/
theorem k_eq_zero {x : K} : x = 0 ↔ x.lane.toNat = 0 := by
  constructor
  · rintro rfl; rfl
  · intro h
    cases x with
    | ofLane l =>
      have : l = 0 := UInt64.toNat_inj.mp h
      subst this; rfl

section
variable [Kraken.Labels] {env : Env}

/-- **`in_k`'s test**: the word's high lanes (ghosts `25`, `26`) not both `0`. -/
theorem notK_eval {v : E} (h25 : env.vars 25 = v.c1.lane.toBitVec)
    (h26 : env.vars 26 = v.c2.lane.toBitVec) :
    (SBool.cmp .eq .W64 (.bin .or .W64 (.var 26) (.var 25)) (.lit 0)).not.eval env =
      !decide (v.c1 = 0 ∧ v.c2 = 0) := by
  show (!CmpOp.apply .eq .W64 (BinOp.apply .or .W64 (env.vars 26) (env.vars 25))
    (BitVec.ofNat 64 0)) = _
  rw [h25, h26]
  have key : (v.c2.lane.toBitVec ||| v.c1.lane.toBitVec == BitVec.ofNat 64 0) =
      decide (v.c1 = 0 ∧ v.c2 = 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, k_eq_zero, k_eq_zero]
    constructor
    · intro e
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_or, BitVec.toNat_ofNat, Nat.zero_mod, Nat.or_eq_zero_iff] at this
      exact ⟨this.2, this.1⟩
    · rintro ⟨e1, e2⟩
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_or, show v.c2.lane.toBitVec.toNat = 0 from e2,
        show v.c1.lane.toBitVec.toNat = 0 from e1]
      rfl
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, key]

/-- **`bounded_dlog`'s tag** (ghost `27`, `1` for `Some`): its low bit clear for `None`. -/
theorem tagD_eval {r : Option Nat} (h : (env.vars 27).toNat = if r.isSome then 1 else 0) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.un (.bytes 0 1) .W64 (.var 27)) (.lit 1)) (.lit 0)).eval
      env = r.isNone := by
  have h' : env.vars 27 = BitVec.ofNat 64 (if r.isSome then 1 else 0) := by
    apply BitVec.eq_of_toNat_eq
    rw [h, BitVec.toNat_ofNat]
    split <;> rfl
  show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (UnOp.apply (.bytes 0 1) .W64 (env.vars 27))
    (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = _
  rw [h']
  cases r <;> simp only [Option.isSome_some, Option.isSome_none, Option.isNone_some,
    Option.isNone_none, Bool.false_eq_true, ↓reduceIte] <;> decide

end

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} {value nbits : Nat} {bits : Exec.BitsDest}

local notation "XX" => X c value bits nbits
local notation "RES" => bitDecomposeExpM c.fp value bits nbits c.s

/-! ## `NotInK`, `NotAGPower` -/

/-- **From `errK`** (the word not in `K`), the model's fault: `ExecError::new`, then the error exit
10190, or a stop entry. -/
theorem errK_done (T : TCtx ρ k c value bits nbits) {f : Fault} (hres : RES = .error f)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH errK (PF XX fr (so XX) fun _ ↦ True) g st) :
    Eventually ρ.tr (Done ρ k c (fw c) RES) st := by
  have hP := hA.p
  obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrcx, hrsi⟩ := ok_errK
  refine T.hp.walk hA (run_cut T.hp hA.p) wErrK ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  refine (err_leafG T.hp.ok T.hp.full T.hp.hin (os := []) (tag := 2) T.hE T.H.toPieceCore T.L.frIn (A := errK)
    (B := afterErrK) (restA := []) rfl rfl rfl hA hP so_seg_own (ObsKit.rs_none rfl)
    (ObsKit.ogh hP.1).prog hm hpc hok hlim (by decide) hcov hrsp hrdi hrcx hrsi ok_errK_tag rfl
    (by decide) (by decide) rfl rfl rfl (by decide)).bindR fun st2 h2 ↦ ?_
  rcases h2 with h2 | h2
  · exact T.hp.walk h2 (run_cut T.hp h2.p) wAfterErrK ⟨trivial, trivial⟩ ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ .done _
      (err_done (by decide) (by decide) hpc3 hres so_rows
        (err_exit (fwRs := fwRs) (A := afterErrK) (E := exitErrK) T.H.toHFrame h2 hm3 hpc3
          ok_afterErrK.1 ok_afterErrK.2 rfl rfl rfl rfl rfl dirty_ok).2), trivial⟩
  · exact .done _ (.inr (.inr h2))

/-- **From `errD`** (no logarithm), the model's fault: `ExecError::new`, then the error exit
10233, or a stop entry. -/
theorem errD_done (T : TCtx ρ k c value bits nbits) {f : Fault} (hres : RES = .error f)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH errD (PF XX fr (so XX) fun _ ↦ True) g st) :
    Eventually ρ.tr (Done ρ k c (fw c) RES) st := by
  have hP := hA.p
  obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrcx, hrsi, htg⟩ := ok_errD
  refine T.hp.walk hA (run_cut T.hp hA.p) wErrD ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  refine (err_leafG T.hp.ok T.hp.full T.hp.hin (os := []) (tag := 3) T.hE T.H.toPieceCore T.L.frIn (A := errD)
    (B := afterErrD) (restA := []) rfl rfl rfl hA hP so_seg_own (ObsKit.rs_none rfl)
    (ObsKit.ogh hP.1).prog hm hpc hok hlim (by decide) hcov hrsp hrdi hrcx hrsi htg rfl
    (by decide) (by decide) rfl rfl rfl (by decide)).bindR fun st2 h2 ↦ ?_
  rcases h2 with h2 | h2
  · exact T.hp.walk h2 (run_cut T.hp h2.p) wAfterErrD ⟨trivial, trivial⟩ ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ .done _
      (err_done (by decide) (by decide) hpc3 hres so_rows
        (err_exit (fwRs := fwRs) (A := afterErrD) (E := exitErrD) T.H.toHFrame h2 hm3 hpc3
          ok_afterErrD.1 ok_afterErrD.2 rfl rfl rfl rfl rfl dirty_ok).2), trivial⟩
  · exact .done _ (.inr (.inr h2))

/-! ## `bounded_dlog` -/

/-- **Back from `bounded_dlog`** of the word's first lane: no logarithm, the error exit 10233;
else the hint read again with the logarithm, then the bits' base. -/
theorem afterDlog_run (T : TCtx ρ k c value bits nbits)
    (hk : inK (c.s.observe (c.fp + value)).1.word = .ok (sl XX).1.word.c0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH afterDlog (PDL XX fr (so XX) (sl XX).1.word.c0 nbits) g st) :
    Eventually ρ.tr (Done ρ k c (fw c) RES) st := by
  obtain ⟨hPF, h27, hval⟩ := hA.p
  rw [dlog_eq _ T.hnb] at h27 hval
  have htd := tagD_eval (env := afterDlog.envAt k g st.data) h27
  refine T.hp.walk hA (run_cut T.hp hA.p) wAfterDlog ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_,
    fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · -- No logarithm: `NotAGPower`.
    have h : (SBool.cmp .eq .W8 (.bin .and .W8 (.un (.bytes 0 1) .W64 (.var 27)) (.lit 1))
      (.lit 0)).eval (afterDlog.envAt k g st.data) = true := hcd.1
    rw [htd] at h
    have hres := bde_noLog (bits := bits) T.ht hk (Option.isNone_iff_eq_none.mp h)
    exact errD_done T hres (frame_edge (B := errD) (σ := []) (P' := PF XX fr (so XX) fun _ ↦ True)
      T.L rfl rfl ⟨rfl, rfl, rfl⟩ rfl hA (fun h ↦ h.1) so_seg_own
      (lookup_none (ks := []) rfl (by decide)) ok_dlogErrD.1
      (by rw [List.append_nil]; exact ok_dlogErrD.2) (by decide) hm hpc id)
  · -- The logarithm `n`: the hint again.
    have h : (SBool.cmp .eq .W8 (.bin .and .W8 (.un (.bytes 0 1) .W64 (.var 27)) (.lit 1))
      (.lit 0)).eval (afterDlog.envAt k g st.data) = false := hcd.1
    rw [htd] at h
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (by simpa using h)
    have hN := hval n hn
    exact hintH_run T (dlog_lt T.hnb hn) hk hn (hintF_leaf (B := hintH) (σ := []) (j := 50)
      (n := 24) (P' := fun g m ↦ PF XX fr (so XX) (fun _ ↦ True) g m ∧ NF n g) T.L
      T.H.toHandlerPre (restA := []) rfl rfl ⟨rfl, rfl, rfl⟩ (by decide) rfl rfl hA
      (fun h ↦ h.1) so_seg_own (lookup_none (ks := []) rfl (by decide))
      (by rw [gOf_nk rfl]; exact (ObsKit.ogh hPF.1).q) ok_dlogHintH.1 ok_dlogHintH.2 (by decide)
      hm hpc fun h ↦ ⟨h, by rw [gOf_nk (i := 28) rfl]; exact hN.1,
        by rw [gOf_nk (i := 29) rfl]; exact hN.2⟩)

/-- **From the hint read again after the observe** (`hintD`), the word in `K`: `bounded_dlog`,
then the handler's end. -/
theorem hintD_run (T : TCtx ρ k c value bits nbits)
    (hk : inK (c.s.observe (c.fp + value)).1.word = .ok (sl XX).1.word.c0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH hintD (OD XX fr) g st) :
    Eventually ρ.tr (Done ρ k c (fw c) RES) st := by
  obtain ⟨hPF, hw⟩ := hA.p
  have hg := hPF.1
  have ho := ObsKit.ogh hg
  have h8 := hint_val T.H.toHandlerPre (B := hintD) rfl hdirty hA hg.base hg.sa ho.q T.w8
    (by decide)
  have hnb := T.nb32
  obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrsi, hrdx⟩ := ok_dlog
  refine T.hp.walk hA (On.hintC hg ho.q T.hp rfl (by decide) _) wHintD ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  refine (ObsKit.dlog_leaf T.hp.ok T.hp.full T.hp.hin T.hD T.L (A := hintD) (B := afterDlog) (restA := [(50, 24)]) rfl
    rfl rfl ⟨rfl, rfl, rfl⟩ rfl hA hPF so_seg_own soAt_ranges (ObsKit.hint_mapped T.H.toHandlerPre rfl ho.q)
    (j := 856) (by decide) (by decide) ⟨64, by decide, by decide⟩
    (lookup_none (ks := []) rfl (by decide)) hok hlim hcov hrsp hrdi hrsi hrdx
    (x := (sl XX).1.word.c0) (nbits := nbits) ?_ ?_ hm hpc (R := fun _ ↦ True)
    fun _ ↦ trivial).bindR fun st2 h2 ↦ ?_
  · show (⟨UInt64.ofBitVec (g 24)⟩ : K) = _
    rw [hw.1]
  · show (((hintD.envAt k g st.data).load 2 8 4).setWidth 32).toNat = nbits
    rw [h8, BitVec.toNat_setWidth, toNat_ofNat_lt (by omega)]
    exact Nat.mod_eq_of_lt hnb
  · rcases h2 with h2 | h2
    · exact afterDlog_run T hk (PutKit.at2_withP h2 h2.p.1)
    · exact .done _ (.inr (.inr h2))

/-! ## From the observe done -/

/-- **From the observe done** (`obs`): `NotInK` and the error exit 10190, or `bounded_dlog` and
the rest; the handler's end. -/
theorem obs_run (T : TCtx ρ k c value bits nbits) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH obs (OD XX fr) g st) :
    Eventually ρ.tr (Done ρ k c (fw c) RES) st := by
  obtain ⟨hPF, hw⟩ := hA.p
  have hk := notK_eval (env := obs.envAt k g st.data) hw.2.1 hw.2.2
  refine T.hp.walk hA (run_cut T.hp hA.p) wObs ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_,
    fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · -- `NotInK`.
    have h : (SBool.cmp .eq .W64 (.bin .or .W64 (.var 26) (.var 25)) (.lit 0)).not.eval
      (obs.envAt k g st.data) = true := hcd.1
    rw [hk] at h
    have hnk : ¬ ((sl XX).1.word.c1 = 0 ∧ (sl XX).1.word.c2 = 0) := fun hc ↦ by
      simp [hc] at h
    exact errK_done T (bde_inK_err T.ht ((congrArg inK word_eq).trans (inK_err hnk)))
      (frame_edge (B := errK) (σ := []) (P' := PF XX fr (so XX) fun _ ↦ True) T.L rfl rfl
        ⟨rfl, rfl, rfl⟩ rfl hA (fun h ↦ h.1) so_seg_own (lookup_none (ks := []) rfl (by decide))
        ok_obsErrK.1 (by rw [List.append_nil]; exact ok_obsErrK.2) (by decide) hm hpc id)
  · -- In `K`: the hint again, `bounded_dlog`.
    have h : (SBool.cmp .eq .W64 (.bin .or .W64 (.var 26) (.var 25)) (.lit 0)).not.eval
      (obs.envAt k g st.data) = false := hcd.1
    rw [hk] at h
    have hkk : (sl XX).1.word.c1 = 0 ∧ (sl XX).1.word.c2 = 0 := by simpa using h
    exact hintD_run T ((congrArg inK word_eq).trans (inK_ok hkk))
      (hintF_leaf (B := hintD) (σ := []) (j := 50) (n := 24) (P' := OD XX fr) T.L
        T.H.toHandlerPre (restA := []) rfl rfl ⟨rfl, rfl, rfl⟩ (by decide) rfl rfl hA
        (fun h ↦ h.1) so_seg_own (lookup_none (ks := []) rfl (by decide))
        (by rw [gOf_nk rfl]; exact (ObsKit.ogh hPF.1).q) ok_obsHintD.1
        (by rw [List.append_nil]; exact ok_obsHintD.2) (by decide) hm hpc
        fun h ↦ ⟨h, hw.over ⟨rfl, rfl, rfl⟩ rfl⟩)

end

end ProverX64V3Clmul.Execute.SegWalk.BitDecomposeExp.Obs
