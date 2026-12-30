module

public import ProverX64V3Clmul.Execute.SegWalk.HintRun
public import ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Start.Cell
public import ProverX64V3Clmul.Execute.SegWalk.PowKit
public import ProverX64V3Clmul.Execute.SegWalk.CellsKit.Arith
import ProverX64V3Clmul.Execute.SegWalk.BitDecomposeExp.Obs.Tail
import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Observe

/-!
# `walk::<Segment>`'s `DigitDecomposeExp` handler (x86-64), the start: the run

From the hint read again after the value's logarithm `n` (`Obs.AtS`, 3421) to the digits' base
(`AtB`, 3949) with the first digit's bit `st` (`startOf`) and the machine after it, or the
handler's end (`Done`):

- no start cell: `st = start`, the observe's machine;
- the start cell `fp + start_cell` past `MAX_CELLS`: `ExecError::new` (`OutOfMemory`), the error
  exit 9593;
- else its observe (`Start.obs_done`, over the value's observe's machine), its word not in `K`
  (`NotInK`, the error exit 10190), no logarithm below `2^7` (`NotAGPower`, the error exit 10233),
  or the logarithm `st` in EBP.

- `AtB`: at the digits' base;
- `gh_to2`, `gh_back`: the ghosts between `Obs`'s piece and the second observe's;
- `start_run`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Start

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH toNat_ofNat_lt wordAt_lt niche_ne)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF LPre lookup_none)
open ProverX64V3Clmul.Execute.SegWalk.PutEach (kept)
open ProverX64V3Clmul.Execute.SegWalk.GetKit (slAt soAt ODAt OWAt so sl so_seg_own observe_fst)
open ProverX64V3Clmul.Execute.SegWalk.ObsKit (Done err_done hint_val gOf_nk frame_edge err_leafG
  err_exit PDL)
open ProverX64V3Clmul.Execute.SegWalk.BitDecomposeExp (inK_ok inK_err dlog_eq)
open ProverX64V3Clmul.Execute.SegWalk.BitDecomposeExp.Obs (notK_eval tagD_eval)
open ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Obs (DHint X fs fr TCtx NF AtS res
  startTag hintS exitErr errRes dirty_ok hdirty so_rows cellT_eval rg)
open ProverAsm.Model.Execute (Fault maxCells inK)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Prover (Exec.BitsDest)
open LeanVM.Parameters (K E)

@[expose] public section

/-- **At the digits' base** (`bitsC`, 3949): the machine `s1` after the start, the value's
logarithm `n`'s lanes in ghosts `18`, `19`, the first digit's bit `st` (EBP) in ghost `24`. -/
def AtB [Host] (k : Nat) (c : HCtx) (y : DHint) (n st : Nat) (s1 : SegMem GPow)
    (m : MachineState) : Prop :=
  ∃ g, At2 k c.m0 8 (Out c) NoH bitsC (fun g d ↦ PF (X c y) fr s1 (fun _ ↦ True) g d ∧ NF n g ∧
    g 24 = BitVec.ofNat 64 st) g m

end

public section

variable {c : HCtx} {y : DHint} {t n : Nat}

/-- **To the second observe's ghosts** from `Obs`'s: the cell (`33`), the logarithm's lanes
(`70`, `71`) new, the rest kept. -/
theorem gh_to2 {g g' : Nat → BitVec 64} (hg : Gh (X c y) g) (hN : NF n g)
    (hk : ∀ j, j ≠ 33 → j ≠ 70 → j ≠ 71 → g' j = g j) (h33 : g' 33 = BitVec.ofNat 64 t)
    (h70 : g' 70 = g 18) (h71 : g' 71 = g 19) : Gh (X2 c y t n) g' where
  base := (hk 17 (by decide) (by decide) (by decide)).trans hg.base
  sa := (hk 20 (by decide) (by decide) (by decide)).trans hg.sa
  v0 := (hk 30 (by decide) (by decide) (by decide)).trans hg.v0
  v1 := (hk 31 (by decide) (by decide) (by decide)).trans hg.v1
  v2 := (hk 32 (by decide) (by decide) (by decide)).trans hg.v2
  t := h33
  own0 := (hk 40 (by decide) (by decide) (by decide)).trans hg.own0
  own1 := (hk 41 (by decide) (by decide) (by decide)).trans hg.own1
  own2 := (hk 42 (by decide) (by decide) (by decide)).trans hg.own2
  own3 := (hk 43 (by decide) (by decide) (by decide)).trans hg.own3
  used := (hk 44 (by decide) (by decide) (by decide)).trans hg.used
  pgt := (hk 45 (by decide) (by decide) (by decide)).trans hg.pgt
  n := (hk 46 (by decide) (by decide) (by decide)).trans hg.n
  ex p hp := by
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨h1, h2⟩ := obsEx_keys hp
      exact (hk _ (by omega) (by omega) (by omega)).trans (hg.ex p hp)
    · simp only [nEx, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · show g' 70 = _
        rw [h70]
        exact BitVec.eq_of_toNat_eq (by rw [hN.1, toNat_ofNat_lt (Nat.mod_lt _ (by decide))])
      · show g' 71 = _
        rw [h71]
        apply BitVec.eq_of_toNat_eq
        rw [hN.2, BitVec.toNat_ofNat]
        exact (Nat.mod_eq_of_lt (by rw [← hN.2]; exact (g 19).isLt)).symm

/-- **Back to `Obs`'s ghosts** from the second observe's: the value's cell (`33`) new, the rest of
the kit's and `Obs`'s kept. -/
theorem gh_back {g g' : Nat → BitVec 64} (hg : Gh (X2 c y t n) g)
    (hk : ∀ j, j ≠ 24 → j ≠ 33 → j ≠ 18 → j ≠ 19 → g' j = g j)
    (h33 : g' 33 = BitVec.ofNat 64 (c.fp + y.value)) : Gh (X c y) g' where
  base := (hk 17 (by decide) (by decide) (by decide) (by decide)).trans hg.base
  sa := (hk 20 (by decide) (by decide) (by decide) (by decide)).trans hg.sa
  v0 := (hk 30 (by decide) (by decide) (by decide) (by decide)).trans hg.v0
  v1 := (hk 31 (by decide) (by decide) (by decide) (by decide)).trans hg.v1
  v2 := (hk 32 (by decide) (by decide) (by decide) (by decide)).trans hg.v2
  t := h33
  own0 := (hk 40 (by decide) (by decide) (by decide) (by decide)).trans hg.own0
  own1 := (hk 41 (by decide) (by decide) (by decide) (by decide)).trans hg.own1
  own2 := (hk 42 (by decide) (by decide) (by decide) (by decide)).trans hg.own2
  own3 := (hk 43 (by decide) (by decide) (by decide) (by decide)).trans hg.own3
  used := (hk 44 (by decide) (by decide) (by decide) (by decide)).trans hg.used
  pgt := (hk 45 (by decide) (by decide) (by decide) (by decide)).trans hg.pgt
  n := (hk 46 (by decide) (by decide) (by decide) (by decide)).trans hg.n
  ex p hp := by
    obtain ⟨h1, h2⟩ := obsEx_keys hp
    exact (hk _ (by omega) (by omega) (by omega) (by omega)).trans
      (hg.ex p (List.mem_append_left _ hp))

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} {y : DHint} {n : Nat}

local notation "XX" => X c y
local notation "RES" => res c y

/-- The alias of a cut over the hint (ghost `50`): its region 2. -/
theorem hint_alias {B : Cut2} (hrs : B.rs = ObsKit.rsH 40) (hBa : B.aliases = [(.var 50, 2, 0)])
    {g : Nat → BitVec 64} {d : MachineData} :
    ∀ q ∈ B.aliases, q.1.eval (B.envAt k g d) = (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  rw [hBa, List.mem_singleton] at hq
  subst hq
  show g 50 = _ + BitVec.ofInt 64 0
  rw [ObsKit.base_hint (k := k) hrs, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- **An error of the start's path** (`errK`, `errD` of the start cell's word), its call of
`ExecError::new` returning to the error exit `E` itself: the handler's end with the model's fault. -/
theorem err2_done (T : TCtx ρ k c y) {tv : Nat} {t : Nat} (L2 : LPre (X2 c y t n) fr [])
    {A E : Cut2} {SA : SState} {limE : List (Nat × Nat × Nat)}
    (wA : ObsKit.CallWalk ρ k c A SA execErrorNewLabel E.i)
    (hArs : A.rs = PutKit.rs) (hAb : A.born = []) (hArsp : A.S.reg .rsp = some (.ptr 0 8))
    (hok : callOk2 [] [] errRes A E 2 SA limE Obs.errClim [] = true)
    (hlim : writesWithin SA limE = true) (hlF : ∀ q ∈ limE, q.1 = 0 ∧ q.2.2 ≤ 2808)
    (hcov : (A.dirty ++ limE ++ Obs.errClim).all (covered [] (exOf [] errRes) A E) = true)
    (hrsp : SA.reg .rsp = some (.ptr 0 0)) (hrdi : SA.reg .rdi = some (.ptr 0 200))
    (hrcx : SA.reg .rcx = some (.ptr 0 536)) (hrsi : SA.reg .rsi = some (.var 56))
    (htag : ∀ i < 4, findWrite 0 (536 + i) SA.mem = some (.lit tv, i)) (htv : tv < 2 ^ 32)
    (htv5 : tv ≠ 5) (hErs : E.rs = PutKit.rs) (hEal : E.aliases = []) (hEbd : E.bounds = [])
    (hok2 : edgeOk2 [] E E 2 E.S [] = true) (hcov2 : E.dirty.all (covered [] [] E E) = true)
    (hErsp : E.S.reg .rsp = some (.ptr 0 8)) (hE15 : E.S.reg .r15 = some (.var 15))
    (hD : ObsKit.DirtyIn E.dirty fwRs = true) (hEx : E.i ∈ PutEach.errExits) (h93 : E.i ≠ 9593)
    {s2 : SegMem GPow} (hso : s2.seg.own = c.s.seg.own) (hrows : s2.seg.rows = c.s.seg.rows)
    {f : Fault} (hres : RES = .error f) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH A (PF (X2 c y t n) fr s2 fun _ ↦ True) g st) :
    Eventually ρ.tr (Done ρ k c (fw c) RES) st := by
  have hP := hA.p
  refine wA hA (On.rs hP.1 T.hp hArs _) fun st1 hm hpc ↦ ?_
  refine (err_leafG T.hp.ok T.hp.full T.hp.hin (os := []) (tag := tv) T.hE T.H.toPieceCore L2.frIn (A := A) (B := E)
    (restA := []) (by rw [hArs, List.append_nil]) hAb hArsp hA hP hso (ObsKit.rs_none hArs)
    (ObsKit.ogh (gh_obs hP.1)).prog hm hpc hok hlim hlF hcov hrsp hrdi hrcx hrsi htag ?_ htv htv5
    hErs hEal (by rw [hEbd]; rfl) (by decide)).bindR fun st2 h2 ↦ ?_
  · show (BitVec.ofNat 64 tv).toNat % 2 ^ 32 = tv
    rw [BitVec.toNat_ofNat]
    omega
  rcases h2 with h2 | h2
  · exact .done _ (err_done hEx h93 h2.pc hres hrows
      (err_exit (fwRs := fwRs) (A := E) (E := E) T.H.toHFrame h2 h2.m h2.pc hok2 hcov2 hErs hEal
        hEbd hErsp hE15 hD).2)
  · exact .done _ (.inr (.inr h2))

/-- **Back from `bounded_dlog`** of the start cell's word `x2`: no logarithm below `2^7`, the
error exit 10233; else the logarithm `st` in EBP, the hint read again: the digits' base. -/
theorem afterDlog2_run (T : TCtx ρ k c y) {R : MachineState → Prop}
    (hDone : ∀ st, Done ρ k c (fw c) RES st → R st)
    (hres : RES = afterN c.fp y.dst y.ndigits y.digitBits y.start y.startCell n (so XX))
    (hn : n < 2 ^ 128) {cs : Nat} (hcs : y.startCell = some cs) (ht2 : c.fp + cs < maxCells)
    (L2 : LPre (X2 c y (c.fp + cs) n) fr [])
    (kB : ∀ st0 s1 st, startOf c.fp y.start y.startCell (so XX) = .ok (st0, s1) →
      SegMem.SameCore c.s s1 → s1.seg.rows = c.s.seg.rows → st0 < 2 ^ 32 →
      AtB k c y n st0 s1 st → Eventually ρ.tr R st)
    {x2 : K} (hk2 : inK ((so XX).observe (c.fp + cs)).1.word = .ok x2)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH afterDlog (fun g m ↦
      PDL (X2 c y (c.fp + cs) n) fr (soAt (so XX) (X2 c y (c.fp + cs) n)) x2 7 g m ∧ True) g st) :
    Eventually ρ.tr R st := by
  obtain ⟨⟨hPF, h27, hval⟩, -⟩ := hA.p
  rw [dlog_eq _ (by decide : 7 < 81)] at h27 hval
  have hg2 := hPF.1
  have ho2 := ObsKit.ogh (gh_obs hg2)
  have hso : (soAt (so XX) (X2 c y (c.fp + cs) n)).seg.own = c.s.seg.own :=
    so_seg_own.trans so_seg_own
  have hrows : (soAt (so XX) (X2 c y (c.fp + cs) n)).seg.rows = c.s.seg.rows :=
    (Arith.Back.keeps_observe (so XX) (c.fp + cs)).rows.trans so_rows
  have htd := tagD_eval (env := afterDlog.envAt k g st.data) h27
  refine T.hp.walk hA (On.rs hPF.1 T.hp rfl _) wAfterDlog ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_,
    fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · -- No logarithm: `NotAGPower`.
    have h : (SBool.cmp .eq .W8 (.bin .and .W8 (.un (.bytes 0 1) .W64 (.var 27)) (.lit 1))
      (.lit 0)).eval (afterDlog.envAt k g st.data) = true := hcd.1
    rw [htd] at h
    have hres' : RES = .error (.notAGPower x2) := hres.trans (afterN_err (by
      rw [hcs]; exact startOf_noLog ht2 hk2 (Option.isNone_iff_eq_none.mp h)))
    have hE := frame_edge (B := errD) (σ := []) (P' := PF (X2 c y (c.fp + cs) n) fr
      (soAt (so XX) (X2 c y (c.fp + cs) n)) fun _ ↦ True) L2 rfl rfl ⟨rfl, rfl, rfl⟩ rfl hA
      (fun h ↦ h.1.1) hso (lookup_none (ks := []) rfl (by decide)) ok_dlogErrD.1
      (by rw [List.append_nil]; exact ok_dlogErrD.2) (by decide) hm hpc id
    obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrcx, hrsi, htg⟩ := ok_errD
    exact (err2_done T L2 (A := errD) (E := exitD)
      (fun hA hin K ↦ T.hp.walk hA hin wErrD ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ K st1 hm hpc,
        trivial⟩) rfl rfl rfl hok hlim (by decide) hcov hrsp hrdi hrcx hrsi htg (by decide)
      (by decide) rfl rfl rfl ok_exitD.1 ok_exitD.2 rfl rfl Obs.dirty_ok (by decide) (by decide)
      hso hrows hres' hE).monoR hDone
  · -- The logarithm `st0`: EBP, the hint again, the digits' base.
    have h : (SBool.cmp .eq .W8 (.bin .and .W8 (.un (.bytes 0 1) .W64 (.var 27)) (.lit 1))
      (.lit 0)).eval (afterDlog.envAt k g st.data) = false := hcd.1
    rw [htd] at h
    obtain ⟨st0, hst0⟩ := Option.isSome_iff_exists.mp (by simpa using h)
    have hN := hval st0 hst0
    have hlt : st0 < 2 ^ 17 := by
      have := (ProverAsm.Model.Execute.boundedDlog_sound hst0).2
      simpa using this
    obtain ⟨h70, h71⟩ := gh_n hg2
    have hgB : Gh XX (gOf σB (afterDlog.envAt k g st.data)) :=
      gh_back hg2 (fun j h1 h2 h3 h4 ↦ gOf_ne (by simp [σB]; omega))
        (by
          show Obs.cellT.eval _ = _
          exact cellT_eval ho2.fp (ho2.field 0 (by simp [fs])) T.H.locals.fpLt (Obs.nums T.H).2)
    have hB := hintF_leafX (X := X2 c y (c.fp + cs) n) (X' := XX) rfl L2 T.L T.H.toHandlerPre
      (A := afterDlog) (B := bitsC) (restA := []) rfl rfl ⟨rfl, rfl, rfl⟩ (by decide) rfl rfl hA
      (P' := fun g d ↦ PF XX fr (soAt (so XX) (X2 c y (c.fp + cs) n)) (fun _ ↦ True) g d ∧
        NF n g ∧ g 24 = BitVec.ofNat 64 st0)
      (fun h ↦ h.1.1) hso (σ := σB) hgB ((gOf_ne (by simp [σB])).trans ho2.q) ok_dlogBits.1
      (by rw [List.append_nil]; exact ok_dlogBits.2.1) (fun q hq ↦ by cases hq) hm hpc
      fun hP ↦ ⟨hP, ⟨?_, ?_⟩, ?_⟩
    · exact kB st0 _ st' (by rw [hcs]; exact startOf_ok ht2 hk2 hst0) (soAt_core.trans soAt_core) hrows (by omega) ⟨_, hB⟩
    · show (g 70).toNat = _
      rw [h70, toNat_ofNat_lt (Nat.mod_lt _ (by decide))]
    · show (g 71).toNat = _
      rw [h71, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; exact hn))
    · show (rg wAfterDlog.S1 .rbp).eval _ = _
      rw [ok_dlogBits.2.2, ObsKit.bytes_eval]
      show BitVec.ofNat 64 ((g 28).toNat / 2 ^ (8 * 0) % 2 ^ 32) = _
      rw [hN.1, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]

/-- **From the start cell's observe done** (`obs`): its word not in `K` (`NotInK`, the error exit
10190), or `bounded_dlog` and the rest. -/
theorem obs2_run (T : TCtx ρ k c y) {R : MachineState → Prop}
    (hDone : ∀ st, Done ρ k c (fw c) RES st → R st)
    (hres : RES = afterN c.fp y.dst y.ndigits y.digitBits y.start y.startCell n (so XX))
    (hn : n < 2 ^ 128) {cs : Nat} (hcs : y.startCell = some cs) (ht2 : c.fp + cs < maxCells)
    (L2 : LPre (X2 c y (c.fp + cs) n) fr [])
    (kB : ∀ st0 s1 st, startOf c.fp y.start y.startCell (so XX) = .ok (st0, s1) →
      SegMem.SameCore c.s s1 → s1.seg.rows = c.s.seg.rows → st0 < 2 ^ 32 →
      AtB k c y n st0 s1 st → Eventually ρ.tr R st)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH obs (ODAt (so XX) (X2 c y (c.fp + cs) n) fr) g st) :
    Eventually ρ.tr R st := by
  obtain ⟨hPF, hw⟩ := hA.p
  have hso : (soAt (so XX) (X2 c y (c.fp + cs) n)).seg.own = c.s.seg.own :=
    so_seg_own.trans so_seg_own
  have hrows : (soAt (so XX) (X2 c y (c.fp + cs) n)).seg.rows = c.s.seg.rows :=
    (Arith.Back.keeps_observe (so XX) (c.fp + cs)).rows.trans so_rows
  have hword : ((so XX).observe (c.fp + cs)).1.word =
      (slAt (so XX) (X2 c y (c.fp + cs) n)).1.word := by
    rw [show ((so XX).observe (c.fp + cs)).1 = (slAt (so XX) (X2 c y (c.fp + cs) n)).1 from
      observe_fst (X := X2 c y (c.fp + cs) n)]
  have hk := notK_eval (env := obs.envAt k g st.data) hw.2.1 hw.2.2
  refine T.hp.walk hA (run_cut T.hp hA.p) wObs ⟨trivial, rfl, trivial⟩ ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_,
    fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · -- `NotInK`.
    have h : (SBool.cmp .eq .W64 (.bin .or .W64 (.var 26) (.var 25)) (.lit 0)).not.eval
      (obs.envAt k g st.data) = true := hcd.1
    rw [hk] at h
    have hnk : ¬ ((slAt (so XX) (X2 c y (c.fp + cs) n)).1.word.c1 = 0 ∧
        (slAt (so XX) (X2 c y (c.fp + cs) n)).1.word.c2 = 0) := fun hc ↦ by simp [hc] at h
    have hres' := hres.trans (afterN_err (by
      rw [hcs]; exact startOf_inK_err ht2 ((congrArg inK hword).trans (inK_err hnk))))
    have hE := frame_edge (B := errK) (σ := []) (P' := PF (X2 c y (c.fp + cs) n) fr
      (soAt (so XX) (X2 c y (c.fp + cs) n)) fun _ ↦ True) L2 rfl rfl ⟨rfl, rfl, rfl⟩ rfl hA
      (fun h ↦ h.1) hso (lookup_none (ks := []) rfl (by decide)) ok_obsErrK.1
      (by rw [List.append_nil]; exact ok_obsErrK.2) (by decide) hm hpc id
    obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrcx, hrsi, htg⟩ := ok_errK
    exact (err2_done T L2 (A := errK) (E := exitK)
      (fun hA hin K ↦ T.hp.walk hA hin wErrK ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ K st1 hm hpc,
        trivial⟩) rfl rfl rfl hok hlim (by decide) hcov hrsp hrdi hrcx hrsi htg (by decide)
      (by decide) rfl rfl rfl ok_exitK.1 ok_exitK.2 rfl rfl Obs.dirty_ok (by decide) (by decide)
      hso hrows hres' hE).monoR hDone
  · -- In `K`: `bounded_dlog(848(%rsp), x2, 7)`.
    have h : (SBool.cmp .eq .W64 (.bin .or .W64 (.var 26) (.var 25)) (.lit 0)).not.eval
      (obs.envAt k g st.data) = false := hcd.1
    rw [hk] at h
    have hkk : (slAt (so XX) (X2 c y (c.fp + cs) n)).1.word.c1 = 0 ∧
        (slAt (so XX) (X2 c y (c.fp + cs) n)).1.word.c2 = 0 := by simpa using h
    obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrsi, hrdx⟩ := ok_dlog
    refine (ObsKit.dlog_leaf T.hp.ok T.hp.full T.hp.hin T.hD L2 (A := obs) (B := afterDlog) (restA := []) rfl rfl rfl
      ⟨rfl, rfl, rfl⟩ rfl hA hPF hso (soAt_ranges.trans soAt_ranges) (ObsKit.rs_none rfl) (j := 856) (by decide) (by decide)
      ⟨64, by decide, by decide⟩ (lookup_none (ks := []) rfl (by decide)) hok hlim hcov hrsp hrdi
      hrsi hrdx (x := (slAt (so XX) (X2 c y (c.fp + cs) n)).1.word.c0) (nbits := 7) ?_ rfl hm hpc
      (R := fun _ ↦ True) fun _ ↦ trivial).bindR fun st2 h2 ↦ ?_
    · show (⟨UInt64.ofBitVec (g 24)⟩ : K) = _
      rw [hw.1]
    · rcases h2 with h2 | h2
      · exact afterDlog2_run T hDone hres hn hcs ht2 L2 kB
          ((congrArg inK hword).trans (inK_ok hkk)) h2
      · exact .done _ (hDone _ (.inr (.inr h2)))

/-- **The start**, from the hint read again after the value's logarithm `n` (`hintS`): the
handler's end, or the digits' base (`kB`) with `startOf`'s bit and machine. -/
theorem start_run (T : TCtx ρ k c y) {R : MachineState → Prop}
    (hDone : ∀ st, Done ρ k c (fw c) RES st → R st) {x : K}
    (hk : inK (c.s.observe (c.fp + y.value)).1.word = .ok x)
    (hdl : LeanVM.Prover.Exec.boundedDlog x y.nbits = some n) (hn : n < 2 ^ 128)
    (kB : ∀ st0 s1 st, startOf c.fp y.start y.startCell (so XX) = .ok (st0, s1) →
      SegMem.SameCore c.s s1 → s1.seg.rows = c.s.seg.rows → st0 < 2 ^ 32 →
      AtB k c y n st0 s1 st → Eventually ρ.tr R st)
    {st : MachineState} (hS : AtS k c y n st) : Eventually ρ.tr R st := by
  unfold AtS at hS
  obtain ⟨g, hA⟩ := hS
  obtain ⟨hPF, hN⟩ := hA.p
  have hg := hPF.1
  have ho := ObsKit.ogh hg
  have hres : RES = afterN c.fp y.dst y.ndigits y.digitBits y.start y.startCell n (so XX) :=
    dde_afterN T.ht hk hdl
  have hfp : c.fp < 2 ^ 32 := T.H.locals.fpLt
  have w32 : WordAt c.m0.dmem (c.q + BitVec.ofNat 64 32) 1 (startTag y.startCell) :=
    (T.H.fields (32, 1, startTag y.startCell) (by simp [fs])).1
  have w20 : WordAt c.m0.dmem (c.q + BitVec.ofNat 64 20) 4 y.start :=
    (T.H.fields (20, 4, y.start) (by simp [fs])).1
  have h32 := hint_val T.H.toHandlerPre (B := hintS) rfl hdirty hA hg.base hg.sa ho.q w32
    (by decide)
  have h20 := hint_val T.H.toHandlerPre (B := hintS) rfl hdirty hA hg.base hg.sa ho.q w20
    (by decide)
  have htag : (SBool.cmp .eq .W8 (.load 2 32 1) (.lit 0)).eval (hintS.envAt k g st.data) =
      decide (y.startCell = none) := by
    show CmpOp.apply .eq .W8 ((hintS.envAt k g st.data).load 2 32 1) (BitVec.ofNat 64 0) = _
    rw [h32]
    cases y.startCell <;> rfl
  have soOwn : (so XX).seg.own = c.s.seg.own := so_seg_own
  refine T.hp.walk hA (On.hintC hg ho.q T.hp rfl (by decide) _) wHintS ⟨trivial, trivial, rfl, trivial⟩ ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_,
    fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · -- No start cell: the start from the hint.
    have h0 : (SBool.cmp .eq .W8 (.load 2 32 1) (.lit 0)).eval (hintS.envAt k g st.data) = true :=
      hcd.1
    rw [htag] at h0
    have hsc : y.startCell = none := of_decide_eq_true h0
    have hs20 : y.start < 2 ^ 32 := by simpa using wordAt_lt w20
    have hg' : Gh XX (gOf σN (hintS.envAt k g st.data)) :=
      hg.over T.L.ex (lookup_none (ks := [24]) rfl (by decide))
    refine kB y.start (so XX) st' (by rw [hsc]; exact startOf_none) soAt_core so_rows hs20
      ⟨_, PutKit.frame_leaf T.L (A := hintS) (B := bitsC) (restA := [(50, 40)]) rfl rfl hA
        (P' := fun g d ↦ PF XX fr (so XX) (fun _ ↦ True) g d ∧ NF n g ∧
          g 24 = BitVec.ofNat 64 y.start) (fun h ↦ h.1) soOwn (σ := σN) (lim := []) (p := 3)
        ok_hintSN.1 (by rw [List.append_nil]; exact ok_hintSN.2.1) (fun q hq ↦ by cases hq) hg'
        hm hpc (fresh2_none (by decide)) (hint_alias rfl rfl) (fun q hq ↦ by cases hq)
        fun hP ↦ ⟨hP, ?_, ?_⟩⟩
    · exact hN
    · show (rg wHintS.S0 .rbp).eval _ = _
      rw [ok_hintSN.2.2]
      exact h20
  · -- The start cell below `MAX_CELLS`: its observe.
    have h0 : (SBool.cmp .eq .W8 (.load 2 32 1) (.lit 0)).eval (hintS.envAt k g st.data) = false :=
      hcd.2.1
    rw [htag] at h0
    obtain ⟨cs, hcs⟩ := Option.ne_none_iff_exists'.mp (of_decide_eq_false h0)
    have w36 := T.hsc cs hcs
    have hcs32 : cs < 2 ^ 32 := by simpa using wordAt_lt w36
    have h36 := hint_val T.H.toHandlerPre (B := hintS) rfl hdirty hA hg.base hg.sa ho.q
      (off := 36) w36 (by decide)
    have hcell : cellS.eval (hintS.envAt k g st.data) = BitVec.ofNat 64 (c.fp + cs) := by
      show BinOp.apply .add .W64 (g 55) ((hintS.envAt k g st.data).load 2 36 4) = _
      rw [ho.fp, h36, ObsKit.add64]
    have hlt := CellsKit.cellLt_eval (env := hintS.envAt k g st.data) hcell (by omega)
    have hc1 : (CellsKit.cellLt cellS).eval (hintS.envAt k g st.data) = true := hcd.1
    rw [hlt] at hc1
    have ht2 : c.fp + cs < maxCells := of_decide_eq_true hc1
    have L2 : LPre (X2 c y (c.fp + cs) n) fr [] := lpre2 T.H.toHFrame ht2
    have hg2 : Gh (X2 c y (c.fp + cs) n) (gOf σT (hintS.envAt k g st.data)) :=
      gh_to2 hg hN (fun j h1 h2 h3 ↦ gOf_ne (by simp [σT]; omega))
        (by show (rg wHintS.S1 .rbx).eval _ = _; rw [ok_hintSOwn.2.2]; exact hcell) rfl rfl
    have hA1N := frame_leafX (X := XX) (X' := X2 c y (c.fp + cs) n) rfl T.L (A := hintS)
      (B := own1N) (restA := [(50, 40)]) rfl rfl hA (P' := PF (X2 c y (c.fp + cs) n) fr (so XX)
        fun _ ↦ True) (fun h ↦ h.1) soOwn (σ := σT) (lim := []) (p := 2) ok_hintSOwn.1
      (by rw [List.append_nil]; exact ok_hintSOwn.2.1) (fun q hq ↦ by cases hq) hg2 hm hpc
      (fresh2_none (by decide)) (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq) id
    -- The segment's words, which the hint's cut does not state: the machine's segment's.
    have ho2 := ObsKit.ogh (gh_obs hg2)
    obtain ⟨-, hdf1, hst1⟩ := hA1N.p
    have hA1 := hA1N.withWords own1_eq
      (segWords_at T.H.toHFrame rfl L2.frIn soOwn (observe_next _ _) (rest := []) rfl hg2
        ho2.next1 ho2.next2 hst1
        (PutKit.cut_rsp (X := X2 c y (c.fp + cs) n) (B := own1N) (rest := []) rfl rfl hA1N
          hg2) hdf1)
    refine (obs_done T.hp T.hO T.hG L2 soAt_ranges (T.hroom.look.mono (by decide) (by decide)) hA1).bindR fun st1 h1 ↦ ?_
    rcases h1 with ⟨g1, hB⟩ | h1
    · exact obs2_run T hDone hres hn hcs ht2 L2 kB hB
    · exact .done _ (hDone _ (.inr (.inr h1)))
  · -- The start cell past `MAX_CELLS`: `ExecError::new`, then the error exit 9593.
    have h0 : (SBool.cmp .eq .W8 (.load 2 32 1) (.lit 0)).eval (hintS.envAt k g st.data) = false :=
      hcd.2.1
    rw [htag] at h0
    obtain ⟨cs, hcs⟩ := Option.ne_none_iff_exists'.mp (of_decide_eq_false h0)
    have w36 := T.hsc cs hcs
    have hcs32 : cs < 2 ^ 32 := by simpa using wordAt_lt w36
    have h36 := hint_val T.H.toHandlerPre (B := hintS) rfl hdirty hA hg.base hg.sa ho.q
      (off := 36) w36 (by decide)
    have hcell : cellS.eval (hintS.envAt k g st.data) = BitVec.ofNat 64 (c.fp + cs) := by
      show BinOp.apply .add .W64 (g 55) ((hintS.envAt k g st.data).load 2 36 4) = _
      rw [ho.fp, h36, ObsKit.add64]
    have hlt := CellsKit.cellLt_eval (env := hintS.envAt k g st.data) hcell (by omega)
    have hc1 : (CellsKit.cellLt cellS).eval (hintS.envAt k g st.data) = false := hcd.1
    rw [hlt] at hc1
    have hge : maxCells ≤ c.fp + cs := by
      have := of_decide_eq_false hc1
      unfold maxCells
      omega
    have hres' : RES = .error .outOfMemory :=
      hres.trans (afterN_err (by rw [hcs]; exact startOf_cell_err hge))
    obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrcx, hrsi, htg⟩ := ok_hintSErr
    refine (err_leafG T.hp.ok T.hp.full T.hp.hin (os := []) (tag := 6) T.hE T.H.toPieceCore T.L.frIn (A := hintS)
      (B := afterErr) (restA := [(50, 40)]) rfl rfl rfl hA hPF soOwn
      (ObsKit.hint_mapped T.H.toHandlerPre rfl ho.q) ho.prog hm hpc hok hlim (by decide) hcov
      hrsp hrdi hrcx hrsi htg rfl (by decide) (by decide) rfl rfl rfl (by decide)).bindR
      fun st2 h2 ↦ ?_
    rcases h2 with h2 | h2
    · refine T.hp.walk h2 (run_cut T.hp h2.p) wAfterErr ⟨trivial, trivial, trivial⟩
        ⟨fun st3 hl ↦ ?_, fun st3 hl ↦ ?_, trivial⟩
      · obtain ⟨hm3, -, hpc3⟩ := hl
        obtain ⟨hB, hEo⟩ := ObsKit.err_exit (fwRs := fwRs) (A := afterErr) (E := exitErr)
          T.H.toHFrame h2 hm3 hpc3 ok_afterErr.1 ok_afterErr.2 rfl rfl rfl rfl rfl Obs.exit_dirty
        have hR := errIn_of (ra := .rax) (rb := .rbx) hB
          (by
            rw [PutKit.regions_rs (k := k) (B := exitErr) (rest := []) rfl]
            exact congrArg (fun x ↦ some (x, 2808)) hB.p.1)
          (by decide) (by decide) rfl rfl
        exact .done _ (hDone _ (.inr (.inl ⟨9593, by decide, hpc3, _, _, so XX, hres', so_rows,
          hEo, fun _ ↦ hR⟩)))
      · obtain ⟨-, hc, -⟩ := hl
        have h0 : (SBool.not (SBool.cmp .eq .W64 (.var 40) (.lit 18446744073709551615))).eval
            (afterErr.envAt k (gC [] [] errRes (hintS.envAt k g st.data) st2.data) st2.data) =
              false := hc.1
        rw [niche_ne h2.p.2.2.1] at h0
        exact absurd h0 (by decide)
    · exact .done _ (hDone _ (.inr (.inr h2)))

end

end ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Start
