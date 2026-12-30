module

public import ProverX64V3Clmul.Execute.SegWalk.BitsRoom
public import ProverX64V3Clmul.Execute.SegWalk.HintRun
public import ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Obs.Cell
public import ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Obs.Model
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Dlog
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Ends
import ProverX64V3Clmul.Execute.SegWalk.BitDecomposeExp.Obs.Tail
import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Observe

/-!
# `walk::<Segment>`'s `DigitDecomposeExp` handler (x86-64), from the value's observe

From the observe done (`obs`, the word `w` in ghosts `24` to `26`): `w` not in `K` (`errK`,
`NotInK`, the error exit 10190), else the hint read again (`hintD`) and `bounded_dlog(848(%rsp),
w.c0, nbits)` (`ObsKit.dlog_leaf`); no logarithm (`errD`, `NotAGPower`, the error exit 10233), else
the logarithm `n` stored at `24(%rsp)` and `144(%rsp)` and the hint read again (`hintS`, `AtS`).

- `TCtx`: the handler's facts past the value's cell;
- `AtS`: at `hintS`, the observe's machine, the logarithm's lanes in ghosts `18`, `19`;
- `errK_done`, `errD_done`: from `errK`, `errD` to the error exits 10190, 10233;
- `afterDlog_run`, `hintD_run`, `obs_run`: from `bounded_dlog`'s return, from its call, from the
  observe done: the handler's end (`Done`), or `hintS` with the logarithm (`kS`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Obs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH toNat_ofNat_lt)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF LPre hintF_leaf lookup_none)
open ProverX64V3Clmul.Execute.SegWalk.PutEach (kept)
open ProverX64V3Clmul.Execute.SegWalk.GetKit (OW OD so sl so_seg_own observe_fst)
open ProverX64V3Clmul.Execute.SegWalk.ObsKit (Done err_done hint_val gOf_nk frame_edge err_leafG
  err_exit PDL)
open ProverX64V3Clmul.Execute.SegWalk.BitDecomposeExp (inK_ok inK_err dlog_eq dlog_lt)
open ProverX64V3Clmul.Execute.SegWalk.BitDecomposeExp.Obs (notK_eval tagD_eval)
open ProverAsm.Model.Execute (Fault maxCells inK)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Prover (Exec.BitsDest)
open LeanVM.Parameters (K E)

@[expose] public section

/-- **The handler's facts past the value's cell**: its code placed, its callees' contracts
the hint's fields, the cell below
`MAX_CELLS`, `nbits < 81` (`bounded_dlog`'s logarithm a `u128`), `digit_bits ≤ 64` (a digit one
word), the start cell's word at `36`. -/
structure TCtx [Host] (ρ : RunCfg) (k : Nat) (c : HCtx) (y : DHint) : Prop where
  hp : On ρ k c
  hE : ExecErrorNewE ρ c.rt c.S
  hO : OverE ρ c.rt c.S
  hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
    c.rt c.S
  hSp : SpreadE ρ c.rt c.S
  hHB : HeapBaseE ρ c.rt c.S
  hcs : CacheSound c.s
  hD : BoundedDlogE ρ c.rt c.S
  H : ObsKit.OPre c 40 (fs y)
  ht : c.fp + y.value < maxCells
  hnb : y.nbits < 81
  hdb : y.digitBits ≤ 64
  hsc : ∀ cs, y.startCell = some cs → WordAt c.m0.dmem (c.q + 36#64) 4 cs
  /-- Room for the looks at the value, the start cell and a heap pointer, and one event more. -/
  hroom : Room ρ c.s 4 1

/-- **The logarithm's lanes** in ghosts `18`, `19`. -/
def NF (n : Nat) (g : Nat → BitVec 64) : Prop :=
  (g 18).toNat = n % 2 ^ 64 ∧ (g 19).toNat = n / 2 ^ 64

/-- **The model's result of the hint** `y` on `c`'s machine. -/
abbrev res (c : HCtx) (y : DHint) : Except Fault (SegMem GPow) :=
  digitDecomposeExpM c.fp y.value y.dst y.nbits y.ndigits y.digitBits y.start y.startCell c.s

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} {y : DHint}

local notation "XX" => X c y
local notation "RES" => res c y

namespace TCtx

variable (T : TCtx ρ k c y)
include T

theorem w8 : WordAt c.m0.dmem (c.q + BitVec.ofNat 64 8) 4 y.nbits :=
  (T.H.fields (8, 4, y.nbits) (by simp [fs])).1

theorem nb32 : y.nbits < 2 ^ 32 := by have := T.hnb; omega

theorem L : LPre XX fr [] := lpre T.H T.ht

end TCtx

omit [Host] in
theorem so_rows : (so XX).seg.rows = c.s.seg.rows :=
  (Arith.Back.keeps_observe c.s (c.fp + y.value)).rows

omit [Host] in
/-- The observe's word is the slot's cell's. -/
theorem word_eq : (c.s.observe (c.fp + y.value)).1.word = (sl XX).1.word := by
  rw [show (c.s.observe (c.fp + y.value)).1 = (sl XX).1 from observe_fst (X := XX)]

omit [Host] in
theorem hdirty : ∀ x ∈ dirtyRs, (x.1 = 0 ∧ x.2.2 ≤ 2808) ∨ (x.1 = 1 ∧ x.2.2 ≤ 272) := by
  decide

/-- **At `hintS`**: the observe's machine, the logarithm `n`'s lanes in ghosts `18`, `19`. -/
@[expose] def AtS (k : Nat) (c : HCtx) (y : DHint) (n : Nat) (st : MachineState) : Prop :=
  ∃ g, At2 k c.m0 8 (Out c) NoH hintS
    (fun g m ↦ PF (X c y) fr (so (X c y)) (fun _ ↦ True) g m ∧ NF n g) g st

/-! ## `NotInK`, `NotAGPower` -/

/-- **From `errK`** (the word not in `K`), the model's fault: `ExecError::new`, then the error exit
10190, or a stop entry. -/
theorem errK_done (T : TCtx ρ k c y) {f : Fault} (hres : RES = .error f)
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
theorem errD_done (T : TCtx ρ k c y) {f : Fault} (hres : RES = .error f)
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
else the logarithm `n` stored and the hint read again (`kS`). -/
theorem afterDlog_run (T : TCtx ρ k c y) {R : MachineState → Prop}
    (hDone : ∀ st, Done ρ k c (fw c) RES st → R st)
    (hk : inK (c.s.observe (c.fp + y.value)).1.word = .ok (sl XX).1.word.c0)
    (kS : ∀ n st, LeanVM.Prover.Exec.boundedDlog (sl XX).1.word.c0 y.nbits = some n →
      n < 2 ^ 128 → AtS k c y n st → Eventually ρ.tr R st)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH afterDlog (PDL XX fr (so XX) (sl XX).1.word.c0 y.nbits) g st) :
    Eventually ρ.tr R st := by
  obtain ⟨hPF, h27, hval⟩ := hA.p
  rw [dlog_eq _ T.hnb] at h27 hval
  have htd := tagD_eval (env := afterDlog.envAt k g st.data) h27
  refine T.hp.walk hA (run_cut T.hp hA.p) wAfterDlog ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_,
    fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · -- No logarithm: `NotAGPower`.
    have h : (SBool.cmp .eq .W8 (.bin .and .W8 (.un (.bytes 0 1) .W64 (.var 27)) (.lit 1))
      (.lit 0)).eval (afterDlog.envAt k g st.data) = true := hcd.1
    rw [htd] at h
    have hres := dde_noLog (dst := y.dst) (ndigits := y.ndigits) (digitBits := y.digitBits)
      (start := y.start) (startCell := y.startCell) T.ht hk (Option.isNone_iff_eq_none.mp h)
    exact (errD_done T hres (frame_edge (B := errD) (σ := [])
      (P' := PF XX fr (so XX) fun _ ↦ True) T.L rfl rfl ⟨rfl, rfl, rfl⟩ rfl hA (fun h ↦ h.1)
      so_seg_own (lookup_none (ks := []) rfl (by decide)) ok_dlogErrD.1
      (by rw [List.append_nil]; exact ok_dlogErrD.2) (by decide) hm hpc id)).monoR hDone
  · -- The logarithm `n`: stored, the hint again.
    have h : (SBool.cmp .eq .W8 (.bin .and .W8 (.un (.bytes 0 1) .W64 (.var 27)) (.lit 1))
      (.lit 0)).eval (afterDlog.envAt k g st.data) = false := hcd.1
    rw [htd] at h
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (by simpa using h)
    have hN := hval n hn
    refine kS n st' hn (dlog_lt T.hnb hn) ⟨_, hintF_leaf (B := hintS) (σ := σN) (j := 50)
      (n := 40) (P' := fun g m ↦ PF XX fr (so XX) (fun _ ↦ True) g m ∧ NF n g) T.L
      T.H.toHandlerPre (restA := []) rfl rfl ⟨rfl, rfl, rfl⟩ (by decide) rfl rfl hA
      (fun h ↦ h.1) so_seg_own (lookup_none (ks := [18, 19]) rfl (by decide))
      (by rw [gOf_nk rfl]; exact (ObsKit.ogh hPF.1).q) ok_dlogHintS.1 ok_dlogHintS.2
      (by decide) hm hpc fun h ↦ ⟨h, hN.1, hN.2⟩⟩

/-- **From the hint read again after the observe** (`hintD`), the word in `K`: `bounded_dlog`,
then the handler's end or `hintS`. -/
theorem hintD_run (T : TCtx ρ k c y) {R : MachineState → Prop}
    (hDone : ∀ st, Done ρ k c (fw c) RES st → R st)
    (hk : inK (c.s.observe (c.fp + y.value)).1.word = .ok (sl XX).1.word.c0)
    (kS : ∀ n st, LeanVM.Prover.Exec.boundedDlog (sl XX).1.word.c0 y.nbits = some n →
      n < 2 ^ 128 → AtS k c y n st → Eventually ρ.tr R st)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH hintD (OD XX fr) g st) :
    Eventually ρ.tr R st := by
  obtain ⟨hPF, hw⟩ := hA.p
  have hg := hPF.1
  have ho := ObsKit.ogh hg
  have h8 := hint_val T.H.toHandlerPre (B := hintD) rfl hdirty hA hg.base hg.sa ho.q T.w8
    (by decide)
  have hnb := T.nb32
  obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrsi, hrdx⟩ := ok_dlog
  refine T.hp.walk hA (On.hintC hg ho.q T.hp rfl (by decide) _) wHintD ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  refine (ObsKit.dlog_leaf T.hp.ok T.hp.full T.hp.hin T.hD T.L (A := hintD) (B := afterDlog) (restA := [(50, 40)]) rfl
    rfl rfl ⟨rfl, rfl, rfl⟩ rfl hA hPF so_seg_own soAt_ranges (ObsKit.hint_mapped T.H.toHandlerPre rfl ho.q)
    (j := 856) (by decide) (by decide) ⟨64, by decide, by decide⟩
    (lookup_none (ks := []) rfl (by decide)) hok hlim hcov hrsp hrdi hrsi hrdx
    (x := (sl XX).1.word.c0) (nbits := y.nbits) ?_ ?_ hm hpc (R := fun _ ↦ True)
    fun _ ↦ trivial).bindR fun st2 h2 ↦ ?_
  · show (⟨UInt64.ofBitVec (g 24)⟩ : K) = _
    rw [hw.1]
  · show (((hintD.envAt k g st.data).load 2 8 4).setWidth 32).toNat = y.nbits
    rw [h8, BitVec.toNat_setWidth, toNat_ofNat_lt (by omega)]
    exact Nat.mod_eq_of_lt hnb
  · rcases h2 with h2 | h2
    · exact afterDlog_run T hDone hk kS (PutKit.at2_withP h2 h2.p.1)
    · exact .done _ (hDone _ (.inr (.inr h2)))

/-! ## From the observe done -/

/-- **From the observe done** (`obs`): `NotInK` and the error exit 10190, or `bounded_dlog` and
the rest: the handler's end, or `hintS` with the logarithm `n` (`kS`). -/
theorem obs_run (T : TCtx ρ k c y) {R : MachineState → Prop}
    (hDone : ∀ st, Done ρ k c (fw c) RES st → R st)
    (kS : ∀ n st, inK (c.s.observe (c.fp + y.value)).1.word = .ok (sl XX).1.word.c0 →
      LeanVM.Prover.Exec.boundedDlog (sl XX).1.word.c0 y.nbits = some n →
      n < 2 ^ 128 → AtS k c y n st → Eventually ρ.tr R st)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH obs (OD XX fr) g st) :
    Eventually ρ.tr R st := by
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
    exact (errK_done T (dde_inK_err T.ht ((congrArg inK word_eq).trans (inK_err hnk)))
      (frame_edge (B := errK) (σ := []) (P' := PF XX fr (so XX) fun _ ↦ True) T.L rfl rfl
        ⟨rfl, rfl, rfl⟩ rfl hA (fun h ↦ h.1) so_seg_own (lookup_none (ks := []) rfl (by decide))
        ok_obsErrK.1 (by rw [List.append_nil]; exact ok_obsErrK.2) (by decide) hm hpc
        id)).monoR hDone
  · -- In `K`: the hint again, `bounded_dlog`.
    have h : (SBool.cmp .eq .W64 (.bin .or .W64 (.var 26) (.var 25)) (.lit 0)).not.eval
      (obs.envAt k g st.data) = false := hcd.1
    rw [hk] at h
    have hkk : (sl XX).1.word.c1 = 0 ∧ (sl XX).1.word.c2 = 0 := by simpa using h
    have hkx := (congrArg inK word_eq).trans (inK_ok hkk)
    exact hintD_run T hDone hkx (fun n st hn hlt hS ↦ kS n st hkx hn hlt hS)
      (hintF_leaf (B := hintD) (σ := []) (j := 50) (n := 40) (P' := OD XX fr) T.L
        T.H.toHandlerPre (restA := []) rfl rfl ⟨rfl, rfl, rfl⟩ (by decide) rfl rfl hA
        (fun h ↦ h.1) so_seg_own (lookup_none (ks := []) rfl (by decide))
        (by rw [gOf_nk rfl]; exact (ObsKit.ogh hPF.1).q) ok_obsHintD.1
        (by rw [List.append_nil]; exact ok_obsHintD.2) (by decide) hm hpc
        fun h ↦ ⟨h, hw.over ⟨rfl, rfl, rfl⟩ rfl⟩)

/-! ## From the entry -/

/-- **The value's observe and `bounded_dlog`**, from the handler's entry: the handler's end, or
`hintS` with the logarithm `n` of the value's word (`kS`). -/
theorem front_run (T : TCtx ρ k c y) {R : MachineState → Prop}
    (hDone : ∀ st, Done ρ k c (fw c) RES st → R st)
    (kS : ∀ n st, inK (c.s.observe (c.fp + y.value)).1.word = .ok (sl XX).1.word.c0 →
      LeanVM.Prover.Exec.boundedDlog (sl XX).1.word.c0 y.nbits = some n →
      n < 2 ^ 128 → AtS k c y n st → Eventually ρ.tr R st)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH own1 (PF XX fr c.s fun _ ↦ True) g st) :
    Eventually ρ.tr R st :=
  (obs_done T.hp T.hO T.hG T.L hA).bindR fun _ h ↦
    h.elim (fun ⟨_, hB⟩ ↦ obs_run T hDone kS hB) fun h ↦ .done _ (hDone _ (.inr (.inr h)))

end

end ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Obs
