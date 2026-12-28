module

public import ProverX64V3Clmul.Execute.SegWalk.HintCert
public import ProverX64V3Clmul.Execute.SegWalk.FieldLimbs.Obs.Cell
public import ProverX64V3Clmul.Execute.SegWalk.FieldLimbs.Limb
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Front
import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Observe

/-!
# `walk::<Segment>`'s `FieldLimbs` handler (x86-64), from the observe done to the puts

From the observe done (`obs`, the word `w` in R14, `48(%rsp)`, `24(%rsp)`): the hint read again
(`hintL`), the run of `len` cells from `fp + base`; past `MAX_CELLS`, `ExecError::new`
(`OutOfMemory`) and the error exit 9593; else put 0's start (`baseC`, `LimbAt` at `j = 0`).

- `TCtx`: the handler's facts past the value's cell;
- `base_at`: at `baseC`, `LimbAt` at `j = 0`;
- `hintL_run`, `obs_tail`: from the hint read again, from the observe done: `TailOut`, the
  handler's end with the model's fault, or put 0's start.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.FieldLimbs.Obs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH toNat_ofNat_lt sub8_add ult_ofNat
  niche_ne)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF LPre regions_rs cut_word hintF_leaf
  lookup_none)
open ProverX64V3Clmul.Execute.SegWalk.PutEach (kept)
open ProverX64V3Clmul.Execute.SegWalk.GetKit (OW OD so sl so_seg_own observe_fst)
open ProverX64V3Clmul.Execute.SegWalk.ObsKit (Done hint_val gOf_nk frame_edge err_leafG err_exit
  add64)
open ProverAsm.Model.Execute (maxCells)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **The handler's facts past the value's cell**: its code placed, `ExecError::new`'s contract,
`ObsKit`'s precondition with the hint's fields, the cell below `MAX_CELLS`. -/
structure TCtx [Host] (ρ : RunCfg) (k : Nat) (c : HCtx) (value base len : Nat) : Prop where
  hp : On ρ k c
  hE : ExecErrorNewE ρ c.rt c.S
  H : ObsKit.OPre c 16 (fs value base len)
  ht : c.fp + value < maxCells

/-- **Past the observe**: the handler's end with the model's result, or put 0's start, the run
below `MAX_CELLS`, on the observe's machine and word. -/
def TailOut [Host] (ρ : RunCfg) (k : Nat) (c : HCtx) (value base len : Nat) (st : MachineState) : Prop :=
  Done ρ k c (fw c) (fieldLimbsM c.fp value base len c.s) st ∨
    (c.fp + base + len ≤ maxCells ∧ LimbAt k c (c.s.observe (c.fp + value)).2 (c.fp + base) len
      (c.s.observe (c.fp + value)).1.word 0 st)

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} {value base len : Nat}

local notation "XX" => X c value base len
local notation "RES" => fieldLimbsM c.fp value base len c.s

omit [Host] in
theorem so_rows : (so XX).seg.rows = c.s.seg.rows :=
  (Arith.Back.keeps_observe c.s (c.fp + value)).rows

omit [Host] in
/-- The observe's word is the slot's cell's. -/
theorem word_eq : (c.s.observe (c.fp + value)).1.word = (sl XX).1.word := by
  rw [show (c.s.observe (c.fp + value)).1 = (sl XX).1 from observe_fst (X := XX)]

omit [Host] in
theorem hdirty : ∀ x ∈ dirtyRs, (x.1 = 0 ∧ x.2.2 ≤ 2808) ∨ (x.1 = 1 ∧ x.2.2 ≤ 272) := by
  decide

namespace TCtx

variable (T : TCtx ρ k c value base len)
include T

theorem w8 : WordAt c.m0.dmem (c.q + BitVec.ofNat 64 8) 4 base :=
  (T.H.fields (8, 4, base) (by simp [fs])).1

theorem w12 : WordAt c.m0.dmem (c.q + BitVec.ofNat 64 12) 4 len :=
  (T.H.fields (12, 4, len) (by simp [fs])).1

theorem L : LPre XX fr [] := lpre T.H T.ht

end TCtx

/-! ## Put 0's start -/

/-- **At put 0's start** (`baseC`) with the machine at `so XX`, the run's first cell `b` (ghost
35), `len` (ghost 49), the word's lanes (ghosts 24 to 26): `LimbAt` at `j = 0`. -/
theorem base_at (H : HFrame c) {g : Nat → BitVec 64} {st : MachineState} {b : Nat}
    (hB : At2 k c.m0 8 (Out c) NoH baseC (fun g m ↦ PF XX fr (so XX) (fun _ ↦ True) g m ∧
      g 35 = BitVec.ofNat 64 b ∧ g 49 = BitVec.ofNat 64 len ∧ OW XX g) g st) :
    LimbAt k c (so XX) b len (sl XX).1.word 0 st := by
  obtain ⟨⟨hg, hdf, σ2, h2, tb2, hs, -⟩, h35, h49, h24, h25, h26⟩ := hB.p
  have hreg := regions_rs (k := k) (B := baseC) (rest := []) rfl (g := g) (d := st.data)
  rw [hg.base, hg.sa] at hreg
  have h0 : (baseC.envAt k g st.data).regions[0]? = some (c.R - 8#64, 2808) := by
    rw [hreg]; rfl
  have h1 : (baseC.envAt k g st.data).regions[1]? = some (c.sa, 272) := by rw [hreg]; rfl
  have hb0 : (baseC.envAt k g st.data).base 0 = c.R - 8#64 := Env.base_eq h0
  have hb1 : (baseC.envAt k g st.data).base 1 = c.sa := Env.base_eq h1
  have hE := exit_endG (kept := kept) H hB h0 (by decide)
    (fun r hr ↦ by simp only [kept, List.mem_singleton] at hr; subst hr; decide) hdf
    (fun _ hd hp ↦ ObsKit.dirty_fw H dirty_ok h0 h1 hd hp)
  have word : ∀ (o j x : Nat), (⟨0, o, 8, .var j⟩ : Write) ∈ baseC.words → (g j).toNat = x →
      8 ≤ o → o ≤ 2800 → WordAt st.data.dmem (c.R + BitVec.ofNat 64 (o - 8)) 8 x :=
    fun o j x hw hx ho1 ho2 ↦ by
      have := cut_word hB hw (x := x) hx (by rw [← hx]; exact lt_of_lt_of_eq (g j).isLt (by decide))
      rwa [hb0, sub8_add _ o (by omega)] at this
  have hseg := cut_word hB (r := 0) (off := 8) (n := 8) (v := .ptr 1 0) (by decide)
    (x := c.sa.toNat)
    (by
      show ((baseC.envAt k g st.data).base 1 + BitVec.ofInt 64 0).toNat = _
      rw [hb1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
    (lt_of_lt_of_eq c.sa.isLt (by decide))
  rw [hb0, show c.R - 8#64 + BitVec.ofNat 64 8 = c.R from BitVec.sub_add_cancel _ _] at hseg
  exact
    { pc := hB.pc
      fin := hE
      rbp := (hB.m.regs .rbp (.var 49) (by decide)).trans h49
      rbx := (hB.m.regs .rbx (.var 35) (by decide)).trans h35
      r14 := fun _ ↦ (hB.m.regs .r14 (.var 24) (by decide)).trans h24
      segW := hseg
      l1 := fun _ ↦ word 56 25 _ (by decide) (by rw [h25]; rfl) (by decide) (by decide)
      l2 := word 32 26 _ (by decide) (by rw [h26]; rfl) (by decide) (by decide)
      step := ⟨σ2, h2, tb2, hs.mono fun _ h ↦ ObsKit.wp_W H (PutKit.frIn_of (X := XX) H fr_ok) h⟩ }

/-! ## The run -/

/-- **From the hint read again** (`hintL`): the run past `MAX_CELLS`, `ExecError::new` and the
error exit 9593; else put 0's start. -/
theorem hintL_run (T : TCtx ρ k c value base len) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH hintL (OD XX fr) g st) :
    Eventually ρ.tr (TailOut ρ k c value base len) st := by
  obtain ⟨hP, hw⟩ := hA.p
  have hg := hP.1
  have ho := ObsKit.ogh hg
  have hfp : c.fp < 2 ^ 32 := T.H.locals.fpLt
  have h8 := hint_val T.H.toHandlerPre (B := hintL) rfl hdirty hA hg.base hg.sa ho.q T.w8
    (by decide)
  have h12 := hint_val T.H.toHandlerPre (B := hintL) rfl hdirty hA hg.base hg.sa ho.q T.w12
    (by decide)
  have hb32 : base < 2 ^ 32 := lt_of_lt_of_eq (FrameAddress.wordAt_lt T.w8) (by decide)
  have hl32 : len < 2 ^ 32 := lt_of_lt_of_eq (FrameAddress.wordAt_lt T.w12) (by decide)
  have hbase : baseS.eval (hintL.envAt k g st.data) = BitVec.ofNat 64 (c.fp + base) := by
    show BinOp.apply .add .W64 ((hintL.envAt k g st.data).vars 55)
      ((hintL.envAt k g st.data).load 2 8 4) = _
    rw [h8, show (hintL.envAt k g st.data).vars 55 = BitVec.ofNat 64 c.fp from ho.fp, add64]
  have hrun : (SBool.cmp .ult .W64 (.bin .add .W64 baseS (.load 2 12 4)) (.lit 268435457)).eval
      (hintL.envAt k g st.data) = decide (c.fp + base + len ≤ maxCells) := by
    show CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (baseS.eval (hintL.envAt k g st.data))
      ((hintL.envAt k g st.data).load 2 12 4)) (BitVec.ofNat 64 268435457) = _
    rw [hbase, h12, add64, ult_ofNat (by omega) (by decide)]
    unfold maxCells
    exact decide_eq_decide.mpr (by omega)
  refine T.hp.walk hA (On.hintC hg ho.q T.hp rfl (by decide) _) wHintL ⟨trivial, rfl, trivial⟩ ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_,
    fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · -- The run below `MAX_CELLS`: put 0's start.
    have h : (SBool.cmp .ult .W64 (.bin .add .W64 baseS (.load 2 12 4)) (.lit 268435457)).eval
        (hintL.envAt k g st.data) = true := hcd.1
    rw [hrun] at h
    have hB := frame_edge (B := baseC) (σ := σB wHintL.S0)
      (P' := fun g m ↦ PF XX fr (so XX) (fun _ ↦ True) g m ∧ g 35 = BitVec.ofNat 64 (c.fp + base) ∧
        g 49 = BitVec.ofNat 64 len ∧ OW XX g) T.L rfl rfl ⟨rfl, rfl, rfl⟩ rfl hA (fun h ↦ h.1)
      so_seg_own (lookup_none (ks := [35, 49]) rfl (by decide)) ok_hintLBase.1
      (by rw [List.append_nil]; exact ok_hintLBase.2) (fun _ h ↦ by cases h) hm hpc
      fun h ↦ ⟨h, by
        show (sv (σB wHintL.S0) 35).eval _ = _
        rw [ok_base_vals]; exact hbase, by
        show (sv (σB wHintL.S0) 49).eval _ = _
        rw [ok_base_vals]; exact h12,
        by rw [gOf_nk (i := 24) (by rw [ok_base_vals]; rfl)]; exact hw.1,
        by rw [gOf_nk (i := 25) (by rw [ok_base_vals]; rfl)]; exact hw.2.1,
        by rw [gOf_nk (i := 26) (by rw [ok_base_vals]; rfl)]; exact hw.2.2⟩
    have hL := base_at T.H.toHFrame hB
    rw [← word_eq] at hL
    exact .done _ (.inr ⟨of_decide_eq_true h, hL⟩)
  · -- The run past `MAX_CELLS`: `ExecError::new`, then the error exit 9593.
    have h : (SBool.cmp .ult .W64 (.bin .add .W64 baseS (.load 2 12 4)) (.lit 268435457)).eval
        (hintL.envAt k g st.data) = false := hcd.1
    rw [hrun] at h
    have hres : RES = .error .outOfMemory :=
      fl_run_err T.ht (Nat.lt_of_not_le (of_decide_eq_false h))
    obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrcx, hrsi⟩ := ok_hintLErr
    refine (err_leafG T.hp.ok T.hp.full T.hp.hin (os := []) (tag := 6) T.hE T.H.toPieceCore T.L.frIn (A := hintL)
      (B := afterErrR) (restA := [(50, 16)]) rfl rfl rfl hA hP so_seg_own
      (ObsKit.hint_mapped T.H.toHandlerPre rfl ho.q) ho.prog hm hpc hok hlim limErr_ok hcov hrsp
      hrdi hrcx hrsi ok_hintLErr_tag rfl (by decide) (by decide) rfl rfl rfl
      (by decide)).bindR fun st2 h2 ↦ ?_
    rcases h2 with h2 | h2
    · refine T.hp.walk h2 (obs_cut T.hp h2.p) wAfterErrR ⟨trivial, trivial, trivial⟩
        ⟨fun st3 hl ↦ ?_, fun st3 hl ↦ ?_, trivial⟩
      · obtain ⟨hm3, -, hpc3⟩ := hl
        obtain ⟨hB, hEo⟩ := err_exit (fwRs := fwRs) (A := afterErrR) (E := exitErr)
          T.H.toHFrame h2 hm3 hpc3 ok_afterErrR.1 ok_afterErrR.2 rfl rfl rfl rfl rfl exit_dirty
        have h0 : (exitErr.envAt k (gOf [] (afterErrR.envAt k (gC [] [] errRes
            (hintL.envAt k g st.data) st2.data) st2.data)) st3.data).regions[0]? =
            some (c.R - 8#64, FrameAddress.frameBytes + 8) := by
          rw [PutKit.regions_rs (k := k) (B := exitErr) (rest := []) rfl]
          exact congrArg (fun x ↦ some (x, 2808)) hB.p.1
        have hR := errIn_of (ra := .rax) (rb := .rbx) hB h0 (by decide) (by decide)
          rfl rfl
        exact .done _ (.inl (.inr (.inl ⟨9593, by decide, hpc3, _, _, so XX, hres, so_rows, hEo,
          fun _ ↦ hR⟩)))
      · obtain ⟨-, hc, -⟩ := hl
        have h0 : (SBool.not (SBool.cmp .eq .W64 (.var 40) (.lit 18446744073709551615))).eval
            (afterErrR.envAt k (gC [] [] errRes (hintL.envAt k g st.data) st2.data) st2.data) =
              false := hc.1
        rw [niche_ne h2.p.2.2.1] at h0
        exact absurd h0 (by decide)
    · exact .done _ (.inl (.inr (.inr h2)))

/-- **From the observe done**: the hint again, then `hintL_run`. -/
theorem obs_tail (T : TCtx ρ k c value base len) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH obs (OD XX fr) g st) :
    Eventually ρ.tr (TailOut ρ k c value base len) st := by
  obtain ⟨hPF, hw⟩ := hA.p
  refine T.hp.walk hA (obs_cut T.hp hA.p) wObs ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  exact hintL_run T (hintF_leaf (B := hintL) (σ := []) (j := 50) (n := 16) (P' := OD XX fr) T.L
    T.H.toHandlerPre (restA := []) rfl rfl ⟨rfl, rfl, rfl⟩ (by decide) rfl rfl hA
    (fun h ↦ h.1) so_seg_own (lookup_none (ks := []) rfl (by decide))
    (by rw [gOf_nk rfl]; exact (ObsKit.ogh hPF.1).q) ok_obsHintL.1
    (by rw [List.append_nil]; exact ok_obsHintL.2) (fun _ h ↦ by cases h) hm hpc
    fun h ↦ ⟨h, hw.over ⟨rfl, rfl, rfl⟩ rfl⟩)

end

end ProverX64V3Clmul.Execute.SegWalk.FieldLimbs.Obs
