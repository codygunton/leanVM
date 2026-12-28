module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB.B1

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back` for `MUL`: `written(b)`, first own range

From `PB1` the own cell (`CB1`); from `CB1` the exits: `get(k)`'s if `a`'s and `b`'s written
differ, `reads`' if not.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (wordAt_lt toNat_ofNat_lt)
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Model.Segments (SegMem inRange)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (Cell CellState)

public section

variable [Host] {ρ : RunCfg} {k : Nat} {r : PC} {g : Nat → BitVec 64} {st : MachineState}

omit [Host] in
/-- `observe`'s cell is `slot`'s. -/
theorem observe_fst (s : SegMem GPow) (c : Nat) : (s.observe c).1 = (s.slot c).1 := by
  rw [observe_eq]; unfold obsOf; split <;> (try split) <;> rfl

omit [Host] in
theorem hasB_slot (r : PC) :
    hasB r.s r.aa r.ab = (((sA r).slot r.ab).1.state == .written) := by
  rw [hasB_eq, observe_fst]

theorem xj_of {σ : List (Nat × Sym)} {env : Env} (h : σ.lookup 64 = none) (hX : XJ r env.vars) :
    XJ r (gOf σ env) := by unfold XJ at *; rw [gOf_var h]; exact hX

/-- **From `CB1`**: `b`'s cell's state; linked, the segment given up on; the exits. -/
theorem from_CB1 (Y : r.Run ρ) (hp : Placed code k) (P : r.Pre) (hA : AtP k r CB1 (QCB1 r) g st) :
    Eventually ρ.tr (TX ρ k r) st := by
  obtain ⟨hg, M, hown, hpg, h63, hX⟩ := hA.p
  obtain ⟨σ1, h1, tb1, H, hF⟩ := M.held
  obtain ⟨-, hcell, -⟩ := slot_own H hown hpg
  have hrs : CB1.rs = rsFS ++ cellR := rfl
  have hb2 : (CB1.envAt k g st.data).base 2 = cellAddr r.c.pg r.ab := (base2 hrs).trans h63
  have hst : (Sym.load 2 28 1).eval (CB1.envAt k g st.data) =
      BitVec.ofNat 64 (stateCode ((sA r).slot r.ab).1.state) := Get.load_of hb2 hcell.state
  have hz := zext8_eval hst (stateCode_lt _)
  have hC2 := code2_eval (env := CB1.envAt k g st.data) (r := r) (by rw [envAt_vars]; exact hX)
  have hS2 := st2_eval (x := Sym.un (.zext .W8) .W32 (.load 2 28 1)) hz
  have hLk := Get.st1b_eval hz
  have hobs := observe_own (s := sA r) hown
  rw [← slot_own_fst hown] at hobs
  have hB := hasB_slot r
  refine At2.walkE Y.ok hp hA (Y.cut_own (Y.ranges.trans (SegMem.observe_ranges _ _)) hg rfl hown hpg h63) wCB1 ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  all_goals obtain ⟨hm, hc, hpc⟩ := hl
  all_goals simp only [CondsOk, AllOf, flags_ne_eval, hC2, hS2, hLk, and_true,
    decide_eq_true_eq, decide_eq_false_iff_not] at hc
  · -- `a` written, `b` linked: given up on, `get(k)`
    obtain ⟨ha, hlk⟩ := hc
    simp only [hlk, ↓reduceIte] at hobs
    refine to_XK hA CB1_ok hg hX hm hpc ok_CB1_XK0.1 (fun hr hdf h12 hbp h15 ↦ ?_) ?_
    · rw [obsAB_eq, hobs]
      exact MulMid.abandon P.op M (leaf_kept' hA hm)
        ((flag_same hA hrs hg hm wr_ab.2.2.2.1.1).mono fun _ h ↦ .inr h)
        (flag_byte hrs hg hm wr_ab.2.2.2.1.2) hr (hdf.trans M.df) h12 hbp h15
    · rw [ha, hB, hlk]; decide
  · -- neither written, `b` linked: given up on, `reads`
    obtain ⟨ha, hlk⟩ := hc
    simp only [hlk, ↓reduceIte] at hobs
    refine to_XR hA CB1_ok hg hX hm hpc ok_CB1_XR0.1 (fun hr hdf h12 hbp h15 ↦ ?_) ?_
    · rw [obsAB_eq, hobs]
      exact MulMid.abandon P.op M (leaf_kept' hA hm)
        ((flag_same hA hrs hg hm wr_ab.2.2.2.1.1).mono fun _ h ↦ .inr h)
        (flag_byte hrs hg hm wr_ab.2.2.2.1.2) hr (hdf.trans M.df) h12 hbp h15
    · rw [ha, hB, hlk]; decide
  · -- not linked, the written different: kept, `get(k)`
    obtain ⟨hne, hlk⟩ := hc
    simp only [hlk, ↓reduceIte] at hobs
    refine to_XK hA CB1_ok hg hX hm hpc ok_CB1_XK1.1 (fun hr hdf h12 hbp h15 ↦ ?_) ?_
    · rw [obsAB_eq, hobs]
      exact MulMid.frame P.op M (leaf_kept' hA hm)
        (fun p _ ↦ leaf_none hA hm wr_none.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p) hr (hdf.trans M.df)
        h12 hbp h15
    · rw [hB]
      intro h; rw [h] at hne
      revert hne; cases (((sA r).slot r.ab).1.state) <;> decide
  · -- not linked, the written the same: kept, `reads`
    obtain ⟨hne, hlk⟩ := hc
    simp only [hlk, ↓reduceIte] at hobs
    refine to_XR hA CB1_ok hg hX hm hpc ok_CB1_XR1.1 (fun hr hdf h12 hbp h15 ↦ ?_) ?_
    · rw [obsAB_eq, hobs]
      exact MulMid.frame P.op M (leaf_kept' hA hm)
        (fun p _ ↦ leaf_none hA hm wr_none.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p) hr (hdf.trans M.df)
        h12 hbp h15
    · rw [hB]
      revert hne; cases hasA r.s r.aa <;> cases (((sA r).slot r.ab).1.state) <;> decide

/-- **From `PB1`**: the page's pointer, the cell. -/
theorem from_PB1 (Y : r.Run ρ) (hp : Placed code k) (P : r.Pre) (hA : AtP k r PB1 (QPB r) g st)
    {T : MachineState → Prop}
    (hnext : ∀ {g' st'}, AtP k r CB1 (QCB1 r) g' st' → Eventually ρ.tr T st') :
    Eventually ρ.tr T st := by
  obtain ⟨hg, M, hown, hi, h60, hX⟩ := hA.p
  obtain ⟨σ1, h1, tb1, H, hF⟩ := M.held
  obtain ⟨hslot, -, -⟩ := slot_own H hown hi
  have hptr : (Sym.load 2 0 8).eval (PB1.envAt k g st.data) = r.c.pg (r.ab / 65536) := by
    have hw : WordAt st.data.dmem (g 60 + BitVec.ofNat 64 0) 8 (r.c.pg (r.ab / 65536)).toNat := by
      rw [h60, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, ← pageCells_eq]
      exact hslot
    rw [Get.load_of (base2 PB1_ok.rs) hw, ofNat_toNat]
  have hab : r.ab < 2 ^ 64 := by
    have := P.pre.abLt; unfold ProverAsm.Model.Execute.maxCells at this; omega
  have hcell : (cellA 57).eval (PB1.envAt k g st.data) = cellAddr r.c.pg r.ab :=
    (cellA_eval hptr hg.ab hab).trans (cellAddr_eq _ _).symm
  refine At2.walkE Y.ok hp hA (Y.cut_slot hg rfl hi h60) wPB1 ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hsame := leaf_none hA hm wr_none.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hg' : r.Gh (gOf (σcell 57) (PB1.envAt k g st.data)) := gh_of hg ⟨rfl, rfl, rfl, rfl⟩
  have h63 : gOf (σcell 57) (PB1.envAt k g st.data) 63 = cellAddr r.c.pg r.ab := hcell
  have h71 : gOf (σcell 57) (PB1.envAt k g st.data) 71 = r.c.pg (r.ab / 65536) := hptr
  have h57 : gOf (σcell 57) (PB1.envAt k g st.data) 57 = BitVec.ofNat 64 r.ab := hg'.ab
  refine hnext (AtP.toNew (σ := σcell 57) hA PB1_ok CB1_ok hg hm hpc ok_PB1_CB1.1
    ⟨rfl, rfl, rfl, rfl⟩ h63 (cell_region H hF hi)
    (cellAl_alias rfl rfl h57 hab h71 (by rw [h63, cellAddr_eq]))
    fun hr hdf h12 hbp h15 ↦ ⟨hg', MulMid.frame P.op M (leaf_kept' hA hm) (fun p _ ↦ hsame p) hr
      (hdf.trans M.df) h12 hbp h15, hown, hi, h63, xj_of rfl hX⟩)

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB
