module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsC.Setup
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB.Cert

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back` for `MUL`: `written(c)`, first own range

`observe(ac)` with `c` in the first own range: from the cell (`K1`, 4593), its state decides:
linked, the segment given up on, to `reads`' entry; unwritten, to `reads`' entry; written, `a`'s
first own range's test (`EAX`, `ECX` its bounds, ghosts 40, 41) to 6275 or 6287 (`from_K1`).

- `exit_r10`: R10 the segment at an exit;
- `post_reads`, `post_obsA`: `Post` at an exit from `MulMid`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsC

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB (PC AtP AtP.step Lo32 gh_of leaf_kept'
  leaf_none flag_same flag_byte fresh_le base2 zext8_eval ult32v)
open ProverAsm.Model.Segments (SegMem inRange)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (Cell CellState)

@[expose] public section

/-- **At `K1`** (4593): `c` own, its page in range, region 2 its cell; `a`'s first own range's
bounds in ghosts 40, 41. -/
def QK1 [Kraken.Labels] (r : PC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  GhC r g ∧ MulMid r.c r.aa r.ab r.ac r.s d ∧ r.s.own r.ac = true ∧ r.ac / 65536 < r.c.n ∧
    g 63 = cellAddr r.c.pg r.ac ∧ g 40 = BitVec.ofNat 64 r.s.seg.own.1.1 ∧
    g 41 = BitVec.ofNat 64 r.s.seg.own.1.2

end

public section

section
variable [Kraken.Labels] {env : Env} {x : Sym} {st : CellState}

theorem stLinked_eval (hx : x.eval env = BitVec.ofNat 64 (stateCode st)) :
    (SBool.cmp .eq .W32 x (.lit 1)).eval env = decide (st = .linked) := by
  simp only [SBool.eval, Sym.eval, hx]
  cases st <;> decide

theorem stWritten_eval (hx : x.eval env = BitVec.ofNat 64 (stateCode st)) :
    (SBool.cmp .eq .W32 x (.lit 2)).not.eval env = !decide (st = .written) := by
  simp only [SBool.eval, Sym.eval, hx]
  cases st <;> decide

/-- **`a` at least the range's start**, the start in ghost `l`, `a` in ghost `x`. -/
theorem atLeast_eval {l y lo c : Nat} (hl : env.vars l = BitVec.ofNat 64 lo) (hlo : lo < 2 ^ 32)
    (hy : Lo32 (env.vars y) c) :
    ((SBool.cmp .ult .W32 (.var l) (.var y)).or (SBool.cmp .eq .W32 (.var l) (.var y))).eval env =
      decide (lo ≤ c) := by
  have h1 := ObsAB.ult32v' (y := lo) hy hlo
  have h2 := ObsAB.eq32v' (y := lo) hy hlo
  simp only [SBool.eval, Sym.eval, hl, h1, h2]
  by_cases h : lo < c <;> by_cases h' : lo = c <;> simp [h, h'] <;> omega

/-- **`a` past the range's end**, the end in ghost `h`. -/
theorem past_eval {hv y hi c : Nat} (hh : env.vars hv = BitVec.ofNat 64 hi) (hhi : hi < 2 ^ 32)
    (hy : Lo32 (env.vars y) c) :
    (SBool.cmp .ult .W32 (.var y) (.var hv)).not.eval env = decide (hi ≤ c) := by
  have h1 := ult32v (y := hi) hy hhi
  simp only [SBool.eval, Sym.eval, hh, h1]
  apply Bool.eq_iff_iff.2
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  constructor <;> intro <;> omega

end

theorem stateCode_lt (x : CellState) : stateCode x < 256 := by cases x <;> decide

/-- A slot's own cell, through `slot`. -/
theorem slot_own_fst {s : SegMem GPow} {c : Nat} (h : s.own c = true) :
    (s.slot c).1 = s.mem.cells c := by rw [slot_own_eq h]

theorem no_alias {B : Cut2} {P : Sym × Nat × Int → Prop} (h : B.aliases = []) :
    ∀ q ∈ B.aliases, P q := by
  rw [h]; intro q hq; cases hq

/-- An exit's edge check. -/
theorem exit_edge {σ : List (Nat × Sym)} {A B : Cut2} {S : SState} (h : exitOk σ A B S = true) :
    edgeOk2 σ A B 2 S A.dirty = true := by
  simp only [exitOk, Bool.and_eq_true] at h
  exact h.1

variable [Host] {ρ : RunCfg} {k : Nat} {r : PC} {g : Nat → BitVec 64} {st : MachineState}

/-- **R10 at an exit**: the segment. -/
theorem exit_r10 {B : Cut2} {Q : (Nat → BitVec 64) → MachineData → Prop}
    {more : List (Nat × Nat)} (hB : AtP k r B Q g st) (hrs : B.rs = ObsAB.rsFS ++ more)
    (hg : r.Gh g) (h10 : B.S.reg .r10 = some (.ptr 1 0)) : reg st.data .r10 = r.c.sa := by
  show st.data.regs.get64 .r10 = _
  rw [hB.m.regs .r10 _ h10]
  show (B.envAt k g st.data).base 1 + BitVec.ofInt 64 0 = _
  rw [ObsAB.PC.base1 hrs hg, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- `MulMid` and R10 the segment: `ReadsPre`. -/
theorem readsPre_of {c : OpCtx} {aa ab ac : Nat} {s : SegMem GPow} {m : MachineData}
    (M : MulMid c aa ab ac s m) (h10 : reg m .r10 = c.sa) : ReadsPre c false aa ab ac s m :=
  { M with r10 := h10 }

/-- `MulMid` and R10 the segment: `ObsAPre`. -/
theorem obsAPre_of {c : OpCtx} {aa ab ac : Nat} {s : SegMem GPow} {m : MachineData}
    (M : MulMid c aa ab ac s m) (h10 : reg m .r10 = c.sa) : ObsAPre c aa ab ac s m :=
  { M with r10 := h10 }

/-- **From `K1`**: `c`'s cell's state decides; written, `a`'s first own range's test. -/
theorem from_K1 (Y : r.Run ρ) (hp : Placed code k) (P : r.Pre) (hA : AtP k r K1 (QK1 r) g st) :
    Eventually ρ.tr (Post ρ k r.c r.aa r.ab r.ac r.s) st := by
  obtain ⟨hg, M, hown, hpg, h63, h40, h41⟩ := hA.p
  obtain ⟨σ1, h1, tb1, H, hF⟩ := M.held
  obtain ⟨-, hcell, -⟩ := slot_own H hown hpg
  have hrs : K1.rs = ObsAB.rsFS ++ ObsAB.cellR := rfl
  have hb2 : (K1.envAt k g st.data).base 2 = cellAddr r.c.pg r.ac := (base2 hrs).trans h63
  have hst : (Sym.load 2 28 1).eval (K1.envAt k g st.data) =
      BitVec.ofNat 64 (stateCode (r.s.slot r.ac).1.state) := Get.load_of hb2 hcell.state
  have hz := zext8_eval hst (stateCode_lt _)
  have hobs := observe_own (s := r.s) hown
  rw [← slot_own_fst hown] at hobs
  have hkeep := observe_keeps r.s r.ac
  -- `a` in R12's ghost, the first own range's bounds below `2^32`
  have haa : Lo32 (g 12) r.aa := ObsAB.lo_aa P hA
  have hsw := ObsAB.segWords H
  have hlo : r.s.seg.own.1.1 < 2 ^ 32 := (FrameAddress.wordAt_lt hsw.2.2.1).trans_eq (by norm_num)
  have hhi : r.s.seg.own.1.2 < 2 ^ 32 :=
    (FrameAddress.wordAt_lt hsw.2.2.2.1).trans_eq (by norm_num)
  have hv40 : (K1.envAt k g st.data).vars 40 = BitVec.ofNat 64 r.s.seg.own.1.1 := h40
  have hv41 : (K1.envAt k g st.data).vars 41 = BitVec.ofNat 64 r.s.seg.own.1.2 := h41
  have hv12 : Lo32 ((K1.envAt k g st.data).vars 12) r.aa := haa
  have hlow := atLeast_eval (y := 12) hv40 hlo hv12
  have hpast := past_eval (y := 12) hv41 hhi hv12
  have hin : inRange (r.s.observe r.ac).2.seg.own.1 r.aa =
      (decide (r.s.seg.own.1.1 ≤ r.aa) && !decide (r.s.seg.own.1.2 ≤ r.aa)) := by
    rw [hkeep.2.1]
    apply Bool.eq_iff_iff.2
    simp only [inRange, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, decide_eq_true_eq,
      Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_le]
  have hexit := exits_r10
  -- a leaf at an exit with nothing written: `MulMid` kept, R10 the segment
  have keepAt : ∀ {B : Cut2} {S : SState} {st1 : MachineState} {σ : List (Nat × Sym)},
      Match (K1.envAt k g st.data) S st1.data → st1.pc = Host.addrOf (k + B.i) →
      edgeOk2 σ K1 B 2 S K1.dirty = true → ObsAB.CutOk B [] → B.aliases = [] →
      σ.lookup 17 = none ∧ σ.lookup 20 = none ∧ σ.lookup 56 = none ∧ σ.lookup 57 = none →
      B.S.reg .r10 = some (.ptr 1 0) → writesWithin S [] = true →
      MulMid r.c r.aa r.ab r.ac r.s st1.data ∧ reg st1.data .r10 = r.c.sa :=
    fun {B S st1 σ} hm hpc hok hBk hal hσ h10 hw ↦ by
      have hB := AtP.step (Q' := fun _ d ↦ MulMid r.c r.aa r.ab r.ac r.s d) hA hm hpc hok K1_ok
        hBk (fresh_le (by rw [hBk.rs]; decide)) (no_alias hal) (gh_of hg.toGh hσ)
        fun hr hdf h12 hbp h15 ↦ MulMid.frame P.op M (leaf_kept' hA hm)
          (fun p _ ↦ leaf_none hA hm hw p) hr (hdf.trans M.df) h12 hbp h15
      exact ⟨hB.p, exit_r10 hB hBk.rs (gh_of hg.toGh hσ) h10⟩
  refine At2.walkE Y.ok hp hA (Y.cut_own (Y.ranges) hg.toGh rfl hown hpg h63) wK1 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_,
      trivial⟩
  · -- linked: given up on, to `reads`' entry
    obtain ⟨hm, hc, hpc⟩ := hl
    have h0 : (SBool.cmp .eq .W32 (Sym.un (.zext .W8) .W32 (.load 2 28 1)) (.lit 1)).eval
        (K1.envAt k g st.data) = true :=
      hc.1
    rw [stLinked_eval hz] at h0
    have hlk : (r.s.slot r.ac).1.state = .linked := of_decide_eq_true h0
    simp only [hlk, ↓reduceIte] at hobs
    have hok : edgeOk2 [] K1 XR 2 wK1.S0 K1.dirty = true := exit_edge ok_K1.1
    have hQ : rspOf st1.data = r.c.R → st1.data.df = st.data.df →
        reg st1.data .r12 = reg st.data .r12 → reg st1.data .rbp = reg st.data .rbp →
        reg st1.data .r15 = reg st.data .r15 →
        MulMid r.c r.aa r.ab r.ac r.s.abandon st1.data := fun hr hdf h12 hbp h15 ↦
      MulMid.abandon P.op M (leaf_kept' hA hm)
        ((flag_same hA hrs hg.toGh hm wr_K1.1.1).mono fun _ h ↦ .inr h)
        (flag_byte hrs hg.toGh hm wr_K1.1.2) hr (hdf.trans M.df) h12 hbp h15
    have hB : AtP k r XR (fun _ d ↦ MulMid r.c r.aa r.ab r.ac r.s.abandon d)
        (gOf [] (K1.envAt k g st.data)) st1 :=
      AtP.step (B := XR) (Q' := fun _ d ↦ MulMid r.c r.aa r.ab r.ac r.s.abandon d) hA hm hpc hok
        K1_ok XR_ok (fresh_le (by decide)) (no_alias rfl) (gh_of hg.toGh ⟨rfl, rfl, rfl, rfl⟩) hQ
    refine .done _ (.inl ⟨hpc, by rw [hobs, hlk]; decide, ?_⟩)
    rw [hobs]
    exact readsPre_of hB.p (exit_r10 hB XR_ok.rs (gh_of hg.toGh ⟨rfl, rfl, rfl, rfl⟩) hexit.1)
  · -- unwritten: kept, to `reads`' entry
    obtain ⟨hm, hc, hpc⟩ := hl
    have h2 : (SBool.cmp .eq .W32 (Sym.un (.zext .W8) .W32 (.load 2 28 1)) (.lit 2)).not.eval
        (K1.envAt k g st.data) =
      true := hc.1
    have h0 : (SBool.cmp .eq .W32 (Sym.un (.zext .W8) .W32 (.load 2 28 1)) (.lit 1)).eval
        (K1.envAt k g st.data) = false :=
      hc.2.1
    rw [stWritten_eval hz] at h2
    rw [stLinked_eval hz] at h0
    have hlk : ¬ (r.s.slot r.ac).1.state = .linked := of_decide_eq_false h0
    have hnw : ¬ (r.s.slot r.ac).1.state = .written := by simpa using h2
    simp only [hlk, ↓reduceIte] at hobs
    obtain ⟨hM, h10⟩ := keepAt (B := XR) hm hpc (exit_edge ok_K1.2.1) XR_ok rfl
      ⟨rfl, rfl, rfl, rfl⟩ hexit.1 wr_K1.2.1
    exact .done _ (.inl ⟨hpc, by rw [hobs]; exact hnw, by rw [hobs]; exact readsPre_of hM h10⟩)
  · -- written, `a` past the first own range: 6287
    obtain ⟨hm, hc, hpc⟩ := hl
    have hp1 : (SBool.cmp .ult .W32 (.var 12) (.var 41)).not.eval (K1.envAt k g st.data) = true :=
        hc.1
    have hw2 : (SBool.cmp .eq .W32 (Sym.un (.zext .W8) .W32 (.load 2 28 1)) (.lit 2)).not.eval
        (K1.envAt k g st.data) =
      false := hc.2.2.1
    rw [stWritten_eval hz] at hw2
    have hw : (r.s.slot r.ac).1.state = .written := by simpa using hw2
    have hlk : ¬ (r.s.slot r.ac).1.state = .linked := by rw [hw]; decide
    simp only [hlk, ↓reduceIte] at hobs
    rw [hpast] at hp1
    obtain ⟨hM, h10⟩ := keepAt (B := X2) hm hpc (exit_edge ok_K1.2.2.1) X2_ok rfl
      ⟨rfl, rfl, rfl, rfl⟩ hexit.2.2 wr_K1.2.2.1
    refine .done _ (.inr (.inl ⟨.inr ⟨hpc, ?_⟩, by rw [hobs]; exact hw,
      by rw [hobs]; exact obsAPre_of hM h10⟩))
    rw [hin, hp1]
    simp
  · -- written, `a` in the first own range: 6275
    obtain ⟨hm, hc, hpc⟩ := hl
    have hp1 : (SBool.cmp .ult .W32 (.var 12) (.var 41)).not.eval (K1.envAt k g st.data) =
        false := hc.1
    have hl1 : ((SBool.cmp .ult .W32 (.var 40) (.var 12)).or
        (SBool.cmp .eq .W32 (.var 40) (.var 12))).eval
        (K1.envAt k g st.data) = true := hc.2.1
    have hw2 : (SBool.cmp .eq .W32 (Sym.un (.zext .W8) .W32 (.load 2 28 1)) (.lit 2)).not.eval
        (K1.envAt k g st.data) =
      false := hc.2.2.1
    rw [stWritten_eval hz] at hw2
    have hw : (r.s.slot r.ac).1.state = .written := by simpa using hw2
    have hlk : ¬ (r.s.slot r.ac).1.state = .linked := by rw [hw]; decide
    simp only [hlk, ↓reduceIte] at hobs
    rw [hpast] at hp1
    rw [hlow] at hl1
    obtain ⟨hM, h10⟩ := keepAt (B := X1) hm hpc (exit_edge ok_K1.2.2.2.1) X1_ok rfl
      ⟨rfl, rfl, rfl, rfl⟩ hexit.2.1 wr_K1.2.2.1
    refine .done _ (.inr (.inl ⟨.inl ⟨hpc, ?_⟩, by rw [hobs]; exact hw,
      by rw [hobs]; exact obsAPre_of hM h10⟩))
    rw [hin, hl1, hp1]
    rfl
  · -- written, `a` below the first own range: 6287
    obtain ⟨hm, hc, hpc⟩ := hl
    have hl1 : ((SBool.cmp .ult .W32 (.var 40) (.var 12)).or
        (SBool.cmp .eq .W32 (.var 40) (.var 12))).eval
        (K1.envAt k g st.data) = false := hc.1
    have hw2 : (SBool.cmp .eq .W32 (Sym.un (.zext .W8) .W32 (.load 2 28 1)) (.lit 2)).not.eval
        (K1.envAt k g st.data) =
      false := hc.2.1
    rw [stWritten_eval hz] at hw2
    have hw : (r.s.slot r.ac).1.state = .written := by simpa using hw2
    have hlk : ¬ (r.s.slot r.ac).1.state = .linked := by rw [hw]; decide
    simp only [hlk, ↓reduceIte] at hobs
    rw [hlow] at hl1
    obtain ⟨hM, h10⟩ := keepAt (B := X2) hm hpc (exit_edge ok_K1.2.2.2.2) X2_ok rfl
      ⟨rfl, rfl, rfl, rfl⟩ hexit.2.2 wr_K1.2.2.2
    refine .done _ (.inr (.inl ⟨.inr ⟨hpc, ?_⟩, by rw [hobs]; exact hw,
      by rw [hobs]; exact obsAPre_of hM h10⟩))
    rw [hin, hl1]
    simp

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsC
