module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.Head
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.Ends
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.RatTab
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Walks2
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.Walks1c

/-!
# `segments::run`'s serial part (x86-64): `predict`'s loop, one offset

From 752 (`pv`, `pv_step`) and 722 (`pc2`, `pc2_step`) the code's byte tests of the two cells are `predictOffset`'s
cases: passed over, refused, or the ratio's block (798, `rq`) with both cells' words (`Rat`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState Cell)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Execute.WalkMem (walkFrame)
open ProverX64V3Clmul.Execute.SegRun (CellAt stateCode)
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (EntryPre)

@[expose] public section

/-- **An argument's cells in the ghosts**: `c1`'s word (159 to 161), `c2`'s word (184, 185, 183), count (170) and state
(186). -/
structure Rat (k1 k2 : Cell) (g : Nat → BitVec 64) : Prop where
  arg : isArg k1 k2
  w0 : g 159 = k1.word.c0.lane.toBitVec
  w1 : g 160 = k1.word.c1.lane.toBitVec
  w2 : g 161 = k1.word.c2.lane.toBitVec
  x0 : g 184 = k2.word.c0.lane.toBitVec
  x1 : g 185 = k2.word.c1.lane.toBitVec
  x2 : g 183 = k2.word.c2.lane.toBitVec
  n : g 170 = BitVec.ofNat 64 k2.count
  lt : k2.count < 2 ^ 32
  s : b8 (g 186) = 2

/-- The state byte's term is the literal `2`. -/
def isW : Sym → Bool
  | .un .trunc .W32 (.bin .merge .W8 _ (.lit 2)) => true
  | _ => false

/-- The ratio's ghosts from `pc2`'s leaves. -/
def ratSg (s : List (Nat × Sym)) : Bool :=
  decide (sv s 156 = .var 156 ∧ sv s 157 = .var 157 ∧ sv s 159 = .var 159 ∧ sv s 160 = .var 160 ∧
    sv s 161 = .var 161 ∧ sv s 170 = .var 162 ∧ sv s 183 = .load 14 16 8 ∧ sv s 184 = .load 14 0 8 ∧
    sv s 185 = .load 14 8 8) && isW (sv s 186)

end

public section

/-! ## The decided checks -/

theorem none_ok : edOk pv pn wPv.S2 = true ∧ edOk pc2 pn wPc2.S0 = true ∧ edOk pc2 pn wPc2.S1 = true ∧ edOk pc2 pn wPc2.S4 = true := by
  decide +kernel

theorem pv_ok : edOk pv pe wPv.S0 = true ∧ edOk pv pl wPv.S0 = true ∧ edOk pv pe wPv.S3 = true ∧ edOk pv pl wPv.S3 = true ∧ nextSg (sg pv pl wPv.S0) = true ∧
    nextSg (sg pv pl wPv.S3) = true := by
  decide +kernel

theorem p2_ok : edOk pc2 pe wPc2.S2 = true ∧ edOk pc2 pl wPc2.S2 = true ∧ edOk pc2 rq0 wPc2.S4 = true ∧
    edOk pc2 rq0 wPc2.S5 = true ∧ edOk pc2 pe wPc2.S6 = true ∧ edOk pc2 pl wPc2.S6 = true := by
  decide +kernel

theorem p2_sg : nextSg (sg pc2 pl wPc2.S2) = true ∧ nextSg (sg pc2 pl wPc2.S6) = true ∧
    ratSg (sg pc2 rq0 wPc2.S4) = true ∧ ratSg (sg pc2 rq0 wPc2.S5) = true := by
  decide +kernel

theorem isW_eval [Host] {E : Env} : ∀ {t : Sym}, isW t = true → b8 (t.eval E) = 2 := by
  intro t h
  unfold isW at h
  split at h
  · simp only [Sym.eval, b8_trunc, b8_merge, b8_lit]
    rfl
  · cases h

/-! ## The tests -/

section
variable [Host] {c : Ctx} {X : PredX} {A : Cut2} {o : Nat} {a : List Arg} {σ : RtState} {g : Nat → BitVec 64}
  {st : MachineState} {k1 k2 : Cell}

/-- What the code knows of the cells, from the ghosts and the window. -/
theorem cells_of {E : Env} (h1 : C1 k1 E.vars) (h2 : CellAt E.mem0 (E.base 14) k2) :
    Cells k1 k2 (E.vars 163) (E.load 14 28 1) (E.vars 162) (E.load 14 24 4) := by
  obtain ⟨-, -, -, l4, l5, l6⟩ := cell_loads h2
  exact ⟨by rw [h1.s, b8_lit], by rw [l5, b8_lit], by rw [h1.n, b32_lit], by rw [l4, b32_lit], h1.lt, l6⟩

/-- The test of `LOW`, both ways. -/
theorem AtP.low (h : AtP c X A o a σ g st) (hM : PredM c X) :
    (SBool.cmp .ult .W32 (.bin .add .W32 (.var 156) (hi32 61)) (.lit 65536)).eval (A.envAt c.k g st.data) =
      decide ((X.at1 c).fp + o < lowCell) :=
  ev_low (E := A.envAt c.k g st.data) h.loop.ghosts.fp1 h.loop.g156 (h.idx1 hM)

theorem AtP.lowT (h : AtP c X A o a σ g st) (hM : PredM c X)
    (hc : (SBool.cmp .ult .W32 (.bin .add .W32 (.var 156) (hi32 61)) (.lit 65536)).eval (A.envAt c.k g st.data) = true) :
    (X.at1 c).fp + o < lowCell :=
  of_decide_eq_true ((h.low hM).symm.trans hc)

theorem AtP.lowF (h : AtP c X A o a σ g st) (hM : PredM c X)
    (hc : (SBool.cmp .ult .W32 (.bin .add .W32 (.var 156) (hi32 61)) (.lit 65536)).eval (A.envAt c.k g st.data) = false) :
    ¬ (X.at1 c).fp + o < lowCell :=
  of_decide_eq_false ((h.low hM).symm.trans hc)

/-- The last offset's test, both ways. -/
theorem AtP.last (h : AtP c X A o a σ g st) (hM : PredM c X) :
    (SBool.cmp .eq .W64 (.var 102) (.bin .add .W64 (.var 156) (.lit 1))).eval (A.envAt c.k g st.data) =
      decide (X.f1.length = o + 1) :=
  ev_last (E := A.envAt c.k g st.data) h.loop.ghosts.f1Len h.loop.g156
    (Nat.lt_of_le_of_lt hM.f1Low (by decide)) h.loop.oLt

theorem AtP.lastT (h : AtP c X A o a σ g st) (hM : PredM c X)
    (hc : (SBool.cmp .eq .W64 (.var 102) (.bin .add .W64 (.var 156) (.lit 1))).eval (A.envAt c.k g st.data) = true) :
    o + 1 = X.f1.length :=
  (of_decide_eq_true ((h.last hM).symm.trans hc)).symm

theorem AtP.lastF (h : AtP c X A o a σ g st) (hM : PredM c X)
    (hc : (SBool.cmp .eq .W64 (.var 102) (.bin .add .W64 (.var 156) (.lit 1))).eval (A.envAt c.k g st.data) = false) :
    o + 1 < X.f1.length := by
  have := of_decide_eq_false ((h.last hM).symm.trans hc)
  have := h.loop.oLt
  omega

end

/-! ## One offset -/

section
variable [Host] {c : Ctx} {X : PredX} {o : Nat} {a : List Arg} {σ : RtState} {g : Nat → BitVec 64}
  {st : MachineState} {k1 k2 : Cell} (hp : PlacedBut 2006 code c.k) (hpre : EntryPre c) (hL : Layout c) (hM : PredM c X)
  (hfree : FreeSpec c.rt (c.S + walkFrame)) {R : MachineState → Prop} (kn : ∀ st', Quit c X.y X.u X.es' X.bl X.tb st' → R st')
  (ke : ∀ a' σ' g' st', AtE c X pe a' σ' g' st' → Eventually (step1 Host.exe) R st')
  (kl : ∀ a' σ' g' st', o + 1 < X.f1.length → AtP c X pl (o + 1) a' σ' g' st' → Eventually (step1 Host.exe) R st')
include hp hpre hL hM hfree kn ke kl

/-- **From 752**: iteration 2's cell unwritten. -/
theorem pv_step (h : AtP c X pv o a σ g st) (hc1 : C1 k1 g) (e1 : X.f1.getD o Cell.unwritten = k1)
    (e2 : X.u.1.cells ((X.at2 c).fp + o) = Cell.unwritten) : Eventually (step1 Host.exe) R st := by
  have hna : ¬ isArg k1 Cell.unwritten := fun h' ↦ by cases h'.2.1
  have skip : (X.at1 c).fp + o < lowCell ∨ touched k1 = false → predTo X (X.at1 c) (X.at2 c) (o + 1) = some a := fun hs ↦ by
    refine predTo_skip h.loop.args ?_
    by_cases hl : (X.at1 c).fp + o < lowCell
    · exact off_low e1 e2 hna hl
    · exact off_skip e1 e2 hl (hs.resolve_left hl) rfl
  have done : ∀ st', o + 1 = X.f1.length → (∃ g', AtE c X pe a σ g' st') → Eventually (step1 Host.exe) R st' :=
    fun st' _ ⟨g', h'⟩ ↦ ke a σ g' st' h'
  have more : ∀ st', o + 1 < X.f1.length → (∃ g', AtP c X pl (o + 1) a σ g' st') → Eventually (step1 Host.exe) R st' :=
    fun st' ho ⟨g', h'⟩ ↦ kl a σ g' st' ho h'
  obtain ⟨k2, hk2⟩ : ∃ k2 : Cell, k2 = Cell.unwritten := ⟨_, rfl⟩
  have hk0 : k2.count = 0 ∧ k2.state = .unwritten := by rw [hk2]; exact ⟨rfl, rfl⟩
  have hC : Cells k1 k2 ((pv.envAt c.k g st.data).vars 163) (BitVec.ofNat 64 0) ((pv.envAt c.k g st.data).vars 162)
      (BitVec.ofNat 64 0) :=
    ⟨by show b8 (g 163) = _; rw [hc1.s, b8_lit], by rw [b8_lit, hk0.2]; rfl, by show b32 (g 162) = _; rw [hc1.n, b32_lit],
      by rw [b32_lit, hk0.1], hc1.lt, by rw [hk0.1]; decide⟩
  have hu : touched k2 = false := by unfold touched; rw [hk0.1, hk0.2]; rfl
  clear hk2
  refine At2.walkB hp h.held.at2 wPv ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc', hpc⟩ ↦ ?_, fun st' ⟨hm, hc', hpc⟩ ↦ ?_, fun st' ⟨hm, hc', hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc', hpc⟩ ↦ ?_, fun st' ⟨hm, hc', hpc⟩ ↦ ?_, fun st' ⟨hm, hc', hpc⟩ ↦ ?_, trivial⟩
  · have ho := h.lastT hM hc'.1
    exact done _ ho (h.ends hpre hL rfl hm pv_ok.1 hpc ho (skip (.inl (h.lowT hM hc'.2.1))))
  · have ho := h.lastF hM hc'.1
    exact more _ ho (h.again hpre hL rfl hm pv_ok.2.1 pv_ok.2.2.2.2.1 hpc ho (skip (.inl (h.lowT hM hc'.2.1))))
  · exfalso
    have hb := hc'.1
    simp only [SBool.eval, Sym.eval, eq_b8, b8_merge, b8_and, b8_lit] at hb
    exact absurd hb (by decide)
  · have ht : touched k1 = true := by
      have h0 : touched k2 = false → touched k1 = true := by
        have hb := hc'.1
        byte_dec k1 k2 hC hb
      exact h0 hu
    exact (h.nones hpre hL rfl hm hM hp hfree none_ok.1 hpc (off_none e1 e2 hna (h.lowF hM hc'.2.2.1) (.inl ht))).mono kn
  · have ht : touched k1 = false := by
      have h0 : touched k2 = false → touched k1 = false := by
        have hb := hc'.2.1
        byte_dec k1 k2 hC hb
      exact h0 hu
    have ho := h.lastT hM hc'.1
    exact done _ ho (h.ends hpre hL rfl hm pv_ok.2.2.1 hpc ho (skip (.inr ht)))
  · have ht : touched k1 = false := by
      have h0 : touched k2 = false → touched k1 = false := by
        have hb := hc'.2.1
        byte_dec k1 k2 hC hb
      exact h0 hu
    have ho := h.lastF hM hc'.1
    exact more _ ho (h.again hpre hL rfl hm pv_ok.2.2.2.1 pv_ok.2.2.2.2.2 hpc ho (skip (.inr ht)))

/-- **From 722**: iteration 2's cell in its window. -/
theorem pc2_step (h : AtP c X pc2 o a σ g st) (hc1 : C1 k1 g) (e1 : X.f1.getD o Cell.unwritten = k1)
    (e2 : X.u.1.cells ((X.at2 c).fp + o) = k2) (hc2 : CellAt st.data.dmem (g 166) k2)
    (kr : ∀ g' st', AtP c X rq o a σ g' st' → Rat k1 k2 g' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hb14 : (pc2.envAt c.k g st.data).base 14 = g 166 := base_14 h.held.baseG (A := pc2) rfl st.data
  have hc2' : CellAt (pc2.envAt c.k g st.data).mem0 ((pc2.envAt c.k g st.data).base 14) k2 := by rw [hb14]; exact hc2
  have hC := cells_of (E := pc2.envAt c.k g st.data) hc1 hc2'
  have kNone : ∀ st' {S : SState}, Match (pc2.envAt c.k g st.data) S st'.data → edOk pc2 pn S = true →
      st'.pc = Host.addrOf (c.k + 1007) → ¬ isArg k1 k2 → ¬ (X.at1 c).fp + o < lowCell →
      (touched k1 = true ∨ touched k2 = true) → Eventually (step1 Host.exe) R st' := fun st' S hm hd hpc hna hl ht ↦
    (h.nones hpre hL rfl hm hM hp hfree hd hpc (off_none e1 e2 hna hl ht)).mono kn
  have kDone : ∀ st' {S : SState}, Match (pc2.envAt c.k g st.data) S st'.data → edOk pc2 pe S = true →
      st'.pc = Host.addrOf (c.k + 989) → o + 1 = X.f1.length →
      predictOffset X.u.1 (X.at1 c) (X.at2 c) X.f1 o = some none → Eventually (step1 Host.exe) R st' :=
    fun st' S hm hd hpc ho hs ↦ by
      obtain ⟨g', h'⟩ := h.ends hpre hL rfl hm hd hpc ho (predTo_skip h.loop.args hs)
      exact ke a σ g' st' h'
  have kMore : ∀ st' {S : SState}, Match (pc2.envAt c.k g st.data) S st'.data → edOk pc2 pl S = true →
      nextSg (sg pc2 pl S) = true → st'.pc = Host.addrOf (c.k + 704) → o + 1 < X.f1.length →
      predictOffset X.u.1 (X.at1 c) (X.at2 c) X.f1 o = some none → Eventually (step1 Host.exe) R st' :=
    fun st' S hm hd hn hpc ho hs ↦ by
      obtain ⟨g', h'⟩ := h.again hpre hL rfl hm hd hn hpc ho (predTo_skip h.loop.args hs)
      exact kl a σ g' st' ho h'
  have kRat : ∀ st' {S : SState}, Match (pc2.envAt c.k g st.data) S st'.data → edOk pc2 rq0 S = true →
      ratSg (sg pc2 rq0 S) = true → st'.pc = Host.addrOf (c.k + 798) → isArg k1 k2 → Eventually (step1 Host.exe) R st' :=
    fun st' S hm hd hs hpc hia ↦ by
      obtain ⟨hs, h186⟩ := Bool.and_eq_true_iff.mp hs
      obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ := of_decide_eq_true hs
      have ev : ∀ {j : Nat} {x : Sym}, sv (sg pc2 rq0 S) j = x →
          gOf (sg pc2 rq0 S) (pc2.envAt c.k g st.data) j = x.eval (pc2.envAt c.k g st.data) := fun hj ↦ by
        show (sv _ _).eval _ = _
        rw [hj]
      obtain ⟨l1, l2, l3, -, -, l6⟩ := cell_loads hc2'
      exact kr _ _ ((h.to0 hpre hL (B := rq0) (ra := [(158, 32), (166, 32)]) rfl hm hd hpc h.loop.oLt
          ((ev s1).trans h.loop.g156) ((ev s2).trans h.loop.g157) h.loop.args rfl rfl rfl).1.tab hpre hL)
        ⟨hia, (ev s3).trans hc1.w0, (ev s4).trans hc1.w1, (ev s5).trans hc1.w2, (ev s8).trans l1, (ev s9).trans l2,
          (ev s7).trans l3, (ev s6).trans (hc1.n.trans (by rw [hia.2.2])), l6, isW_eval h186⟩
  refine At2.walkB hp h.held.at2 wPc2
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc', hpc⟩ ↦ ?_, fun st' ⟨hm, hc', hpc⟩ ↦ ?_, fun st' ⟨hm, hc', hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc', hpc⟩ ↦ ?_, fun st' ⟨hm, hc', hpc⟩ ↦ ?_, fun st' ⟨hm, hc', hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc', hpc⟩ ↦ ?_, fun st' ⟨hm, hc', hpc⟩ ↦ ?_, fun st' ⟨hm, hc', hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc', hpc⟩ ↦ ?_, trivial⟩
  · have ht : ¬ isArg k1 k2 ∧ (touched k1 = true ∨ touched k2 = true) := by
      have hb := And.intro hc'.1 hc'.2.1
      byte_dec k1 k2 hC hb
    exact kNone _ hm none_ok.2.1 hpc ht.1 (h.lowF hM (not_T hc'.2.2.1)) ht.2
  · have ht : ¬ isArg k1 k2 ∧ (touched k1 = true ∨ touched k2 = true) := by
      have hb := And.intro hc'.1 (And.intro hc'.2.1 hc'.2.2.1)
      byte_dec k1 k2 hC hb
    exact kNone _ hm none_ok.2.2.1 hpc ht.1 (h.lowF hM (not_T hc'.2.2.2.1)) ht.2
  · have ht : touched k1 = false ∧ touched k2 = false := by
      have hb := And.intro hc'.2.1 (And.intro hc'.2.2.1 (And.intro hc'.2.2.2.1 hc'.2.2.2.2.1))
      byte_dec k1 k2 hC hb
    exact kDone _ hm p2_ok.1 hpc (h.lastT hM hc'.1)
      (off_skip e1 e2 (h.lowF hM (not_T hc'.2.2.2.2.2.1)) ht.1 ht.2)
  · have ht : touched k1 = false ∧ touched k2 = false := by
      have hb := And.intro hc'.2.1 (And.intro hc'.2.2.1 (And.intro hc'.2.2.2.1 hc'.2.2.2.2.1))
      byte_dec k1 k2 hC hb
    exact kMore _ hm p2_ok.2.1 p2_sg.1 hpc (h.lastF hM hc'.1)
      (off_skip e1 e2 (h.lowF hM (not_T hc'.2.2.2.2.2.1)) ht.1 ht.2)
  · exfalso
    have hb := And.intro hc'.1 (And.intro hc'.2.1 (And.intro hc'.2.2.1 hc'.2.2.2.1))
    byte_dec k1 k2 hC hb
  · have ht : isArg k1 k2 := by
      have hb := And.intro hc'.1 hc'.2.1
      byte_dec k1 k2 hC hb
    exact kRat _ hm p2_ok.2.2.1 p2_sg.2.2.1 hpc ht
  · have ht : ¬ isArg k1 k2 ∧ (touched k1 = true ∨ touched k2 = true) := by
      have hb := And.intro hc'.1 hc'.2.1
      byte_dec k1 k2 hC hb
    exact kNone _ hm none_ok.2.2.2 hpc ht.1 (h.lowF hM (not_T hc'.2.2.1)) ht.2
  · have ht : isArg k1 k2 := by
      have hb := hc'.1
      byte_dec k1 k2 hC hb
    exact kRat _ hm p2_ok.2.2.2.1 p2_sg.2.2.2 hpc ht
  · have ht : ¬ isArg k1 k2 := by
      have hb := hc'.2.1
      byte_dec k1 k2 hC hb
    exact kDone _ hm p2_ok.2.2.2.2.1 hpc (h.lastT hM hc'.1)
      (off_low e1 e2 ht (h.lowT hM (not_F hc'.2.2.1)))
  · have ht : ¬ isArg k1 k2 := by
      have hb := hc'.2.1
      byte_dec k1 k2 hC hb
    exact kMore _ hm p2_ok.2.2.2.2.2 p2_sg.2.1 hpc (h.lastF hM hc'.1)
      (off_low e1 e2 ht (h.lowT hM (not_F hc'.2.2.1)))

end

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred
