module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.Body
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.Grow
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.InvCall
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.RatVal
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.RatCuts
import ProverAsm.Heavy
public meta import Elf.X64.Sym.Cfg.DecideFast
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.Edge

/-!
# `segments::run`'s serial part (x86-64): `predict`'s ratio

From the ratio's block (798, `rq`) with both cells' words: equal words give the ratio `1`, `c1`'s word zero gives
`None`; else `c2.word * c1.word⁻¹`, through `F64::inv`, gives the ratio when it lies in the base field (`asBase`),
`None` otherwise (`rq_step`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState Cell)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments
open ProverAsm.FieldE (F192 mul mulBase inv64)
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Execute.WalkMem (walkFrame)
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (EntryPre)
open LeanVM.Parameters (E K)

@[expose] public section

/-- `F64::inv`. -/
def invSym : Label := "_RNvMNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6gf2_64NtB2_3F643inv"

/-- `m`'s lanes and `t`'s in the ghosts. -/
def mG (g : Nat → BitVec 64) : F192 := ⟨g 251, g 252, g 250⟩
def tG (g : Nat → BitVec 64) : F192 := ⟨g 253, g 254, g 255⟩

/-- The ghosts of `Rat`, the offset and the cursor. -/
def ratGh : List Nat := [156, 157, 159, 160, 161, 184, 185, 183, 170, 186]

/-- The ratio's edges: the template, and the ghosts `gh` kept. -/
def rtOk (A B : Cut2) (S : SState) (gh : List Nat) : Bool :=
  edOk A B S && gh.all fun j ↦ decide (sv (sg A B S) j = .var j)

end

set_option Elab.async false

public section

/-! ## Words by their lanes -/

theorem lane_eq {q r : K} : q.lane.toBitVec = r.lane.toBitVec ↔ q = r :=
  ⟨fun h ↦ LeanVM.Parameters.K.lane_injective (UInt64.toBitVec_inj.mp h), fun h ↦ h ▸ rfl⟩

theorem word_eq {v w : E} : v = w ↔ v.c0.lane.toBitVec = w.c0.lane.toBitVec ∧ v.c1.lane.toBitVec = w.c1.lane.toBitVec ∧
    v.c2.lane.toBitVec = w.c2.lane.toBitVec := by
  rw [lane_eq, lane_eq, lane_eq]
  exact ⟨fun h ↦ by subst h; exact ⟨rfl, rfl, rfl⟩, fun ⟨h0, h1, h2⟩ ↦ LeanVM.Parameters.E.ext_c h0 h1 h2⟩

theorem lane_zero {q : K} : q.lane.toBitVec = 0#64 ↔ q = 0 := by
  rw [← lane_eq, LeanVM.Parameters.K.lane_zero]
  rfl

theorem word_zero {v : E} : v = 0 ↔ v.c0.lane.toBitVec = 0#64 ∧ v.c1.lane.toBitVec = 0#64 ∧ v.c2.lane.toBitVec = 0#64 := by
  rw [lane_zero, lane_zero, lane_zero]
  exact ⟨fun h ↦ by
    subst h
    exact ⟨LeanVM.Parameters.E.c0_zero, LeanVM.Parameters.E.c1_zero, LeanVM.Parameters.E.c2_zero⟩,
    fun ⟨h0, h1, h2⟩ ↦ LeanVM.Parameters.E.ext_c (h0.trans LeanVM.Parameters.E.c0_zero.symm)
      (h1.trans LeanVM.Parameters.E.c1_zero.symm) (h2.trans LeanVM.Parameters.E.c2_zero.symm)⟩

/-! ## The steps -/

section
variable [Host] {c : Ctx} {X : PredX} {A B : Cut2} {o : Nat} {a : List Arg} {σ : RtState} {g g' : Nat → BitVec 64}
  {st st' : MachineState} {k1 k2 : Cell} {S : SState}

omit [Host] in
theorem Rat.congr (h : Rat k1 k2 g) (hg : ∀ j ∈ ratGh, g' j = g j) : Rat k1 k2 g' :=
  ⟨h.arg, (hg 159 (by decide)).trans h.w0, (hg 160 (by decide)).trans h.w1, (hg 161 (by decide)).trans h.w2,
    (hg 184 (by decide)).trans h.x0, (hg 185 (by decide)).trans h.x1, (hg 183 (by decide)).trans h.x2,
    (hg 170 (by decide)).trans h.n, h.lt, by rw [hg 186 (by decide)]; exact h.s⟩

omit [Host] in
theorem Rat.argG (h : Rat k1 k2 g) {r : K} (hg : ∀ j ∈ ratGh, g' j = g j) (hr : g' 177 = r.lane.toBitVec) : ArgG k2 r g' :=
  ⟨(hg 184 (by decide)).trans h.x0, (hg 185 (by decide)).trans h.x1, (hg 183 (by decide)).trans h.x2,
    (hg 170 (by decide)).trans h.n, h.lt, h.arg.2.1, by rw [hg 186 (by decide)]; exact h.s, hr⟩

omit [Host] in
theorem rt_gh [Kraken.Labels] {gh : List Nat} (h : rtOk A B S gh = true) {E : Env} : edOk A B S = true ∧
    ∀ j ∈ gh, gOf (sg A B S) E j = E.vars j := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨h1, fun j hj ↦ ?_⟩
  show (sv (sg A B S) j).eval E = _
  rw [of_decide_eq_true (List.all_eq_true.mp h2 j hj)]
  rfl

omit [Host] in
/-- `m`'s lanes from their terms. -/
theorem mG_opF [Kraken.Labels] {s : List (Nat × Sym)} (E : Env) (h0 : sv s 251 = BQ.mT 0) (h1 : sv s 252 = BQ.mT 1)
    (h2 : sv s 250 = BQ.mT 2) : mG (gOf s E) = opF BQ.mT E := by
  show (⟨(sv s 251).eval E, (sv s 252).eval E, (sv s 250).eval E⟩ : F192) = _
  rw [h0, h1, h2]
  rfl

omit [Host] in
/-- `t`'s lanes from their terms. -/
theorem tG_opF [Kraken.Labels] {s : List (Nat × Sym)} (E : Env) (h0 : sv s 253 = BQ.tT 0) (h1 : sv s 254 = BQ.tT 1)
    (h2 : sv s 255 = BQ.tT 2) : tG (gOf s E) = opF BQ.tT E := by
  show (⟨(sv s 253).eval E, (sv s 254).eval E, (sv s 255).eval E⟩ : F192) = _
  rw [h0, h1, h2]
  rfl

/-- **An edge of the ratio.** -/
theorem AtP.rt (hpre : EntryPre c) (hL : Layout c) (h : AtP c X A o a σ g st) (hra : A.rs = baseRs)
    (hm : Match (A.envAt c.k g st.data) S st'.data) {gh : List Nat} (hd : rtOk A B S gh = true)
    (hgh : 156 ∈ gh ∧ 157 ∈ gh) (hpc : st'.pc = Host.addrOf (c.k + B.i)) (hrs : B.rs = baseRs)
    (hbd : B.bounds = spillAligned ++ []) (hal : B.aliases = []) :
    AtP c X B o a σ (gOf (sg A B S) (A.envAt c.k g st.data)) st' := by
  obtain ⟨h1, h2⟩ := rt_gh hd (E := A.envAt c.k g st.data)
  exact (h.to0 hpre hL (ra := []) (by rw [hra, List.append_nil]) hm h1 hpc h.loop.oLt
    ((h2 156 hgh.1).trans h.loop.g156) ((h2 157 hgh.2).trans h.loop.g157) h.loop.args hrs hbd hal).1

end

/-! ## The decided checks -/

/-- The first product's edge. -/
@[expose] def mOk (S : SState) : Bool :=
  rtOk rq rm S ratGh && decide (sv (sg rq rm S) 251 = BQ.mT 0 ∧ sv (sg rq rm S) 252 = BQ.mT 1 ∧ sv (sg rq rm S) 250 = BQ.mT 2)

theorem rq_ok : mOk wRq.S1 = true ∧ mOk wRq.S3 = true ∧ mOk wRq.S6 = true ∧ rtOk rq ag wRq.S4 ratGh = true ∧
    sv (sg rq ag wRq.S4) 177 = .lit 1 := by
  decide +kernel

theorem rm_ok : callOk2 [] [(.rax, 173)] [] rm rj 13 wRm.S0 limA [] [] = true ∧
    (rm.dirty ++ limA ++ []).all (covered [] (exOf [(.rax, 173)] []) rm rj) = true ∧
    wRm.S0.reg .rsp = some (.ptr 0 0) ∧ wRm.S0.reg .rdi = some BQ.rdiT := by
  decide +kernel

theorem rj_ok : rtOk rj rk wRj.S0 (173 :: ratGh) = true ∧ sv (sg rj rk wRj.S0) 253 = BQ.tT 0 ∧
    sv (sg rj rk wRj.S0) 254 = BQ.tT 1 ∧ sv (sg rj rk wRj.S0) 255 = BQ.tT 2 := by
  decide +kernel

theorem rk_ok : rtOk rk ag wRk.S2 ratGh = true ∧
    sv (sg rk ag wRk.S2) 177 = BQ.qT 0 := by
  decide +kernel

/-- The ratio's refusals. -/
theorem no_ok : edOk rq pn wRq.S0 = true ∧ edOk rq pn wRq.S2 = true ∧ edOk rq pn wRq.S5 = true ∧ edOk rk pn wRk.S0 = true ∧
    edOk rk pn wRk.S1 = true := by
  decide +kernel

/-- `t` (923): `m` times the inverse. -/
theorem rj_tG [Kraken.Labels] (E : Env) : tG (gOf (sg rj rk wRj.S0) E) = mulBase (mG E.vars) (E.vars 173) := by
  rw [tG_opF E rj_ok.2.1 rj_ok.2.2.1 rj_ok.2.2.2, tT_eval]
  rfl

/-- `c2`'s word's lanes. -/
theorem Rat.cOf [Kraken.Labels] {k1 k2 : Cell} {g : Nat → BitVec 64} (h : Rat k1 k2 g) {E : Env} (hE : E.vars = g) :
    cOfEnv E = laneF k2.word := by
  show (⟨E.vars 184, E.vars 185, E.vars 183⟩ : F192) = ⟨_, _, _⟩
  rw [hE, h.x0, h.x1, h.x2]

/-- The quotient of two words. -/
theorem quot_word {v w : E} {m t : F192} {i : BitVec 64} (hm : m = mul (laneF v).frobenius (laneF v).frobenius.frobenius)
    (hi : i = inv64 (mul (laneF v) m).c0) (ht : t = mulBase m i) : (mul (laneF w) t).toE = w * v⁻¹ := by
  have e : ∀ x : E, (laneF x).toE = x := fun _ ↦ rfl
  have h := quot_toE hm hi ht (rfl : mul (laneF w) t = mul (laneF w) t)
  rwa [e, e] at h

section
variable [Host] {c : Ctx} {X : PredX} {o : Nat} {a : List Arg} {σ : RtState} {g : Nat → BitVec 64}
  {st : MachineState} {k1 k2 : Cell} (hp : Placed code c.k) (hpre : EntryPre c) (hL : Layout c) (hM : PredM c X)
  (hfree : FreeSpec c.rt (c.S + walkFrame)) {R : MachineState → Prop} (kn : ∀ st', Quit c X.y X.u X.es' X.bl X.tb st' → R st')
  (kg : ∀ r σ' g' st', AtP c X ag o a σ' g' st' → ArgG k2 r g' →
    predictOffset X.u.1 (X.at1 c) (X.at2 c) X.f1 o = some (some (o, k2, r)) → Eventually (step1 Host.exe) R st')
  (e1 : X.f1.getD o Cell.unwritten = k1) (e2 : X.u.1.cells ((X.at2 c).fp + o) = k2)
include hp hpre hL hM hfree kn kg e1 e2

/-- **The second product** (923), whose upper limbs decide. -/
theorem rk_step (h : AtP c X rk o a σ g st) (hr : Rat k1 k2 g) (hne : k1.word ≠ k2.word) (hnz : k1.word ≠ 0)
    (hq : (mul (cOfEnv (rk.envAt c.k g st.data)) (tG g)).toE = k2.word * k1.word⁻¹) :
    Eventually (step1 Host.exe) R st := by
  set E := rk.envAt c.k g st.data with hE
  have hl : laneF (k2.word * k1.word⁻¹) = mul (cOfEnv E) (tOfEnv E) := by rw [← hq]; rfl
  have l0 : (k2.word * k1.word⁻¹).c0.lane.toBitVec = (mul (cOfEnv E) (tOfEnv E)).c0 := congrArg F192.c0 hl
  have l1 : (k2.word * k1.word⁻¹).c1.lane.toBitVec = (mul (cOfEnv E) (tOfEnv E)).c1 := congrArg F192.c1 hl
  have l2 : (k2.word * k1.word⁻¹).c2.lane.toBitVec = (mul (cOfEnv E) (tOfEnv E)).c2 := congrArg F192.c2 hl
  have q1 := q1_ev E
  have q2 := q2_ev E
  rw [← l1] at q1
  rw [← l2] at q2
  have hoff : predictOffset X.u.1 (X.at1 c) (X.at2 c) X.f1 o = (asBase (k2.word * k1.word⁻¹)).map fun r ↦ some (o, k2, r) :=
    (off_arg e1 e2 hr.arg).trans (ratio_inv hne hnz)
  have no : ∀ {S : SState} {st' : MachineState}, edOk rk pn S = true → Match E S st'.data →
      st'.pc = Host.addrOf (c.k + 1007) → ¬ ((k2.word * k1.word⁻¹).c1 = 0 ∧ (k2.word * k1.word⁻¹).c2 = 0) →
      Eventually (step1 Host.exe) R st' := fun {S st'} hd hm hpc hn ↦
    (h.nones hpre hL (ra := []) rfl hm hM hp hfree hd hpc (by
      rw [hoff]
      unfold asBase
      rw [ite_eq_right hn]
      rfl)).mono kn
  refine At2.walk hp h.held.at2 wRk ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc', hpc⟩ ↦ ?_, fun st' ⟨hm, hc', hpc⟩ ↦ ?_, fun st' ⟨hm, hc', hpc⟩ ↦ ?_, trivial⟩
  · have h1 := q1.symm.trans hc'.1
    exact no no_ok.2.2.2.1 hm hpc fun ⟨h0, _⟩ ↦ by
      rw [lane_zero.mpr h0] at h1
      exact absurd h1 (by decide)
  · have h1 := q2.symm.trans hc'.1
    exact no no_ok.2.2.2.2 hm hpc fun ⟨_, h0⟩ ↦ by
      rw [lane_zero.mpr h0] at h1
      exact absurd h1 (by decide)
  · have h1 := q1.symm.trans hc'.2.1
    have h2 := q2.symm.trans hc'.1
    have z1 : (k2.word * k1.word⁻¹).c1 = 0 := lane_zero.mp (by simpa using h1)
    have z2 : (k2.word * k1.word⁻¹).c2 = 0 := lane_zero.mp (by simpa using h2)
    obtain ⟨-, hg⟩ := rt_gh rk_ok.1 (E := E)
    refine kg (k2.word * k1.word⁻¹).c0 σ _ st' (h.rt hpre hL rfl hm rk_ok.1 (by decide) hpc rfl rfl rfl) (hr.argG hg ?_) ?_
    · show (sv _ _).eval E = _
      rw [rk_ok.2, l0]
      exact congrArg F192.c0 (qT_eval E)
    · rw [hoff]
      unfold asBase
      rw [ite_eq_left ⟨z1, z2⟩]
      rfl

/-- **After `F64::inv`** (895). -/
theorem rj_step (h : AtP c X rj o a σ g st) (hr : Rat k1 k2 g) (hne : k1.word ≠ k2.word) (hnz : k1.word ≠ 0)
    (hm0 : mG g = mul (laneF k1.word).frobenius (laneF k1.word).frobenius.frobenius)
    (hi : g 173 = inv64 (mul (laneF k1.word) (mG g)).c0) : Eventually (step1 Host.exe) R st := by
  refine At2.walk hp h.held.at2 wRj ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  set E := rj.envAt c.k g st.data with hE
  obtain ⟨-, hg⟩ := rt_gh rj_ok.1 (E := E)
  have hg' : ∀ j ∈ ratGh, gOf (sg rj rk wRj.S0) E j = g j := fun j hj ↦ hg j (List.mem_cons_of_mem _ hj)
  have h1 := h.rt hpre hL rfl hm rj_ok.1 (by decide) hpc rfl rfl rfl
  refine rk_step hp hpre hL hM hfree kn kg e1 e2 h1 (hr.congr hg') hne hnz ?_
  rw [(hr.congr hg').cOf (E := rk.envAt c.k (gOf (sg rj rk wRj.S0) E) st'.data) rfl]
  exact quot_word hm0 hi (rj_tG E)

/-- **The first product** (867), then `F64::inv`. -/
theorem rm_step (hinv : Spec (Kraken.Labels.label! invSym) Field.Inv.InvPre Field.Inv.InvPost)
    (h : AtP c X rm o a σ g st) (hr : Rat k1 k2 g) (hne : k1.word ≠ k2.word) (hnz : k1.word ≠ 0)
    (hm0 : mG g = mul (laneF k1.word).frobenius (laneF k1.word).frobenius.frobenius) :
    Eventually (step1 Host.exe) R st := by
  refine At2.walk hp h.held.at2 wRm ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨hrsp1, hc1, hdf1, -, -⟩ := h.held.atCall hpre hL (ra := []) rfl hm rm_ok.2.2.1 (by
    have := rm_ok.1
    simp only [callOk2, Bool.and_eq_true] at this
    exact this.1.1.1.1.2) limA_fr limA_64
  refine ((h.held.call hpre hL (bs := []) (own' := fun _ ↦ predOwn X g) (B := rj) rfl
    (fun b hb ↦ absurd hb List.not_mem_nil) hm rm_ok.2.2.1 limA_fr limA_64 hpc (Stp := fun _ ↦ False)
    (Qc := Field.Inv.InvPost) (fun m hm ↦ (hinv m hm).mono fun _ h' ↦ .inl h') (inv_pre hc1 hpre hL hrsp1) rfl rfl rfl rfl (σs := []) (res := [(.rax, 173)]) (resM := [])
    (clim := []) (by decide) (by decide) rm_ok.1 rm_ok.2.1 (G := fun _ ↦ False) (fun _ hp ↦ hp.elim)
    fun st2 hq ↦ ?_).mono fun st2 h' ↦ h'.elim id False.elim).bind fun st2 ⟨σ', h2, hq, hs⟩ ↦ ?_
  · obtain ⟨r1, r2, r3⟩ := inv_after hc1 hpre hL hrsp1 hq
    exact ⟨σ, r1, hq.2.2.2.trans hdf1, r2, r3⟩
  · have hg : ∀ j, j ≠ 173 → gC [] [(.rax, 173)] [] (rm.envAt c.k g st.data) st2.data j = g j := fun j hj ↦ by
      rw [gC_gok _ _ _ _ _ j (by simpa [exOf] using hj)]
      rfl
    have g173 : gC [] [(.rax, 173)] [] (rm.envAt c.k g st.data) st2.data 173 = reg st2.data .rax := rfl
    have hrdi : reg st1.data .rdi = (mul (laneF k1.word) (mG g)).c0 := by
      refine (hm.regs .rdi _ rm_ok.2.2.2).trans ((rdiT_eval _).trans ?_)
      have hk : kOfEnv (rm.envAt c.k g st.data) = laneF k1.word := by
        show (⟨_, _, _⟩ : F192) = ⟨_, _, _⟩
        rw [show (rm.envAt c.k g st.data).vars 159 = _ from hr.w0, show (rm.envAt c.k g st.data).vars 160 = _ from hr.w1,
          show (rm.envAt c.k g st.data).vars 161 = _ from hr.w2]
      rw [hk]
      rfl
    generalize gC [] [(.rax, 173)] [] (rm.envAt c.k g st.data) st2.data = g2 at *
    have hl : ∀ j ∈ loopGh, g2 j = g j := fun j hj ↦ hg j fun e ↦ by subst e; revert hj; decide
    have h3 : AtP c X rj o a σ' g2 st2 := ⟨by
      have h2' := h2
      rw [← predOwn_congr hl] at h2'
      exact h2', h.loop.move hL h.held.core hs hl h.loop.oLt ((hg 156 (by decide)).trans h.loop.g156)
        ((hg 157 (by decide)).trans h.loop.g157) h.loop.args⟩
    have hmg : mG g2 = mG g := by
      unfold mG
      rw [hg 251 (by decide), hg 252 (by decide), hg 250 (by decide)]
    refine rj_step hp hpre hL hM hfree kn kg e1 e2 h3
      (hr.congr fun j hj ↦ hg j fun e ↦ by subst e; revert hj; decide) hne hnz (hmg.trans hm0) ?_
    rw [g173, hq.1, hrdi, hmg]

/-- **The ratio's block** (798). -/
theorem rq_step (hinv : Spec (Kraken.Labels.label! invSym) Field.Inv.InvPre Field.Inv.InvPost)
    (h : AtP c X rq o a σ g st) (hr : Rat k1 k2 g) : Eventually (step1 Host.exe) R st := by
  set E := rq.envAt c.k g st.data with hE
  have c0 : (SBool.cmp .eq .W64 (.var 159) (.var 184)).eval E = decide (k1.word.c0 = k2.word.c0) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, ← lane_eq, ← hr.w0, ← hr.x0]
    exact beq_iff_eq
  have c1 : (SBool.cmp .eq .W64 (.var 160) (.var 185)).eval E = decide (k1.word.c1 = k2.word.c1) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, ← lane_eq, ← hr.w1, ← hr.x1]
    exact beq_iff_eq
  have c2 : (SBool.cmp .eq .W64 (.var 161) (.var 183)).eval E = decide (k1.word.c2 = k2.word.c2) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, ← lane_eq, ← hr.w2, ← hr.x2]
    exact beq_iff_eq
  have cz : (SBool.cmp .eq .W64 (.bin .or .W64 (.bin .or .W64 (.var 160) (.var 159)) (.var 161)) (.lit 0)).eval E =
      decide (k1.word = 0) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, word_zero, ← hr.w0, ← hr.w1, ← hr.w2]
    simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, beq_iff_eq]
    show g 160 ||| g 159 ||| g 161 = 0#64 ↔ _
    rw [BitVec.or_eq_zero_iff, BitVec.or_eq_zero_iff]
    tauto
  have no : ∀ {S : SState} {st' : MachineState}, edOk rq pn S = true → Match E S st'.data →
      st'.pc = Host.addrOf (c.k + 1007) → k1.word ≠ k2.word → k1.word = 0 → Eventually (step1 Host.exe) R st' :=
    fun {S st'} hd hm hpc hne hz ↦
      (h.nones hpre hL (ra := []) rfl hm hM hp hfree hd hpc ((off_arg e1 e2 hr.arg).trans (ratio_zero hne hz))).mono kn
  have go : ∀ {S : SState} {st' : MachineState}, mOk S = true → Match E S st'.data →
      st'.pc = Host.addrOf (c.k + 867) → k1.word ≠ k2.word → k1.word ≠ 0 → Eventually (step1 Host.exe) R st' :=
    fun {S st'} hd hm hpc hne hz ↦ by
      obtain ⟨hd, hs⟩ := Bool.and_eq_true_iff.mp hd
      obtain ⟨s0, s1, s2⟩ := of_decide_eq_true hs
      obtain ⟨-, hg⟩ := rt_gh hd (E := E)
      refine rm_step hp hpre hL hM hfree kn kg e1 e2 hinv (h.rt hpre hL rfl hm hd (by decide) hpc rfl rfl rfl)
        (hr.congr hg) hne hz ?_
      have hk : kOfEnv E = laneF k1.word := by
        show (⟨_, _, _⟩ : F192) = ⟨_, _, _⟩
        rw [show E.vars 159 = _ from hr.w0, show E.vars 160 = _ from hr.w1, show E.vars 161 = _ from hr.w2]
      rw [← hk, mG_opF E s0 s1 s2, mT_eval]
  have n0 : k1.word.c0 ≠ k2.word.c0 → k1.word ≠ k2.word := fun h e ↦ h (by rw [e])
  have n1 : k1.word.c1 ≠ k2.word.c1 → k1.word ≠ k2.word := fun h e ↦ h (by rw [e])
  have n2 : k1.word.c2 ≠ k2.word.c2 → k1.word ≠ k2.word := fun h e ↦ h (by rw [e])
  refine At2.walk hp h.held.at2 wRq ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc', hpc⟩ ↦ ?_, fun st' ⟨hm, hc', hpc⟩ ↦ ?_, fun st' ⟨hm, hc', hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc', hpc⟩ ↦ ?_, fun st' ⟨hm, hc', hpc⟩ ↦ ?_, fun st' ⟨hm, hc', hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc', hpc⟩ ↦ ?_, trivial⟩
  · exact no no_ok.1 hm hpc (n0 (of_decide_eq_false (c0.symm.trans (not_T hc'.2.1)))) (of_decide_eq_true (cz.symm.trans hc'.1))
  · exact go rq_ok.1 hm hpc (n0 (of_decide_eq_false (c0.symm.trans (not_T hc'.2.1))))
      (of_decide_eq_false (cz.symm.trans hc'.1))
  · exact no no_ok.2.1 hm hpc (n1 (of_decide_eq_false (c1.symm.trans (not_T hc'.2.1)))) (of_decide_eq_true (cz.symm.trans hc'.1))
  · exact go rq_ok.2.1 hm hpc (n1 (of_decide_eq_false (c1.symm.trans (not_T hc'.2.1))))
      (of_decide_eq_false (cz.symm.trans hc'.1))
  · have w2 := of_decide_eq_true (c2.symm.trans hc'.1)
    have w1 := of_decide_eq_true (c1.symm.trans (not_F hc'.2.1))
    have w0 := of_decide_eq_true (c0.symm.trans (not_F hc'.2.2.1))
    have hw : k1.word = k2.word := LeanVM.Parameters.E.ext_c w0 w1 w2
    obtain ⟨-, hg⟩ := rt_gh rq_ok.2.2.2.1 (E := E)
    refine kg 1 σ _ st' (h.rt hpre hL rfl hm rq_ok.2.2.2.1 (by decide) hpc rfl rfl rfl) (hr.argG hg ?_)
      ((off_arg e1 e2 hr.arg).trans (ratio_one hw))
    show (sv _ _).eval E = _
    rw [rq_ok.2.2.2.2]
    rfl
  · exact no no_ok.2.2.1 hm hpc (n2 (of_decide_eq_false (c2.symm.trans hc'.2.1))) (of_decide_eq_true (cz.symm.trans hc'.1))
  · exact go rq_ok.2.2.1 hm hpc (n2 (of_decide_eq_false (c2.symm.trans hc'.2.1)))
      (of_decide_eq_false (cz.symm.trans hc'.1))

end

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred
