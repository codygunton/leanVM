module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.StepsLoop
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.TwoEnd
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalksD

/-!
# `segments::run`'s serial part (x86-64): from iteration 2 to `predict`'s loop

`two_pred`: in a pass that dispatches, from the return of the walk to iteration 2 (373, `Two373`) to the head of `predict`'s loop (704,
`PredAt704`), or a failed allocation. `steps_start`: from iteration 2's cursors (549) through the first step.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Walk Prediction Arg execInterp execDriver prep)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Execute.WalkMem (walkFrame LanesPin)
open ProverX64V3Clmul.Hints (inRange_off)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred (PCore PHeld base_13 base_14 limA_fr limA_64 ev_hi32 ev_lo32)

@[expose] public section

/-- The least of the two counts. -/
def mnS : Sym := .ite (.cmp .ult .W64 (.var 64) (.var 108)) (.var 64) (.var 108)

/-- To 566: the count, the first cursors' windows. -/
def σ0 : List (Nat × Sym) := [(132, mnS), (133, .var 109), (134, .var 65)]

/-- To `malloc`: the first step. -/
def σm : List (Nat × Sym) := [(136, .bin .sub .W64 (.load 13 0 8) (.load 14 0 8))]

/-- To the loop, the first step stored. -/
def σf : List (Nat × Sym) :=
  [(137, .lit 1), (138, .lit 4), (139, .ptr 13 0), (142, .bin .add .W64 (.var 109) (.bin .mul .W64 (.lit 1) (.lit 8))),
    (143, .bin .add .W64 (.var 65) (.bin .mul .W64 (.lit 1) (.lit 8)))]

/-- To the end, one stream. -/
def σg : List (Nat × Sym) := [(132, .lit 1), (141, .lit 4), (140, .ptr 13 0)]

/-- The test of the frame and of `next_free`. -/
def upB : SBool :=
  .not (.cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 dnfS (.ite (.cmp .ult .W32 (lo32 106) (lo32 62)) (.lit 1) (.lit 0)))
    (.bin .merge .W8 (hi32 61) (.ite (.or (.cmp .ult .W32 (hi32 105) (hi32 61)) (.cmp .eq .W32 (hi32 105) (hi32 61))) (.lit 1) (.lit 0))))
    (.lit 0))

/-- The ghosts before the steps' `Vec`. -/
def mFx (j : Nat) : Bool := decide (j < 110 ∨ j = 132)

end

public section

/-- The checks of the edges from the pass's start: each leaf's writes and ghosts fit the next cut. -/
theorem start_edges : (edgeOk2 σ0 a2j d0 13 wSj.S2 Pred.limA = true ∧ (a2j.dirty ++ Pred.limA).all (covered σ0 [] a2j d0) = true) ∧
    (callOk2 σm [(.rax, 135)] [] (d0.withRet 583) dm 13 wS0.S0 limR [] [] = true ∧
      ((d0.withRet 583).dirty ++ limR ++ []).all (covered σm (exOf [(.rax, 135)] []) (d0.withRet 583) dm) = true) ∧
    (edgeOk2 [] (dm.withRet 5020) dm2 13 wSm.S1 Pred.limA = true ∧
      ((dm.withRet 5020).dirty ++ Pred.limA).all (covered [] [] (dm.withRet 5020) dm2) = true) ∧
    (edgeOk2 σf dm2 dl 13 wSn.S0 (Pred.limA ++ [(13, 0, 8)]) = true ∧ (dm2.dirty ++ Pred.limA).all (covered σf [] dm2 dl) = true) ∧
    (edgeOk2 σg dm2 dj 13 wSn.S1 (Pred.limA ++ [(13, 0, 8)]) = true ∧ (dm2.dirty ++ Pred.limA).all (covered σg [] dm2 dj) = true) := by
  decide +kernel

/-- The tests before the steps' `Vec` that fail, to the drops (1021). -/
theorem quit_starts : (edgeOk2 [] a2j pn3 13 wSj.S0 Pred.limA = true ∧ (a2j.dirty ++ Pred.limA).all (covered [] [] a2j pn3) = true) ∧
    edgeOk2 [] (d0.withRet 583) pn3 13 wS0.S1 Pred.limA = true ∧
    ((d0.withRet 583).dirty ++ Pred.limA).all (covered [] [] (d0.withRet 583) pn3) = true := by
  decide +kernel

/-- Checks of the leaves from the pass's start: the registers of two calls, two cuts that meet `stFree`, writes in the frame, and ghost 136 at the word that the last two leaves write. -/
theorem start_leaves : (wS0.S0.reg .rsp = some (.ptr 0 0) ∧ wS0.S0.reg .rdi = some (.lit 32)) ∧
    wSm.S0.reg .rdi = some (.lit 8) ∧ stFree none dm.S = true ∧ stFree none d0.S = true ∧ Prep.FrLim limR ∧
    (∀ i < 8, findWrite 13 (0 + i) wSn.S0.mem = some (.var 136, i)) ∧ ∀ i < 8, findWrite 13 (0 + i) wSn.S1.mem = some (.var 136, i) := by
  decide +kernel

/-- The ghosts that stay on the edges from the pass's start, and that each edge sets none below 45. -/
theorem start_ghosts : (∀ j ∈ stGh, sv σ0 j = .var j) ∧ (∀ j ∈ stGh, sv σf j = .var j) ∧ (∀ j ∈ stGh, sv σg j = .var j) ∧
    (∀ q ∈ σ0, 45 ≤ q.1) ∧ (∀ q ∈ σf, 45 ≤ q.1) ∧ (∀ q ∈ σg, 45 ≤ q.1) ∧ (∀ j ∈ stGh, mFx j = true) ∧
    ∀ j ∈ 132 :: stGh, sv [] j = .var j := by
  decide

/-- `<` in 32 bits. -/
theorem ult32 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    CmpOp.apply .ult .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [CmpOp.apply, low, Width.bits, BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  exact decide_eq_decide.mpr (by omega)

/-- The test fails just when the frame did not grow or `next_free` went down. -/
theorem upB_eval [Host] {E : Env} {f1 f2 n1 n2 : Nat} (h61 : (E.vars 61).toNat / 2 ^ 32 = f1)
    (h105 : (E.vars 105).toNat / 2 ^ 32 = f2) (h62 : (E.vars 62).toNat % 2 ^ 32 = n1) (h106 : (E.vars 106).toNat % 2 ^ 32 = n2) :
    upB.eval E = !decide (f1 < f2 ∧ n1 ≤ n2) := by
  have l1 : f1 < 2 ^ 32 := by have := (E.vars 61).isLt; omega
  have l2 : f2 < 2 ^ 32 := by have := (E.vars 105).isLt; omega
  have l3 : n1 < 2 ^ 32 := by omega
  have l4 : n2 < 2 ^ 32 := by omega
  have c1 : (SBool.cmp .ult .W32 (lo32 106) (lo32 62)).eval E = decide (n2 < n1) := by
    show CmpOp.apply .ult .W32 ((lo32 106).eval E) ((lo32 62).eval E) = _
    rw [ev_lo32 h106, ev_lo32 h62, ult32 l4 l3]
  have c2 : (SBool.or (.cmp .ult .W32 (hi32 105) (hi32 61)) (.cmp .eq .W32 (hi32 105) (hi32 61))).eval E = decide (f2 ≤ f1) := by
    show (CmpOp.apply .ult .W32 ((hi32 105).eval E) ((hi32 61).eval E) || CmpOp.apply .eq .W32 ((hi32 105).eval E) ((hi32 61).eval E)) = _
    rw [ev_hi32 h105, ev_hi32 h61, ult32 l2 l1, Merge.eq32_apply l2 l1, Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_eq,
      decide_eq_true_eq, decide_eq_true_eq]
    omega
  have e : (!decide (f1 < f2 ∧ n1 ≤ n2)) = (decide (n2 < n1) || decide (f2 ≤ f1)) := by
    rw [Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_false_iff_not, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    omega
  show (!CmpOp.apply .eq .W8 (BinOp.apply .or .W8 (BinOp.apply .merge .W8 (dnfS.eval E)
    (if (SBool.cmp .ult .W32 (lo32 106) (lo32 62)).eval E = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
    (BinOp.apply .merge .W8 ((hi32 61).eval E) (if (SBool.or (.cmp .ult .W32 (hi32 105) (hi32 61))
      (.cmp .eq .W32 (hi32 105) (hi32 61))).eval E = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))) (BitVec.ofNat 64 0)) = _
  rw [c1, c2, e, Pred.eq_b8, Pred.b8_or, Pred.b8_merge, Pred.b8_merge]
  cases decide (n2 < n1) <;> cases decide (f2 ≤ f1) <;> rfl

variable [Host] {c : Ctx} {p : Ps} {σ : RtState} {g : Nat → BitVec 64} {st : MachineState} {R : MachineState → Prop}

/-- **The steps' `Vec` with the first step** (585): the loop, or its end with one stream. -/
theorem dm2_step (G : Lib c) (hres : ReserveAbort c.rt (c.S + walkFrame)) {pp : BitVec 64} (h : Sta c p dm2 0 4#64 pp σ g st)
    (h135 : g 135 = pp) (h136 : g 136 = BitVec.ofNat 64 (stp c p.t p.u 0)) (hle : curs c p.t 0 ≤ curs c p.u 0) (kF : ∀ st', AllocAbort st' → R st')
    (kX : ∀ st', Quit c p st' → R st')
    (kE : ∀ cp pp σ g' st', Sta c p dj p.N cp pp σ g' st' → g' 141 = cp → g' 140 = pp → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hM := h.bas.mid
  have hg := h.bas.held.baseG
  have hN := hM.nPos
  have hlt : stp c p.t p.u 0 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (fill_lt hM.cur hN)
  have hr : (dm2.envAt c.k g st.data).regions[13]? = some (pp + BitVec.ofNat 64 (8 * 0), 32) := by
    show (dm2.regions g)[13]? = _
    rw [Merge.regions_of hg (C := dm2) (rest := [(135, 32)]) rfl, ← h135]
    show some (g 135, 32) = some (g 135 + 0#64, 32)
    rw [BitVec.add_zero]
  have hb : (Sym.ptr 13 0).eval (dm2.envAt c.k g st.data) = pp := by
    show (dm2.envAt c.k g st.data).base 13 + BitVec.ofInt 64 0 = _
    rw [base_13 hg (A := dm2) (r := []) rfl, h135]
    exact BitVec.add_zero _
  have t1 := fun {b : Bool} (hc : (SBool.not (.cmp .eq .W64 (.var 132) (.lit 1))).eval (dm2.envAt c.k g st.data) = b) ↦
    eq64' (E := dm2.envAt c.k g st.data) (x := .var 132) (y := .lit 1) (b := 1) h.cnt rfl hM.nLt (by decide) (not_iff_b hc)
  refine At2.walkB G.placed h.bas.held.at2 wSn ⟨trivial, trivial, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have hN1 : ¬ p.N = 1 := mt (t1 hc.1).1 nofun
    have e142 : gOf σf (dm2.envAt c.k g st.data) 142 = g 109 + BitVec.ofNat 64 (8 * 1) := off_word _ 1
    have e143 : gOf σf (dm2.envAt c.k g st.data) 143 = g 65 + BitVec.ofNat 64 (8 * 1) := off_word _ 1
    have hg' : BaseG c (itOf c) (gOf σf (dm2.envAt c.k g st.data)) := hg.of_gOf start_ghosts.2.2.2.2.1 fun _ ↦ rfl
    have two : ∀ {i : Nat}, i < 2 → i = 0 ∨ i = 1 := fun hi ↦ by omega
    have h' := h.store G (ra := [(135, 32)]) rfl (by decide) hle hm (by decide) hr start_leaves.2.2.2.2.2.1 h136 hlt (B := dl)
      (rest := [(142, 8), (143, 8)]) rfl rfl (fun i hi ↦ by rcases two hi with rfl | rfl <;> decide)
      (.inr fun i hi ↦ by rcases two hi with rfl | rfl <;> decide) hpc start_ghosts.2.2.2.2.1 start_ghosts.2.1
      start_edges.2.2.2.1.1 start_edges.2.2.2.1.2 h.cnt (fun q hq ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact ⟨_, _, 8 * 1, h.bas.mem.1, by decide, by dsimp only; omega, e142⟩
        · exact ⟨_, _, 8 * 1, h.bas.mem.2, by decide, by dsimp only; omega, e143⟩) fun q hq ↦ by
        have hq' : q ∈ [(Sym.bin .add .W64 (.var 109) (.bin .mul .W64 (.var 137) (.lit 8)), 13, (0 : Int)),
          (Sym.bin .add .W64 (.var 65) (.bin .mul .W64 (.var 137) (.lit 8)), 14, (0 : Int))] := hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
        rcases hq' with rfl | rfl
        · dsimp only
          rw [base_13 hg' (A := dl) (r := [(143, 8)]) rfl]
          exact (BitVec.add_zero _).symm
        · dsimp only
          rw [base_14 hg' (A := dl) (r := []) rfl]
          exact (BitVec.add_zero _).symm
    exact steps_loop G hres kF kX kE (p.N - 2) 1 _ _ _ _ st1 (by omega) h' ⟨rfl, rfl, hb⟩ e142 e143
  · have hN1 : p.N = 1 := (t1 hc.1).2 rfl
    have h' := h.store G (ra := [(135, 32)]) rfl (by decide) hle hm (by decide) hr start_leaves.2.2.2.2.2.2 h136 hlt (B := dj) (rest := []) rfl rfl
      (fun _ hi ↦ absurd hi (Nat.not_lt_zero _)) (.inl (Nat.zero_le _)) hpc start_ghosts.2.2.2.2.2.1 start_ghosts.2.2.1
      start_edges.2.2.2.2.1 start_edges.2.2.2.2.2 (by rw [hN1]; rfl) (fun _ hq ↦ absurd hq List.not_mem_nil)
      fun _ hq ↦ absurd hq List.not_mem_nil
    rw [Nat.zero_add, ← hN1] at h'
    exact kE _ _ _ _ st1 h' rfl hb

/-- **From iteration 2's cursors** (549) through the first step to the loop. -/
theorem steps_start (G : Lib c) (hres : ReserveAbort c.rt (c.S + walkFrame)) (h : Bas c p [] a2j σ g st)
    (kF : ∀ st', AllocAbort st' → R st') (kX : ∀ st', Quit c p st' → R st')
    (kE : ∀ cp pp σ g' st', Sta c p dj p.N cp pp σ g' st' → g' 141 = cp → g' 140 = pp → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hM := h.mid
  have hT := hM.tw
  have hI := hT.one.it1
  have hN := hM.nPos
  have hn64 := hM.nLt
  have vmn : mnS.eval (a2j.envAt c.k g st.data) = BitVec.ofNat 64 p.N := by
    show (if (SBool.cmp .ult .W64 (.var 64) (.var 108)).eval (a2j.envAt c.k g st.data) = true then g 64 else g 108) = _
    rw [hM.g64, show g 108 = BitVec.ofNat 64 p.N from hT.cnt2]
    exact ite_self _
  have hupB := upB_eval (E := a2j.envAt c.k g st.data) hI.fp hT.fp2 hI.nextFree hT.nf2
  refine At2.walkB G.placed h.held.at2 wSj ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun _ ⟨_, hc, _⟩ ↦ ?_,
    fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have h1 : upB.eval (a2j.envAt c.k g st.data) = true := hc.1
    rw [hupB, Bool.not_eq_true', decide_eq_false_iff_not] at h1
    exact ((h.next G (ra := []) rfl hm (B := pn3) (rest := []) rfl rfl (fun _ hi ↦ absurd hi (Nat.not_lt_zero _))
      (.inl (Nat.zero_le _)) hpc (σs := []) (fun _ hq ↦ absurd hq List.not_mem_nil) (fun _ _ ↦ rfl) quit_starts.1.1 quit_starts.1.2
      (fun _ hq ↦ absurd hq List.not_mem_nil) fun _ hq ↦ absurd hq List.not_mem_nil).1.quit G
        (hT.quits fun hT ↦ h1 ⟨hT.fpLt, hT.nfLe⟩)).mono kX
  · have h1 := (nz64 (E := a2j.envAt c.k g st.data) (x := mnS) hc.1).2 rfl
    rw [vmn] at h1
    have h2 := congrArg BitVec.toNat h1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64] at h2
    exact absurd h2 (Nat.ne_of_gt hN)
  have hup : p.t.2.1.fp < p.u.2.1.fp ∧ p.t.2.1.nextFree ≤ p.u.2.1.nextFree := by
    have h1 : upB.eval (a2j.envAt c.k g st.data) = false := hc.2.1
    rwa [hupB, Bool.not_eq_false', decide_eq_true_eq] at h1
  have hg0' : BaseG c (itOf c) (gOf σ0 (a2j.envAt c.k g st.data)) := h.held.baseG.of_gOf start_ghosts.2.2.2.1 fun _ ↦ rfl
  have two : ∀ {i : Nat}, i < 2 → i = 0 ∨ i = 1 := fun hi ↦ by omega
  obtain ⟨h1, -⟩ := h.next G (ra := []) rfl hm (B := d0) (rest := [(133, 8), (134, 8)]) rfl rfl
    (fun i hi ↦ by rcases two hi with rfl | rfl <;> decide) (.inr fun i hi ↦ by rcases two hi with rfl | rfl <;> decide) hpc
    start_ghosts.2.2.2.1 start_ghosts.1 start_edges.1.1 start_edges.1.2 (fun q hq ↦ by
      have W := fun {b : BitVec 64} (hb : (b, 8 * p.N) ∈ p.bl ++ ([] ++ ownR p.N g p.fb)) ↦
        h.held.core.win G.layout hb (x := 0) (n := 8) (by decide) (by omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · have := W h.mem.1
        rwa [BitVec.add_zero] at this
      · have := W h.mem.2
        rwa [BitVec.add_zero] at this) fun q hq ↦ by
      have hq' : q ∈ [(Sym.var 109, 13, (0 : Int)), (Sym.var 65, 14, (0 : Int))] := hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl
      · dsimp only
        rw [base_13 hg0' (A := d0) (r := [(134, 8)]) rfl]
        exact (BitVec.add_zero _).symm
      · dsimp only
        rw [base_14 hg0' (A := d0) (r := []) rfl]
        exact (BitVec.add_zero _).symm
  have e132 : gOf σ0 (a2j.envAt c.k g st.data) 132 = BitVec.ofNat 64 p.N := vmn
  have e133 : gOf σ0 (a2j.envAt c.k g st.data) 133 = gOf σ0 (a2j.envAt c.k g st.data) 109 := rfl
  have e134 : gOf σ0 (a2j.envAt c.k g st.data) 134 = gOf σ0 (a2j.envAt c.k g st.data) 65 := rfl
  clear hm hpc hc
  generalize gOf σ0 (a2j.envAt c.k g st.data) = g1 at *
  -- the first step
  have hM1 := h1.mid
  have l2 := fill_lt hM1.cur hN
  have l1 := fill_lt hM1.cur1 hN
  have v2 : (Sym.load 13 0 8).eval ((d0.withRet 583).envAt c.k g1 st1.data) = BitVec.ofNat 64 (curs c p.u 0) := load8 (by
    rw [base_13 hg0' (A := d0.withRet 583) (r := [(134, 8)]) rfl, e133]
    have := hM1.cur 0 hN
    rwa [show 8 * 0 = 0 from rfl, BitVec.add_zero] at this)
  have v1 : (Sym.load 14 0 8).eval ((d0.withRet 583).envAt c.k g1 st1.data) = BitVec.ofNat 64 (curs c p.t 0) := load8 (by
    rw [base_14 hg0' (A := d0.withRet 583) (r := []) rfl, e134]
    have := hM1.cur1 0 hN
    rwa [show 8 * 0 = 0 from rfl, BitVec.add_zero] at this)
  obtain ⟨⟨hrsp, hrdi⟩, hrd8, hSm, hS0, hlR, -⟩ := start_leaves
  refine At2.walkRetB G.placed h1.held.at2 hS0 wS0 583 ⟨fun _ ↦ rfl, fun _ ↦ trivial, trivial⟩ ⟨fun st2 ⟨hm, hc, hpc⟩ ↦ ?_,
    fun st2 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  swap
  · have hlt := (ult64 v2 v1 l2 l1 (not_iff_b hc.1)).2 rfl
    have h1r : Bas c p [] (d0.withRet 583) σ g1 st1 := ⟨hM1, h1.held.ret 583 hS0⟩
    exact ((h1r.next G (ra := [(133, 8), (134, 8)]) rfl hm (B := pn3) (rest := []) rfl rfl (fun _ hi ↦ absurd hi (Nat.not_lt_zero _))
      (.inl (Nat.zero_le _)) hpc (σs := []) (fun _ hq ↦ absurd hq List.not_mem_nil) (fun _ _ ↦ rfl) quit_starts.2.1 quit_starts.2.2
      (fun _ hq ↦ absurd hq List.not_mem_nil) fun _ hq ↦ absurd hq List.not_mem_nil).1.quit G
        (hT.quits fun hT ↦ absurd (hT.le 0 hN) (Nat.not_le.mpr hlt))).mono kX
  have hle : curs c p.t 0 ≤ curs c p.u 0 :=
    Nat.not_lt.mp fun hlt ↦ absurd ((ult64 v2 v1 l2 l1 (not_iff_b hc.1)).1 hlt) nofun
  have hrdi' : (reg st2.data .rdi).toNat = 32 := by
    rw [show reg st2.data .rdi = _ from hm.regs .rdi _ hrdi]
    rfl
  have hC := h1.held.core
  have hX0 := PCore.ok (fx := mFx) hC G hg0' (by decide)
  refine (Px.alloc hX0 (hC.at0 (it := itOf c) (Q := fun _ _ ↦ True) (At2.withRet h1.held.at2 hS0 583) h1.held.df trivial) (ws0 := [(133, 8), (134, 8)]) rfl
    (fun q hq ↦ ?_) (B := dm) rfl rfl (bd := []) rfl (fun q hq ↦ absurd hq List.not_mem_nil) hm hrsp hpc (σs := σm) (j := 135) rfl rfl
    start_edges.2.1.1 start_edges.2.1.2 hlR (n := 32) (Z := fun _ ↦ True)
    (fun σ1 hrt hdf' ↦ (G.malloc σ1 st2.data ⟨hrt, by rw [hrdi']; decide, hdf'⟩).mono
      fun s' ⟨p1, p2, ⟨σ2, ha⟩, p3⟩ ↦ ⟨p1, p2, ⟨σ2, hrdi' ▸ ha⟩, trivial, p3⟩)
    (Q' := fun nb g' _ ↦ Got (g' 135) 32 nb ∧ g' 136 = BitVec.ofNat 64 (stp c p.t p.u 0))
    fun σ1 m2 nb hgot _ _ _ _ ej ↦ ⟨by rw [ej]; exact hgot, ?_⟩).bindR fun st3 ⟨nb, h2'⟩ ↦ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · refine ⟨_, List.mem_append_right _ h1.mem.1, fun k hk ↦ ?_⟩
      dsimp only at hk ⊢
      rw [e133]
      exact ProverX64V3Clmul.Hints.inRange_off0 (by omega)
    · refine ⟨_, List.mem_append_right _ h1.mem.2, fun k hk ↦ ?_⟩
      dsimp only at hk ⊢
      rw [e134]
      exact ProverX64V3Clmul.Hints.inRange_off0 (by omega)
  · refine (gC_gok _ _ _ _ _ 136 (by decide)).trans ?_
    show BinOp.apply .sub .W64 ((Sym.load 13 0 8).eval ((d0.withRet 583).envAt c.k g1 st1.data)) ((Sym.load 14 0 8).eval ((d0.withRet 583).envAt c.k g1 st1.data)) = _
    rw [v2]
    exact sub_val rfl l2 hle v1
  generalize gC σm [(Reg64.rax, 135)] [] ((d0.withRet 583).envAt c.k g1 st1.data) st3.data = g2 at h2'
  obtain ⟨hgot, h136⟩ := h2'.p.2.2.2
  have hk : ∀ j, mFx j = true → g2 j = g1 j := h2'.p.1
  have hE : ∀ j ∈ stGh, g2 j = g1 j := fun j hj ↦ hk j (start_ghosts.2.2.2.2.2.2.1 j hj)
  obtain ⟨σ3, hS3⟩ := h2'.p.2.2.1
  have hMk : Mid c p g2 st3.data.dmem := hM1.keep hE fun q ⟨r, hr, hq⟩ ↦
    hS3.eq (hC.sofar.live_safe (hC.sofar.live_of_lv (h1.own_mem hr)) hq)
  have h2r : (px (fun j ↦ decide (j < 45)) c (itOf c) g2 p.tb p.bl ([] ++ ownR p.N g1 p.fb) σ st1.data.dmem).At (dm.withRet 5020) _ _ g2 st3 :=
    At2.withRet h2'.re hSm 5020
  refine At2.walkRetB G.placed h2' hSm wSm 5020 ⟨fun _ ↦ rfl, fun _ ↦ trivial, trivial⟩ ⟨fun st4 ⟨hm4, hc4, hpc4⟩ ↦ .done _ (kF _ (.of_raw hpc4.1 (by
    rw [show reg st4.data .rdi = _ from hm4.regs .rdi _ hrd8]
    exact (by decide : BitVec.ofNat 64 8 ≠ 0#64))
    (hgot.elim (·.2.2) fun h ↦ absurd ((nz64 (E := (dm.withRet 5020).envAt c.k g2 st3.data) (x := .var 135) hc4.1).2 rfl) h.1))), fun st4 ⟨hm4, hc4, hpc4⟩ ↦ ?_, trivial⟩
  have hne : g2 135 ≠ 0#64 := fun h0 ↦ absurd ((nz64 (E := (dm.withRet 5020).envAt c.k g2 st3.data) (x := .var 135) hc4.1).1 h0) nofun
  obtain rfl : nb = [(g2 135, 32)] := hgot.elim (fun h ↦ absurd h.1 hne) (·.2)
  have hX2 := PCore.ok (fx := fun j ↦ decide (j < 45)) hC G (h2'.p.1.base hX0) fun j hj ↦ decide_eq_true hj
  obtain ⟨σ4, hH⟩ := h2r.held hC G hX2 (i' := 583) (ret' := 5020) rfl
  have hSt : Sta c p (dm.withRet 5020) 0 4#64 (g2 135) σ4 g2 st3 :=
    ⟨⟨hMk, by
      rw [ownR_congr hE]
      exact hH⟩, (hk 132 rfl).trans e132, Nat.zero_le _, Nat.le_refl _, Fill.zero, hup.1, hup.2,
      fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  obtain ⟨h5, -⟩ := hSt.next G (ra := []) rfl hm4 (B := dm2) (rest := [(135, 32)]) rfl rfl (fun i hi ↦ by
      obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
      decide) (.inl (Nat.le_refl _)) hpc4 (σs := []) (fun _ hq ↦ absurd hq List.not_mem_nil) start_ghosts.2.2.2.2.2.2.2
    start_edges.2.2.1.1 start_edges.2.2.1.2 (fun q hq ↦ by
      rw [List.mem_singleton] at hq
      subst hq
      have := hSt.bas.held.core.win G.layout (b := g2 135) (N := 32) (List.mem_append_right _ (List.mem_append_left _
        (List.mem_singleton_self _))) (x := 0) (n := 32) (by decide) (by decide)
      rwa [BitVec.add_zero] at this) fun _ hq ↦ absurd hq List.not_mem_nil
  exact dm2_step G hres h5 rfl h136 hle kF kX kE

/-- **From the return of the walk to iteration 2** (373): `predict`'s loop (704), with the model's walks to iterations 1 and 2; or the epilogue, or the loop's head, or a failed allocation. -/
theorem two_any_walked [LanesPin] (G : Lib c) (hres : ReserveAbort c.rt (c.S + walkFrame)) {s : WalkState GPow} {es' : List ProverAsm.Model.Trace.Emit} (hsh : Short c s) (h : Two373 c s es' st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ X σ g, X.s = s ∧ Walk (execInterp c.plan) (.at X.y.2.1.pc X.ms 1) X.y (.ok (true, X.t)) ∧
      Walk (execInterp c.plan) (.at X.y.2.1.pc X.ms 2) X.t (.ok (true, X.u)) ∧ PredAt704 c X 0 [] σ g st') ∨
      (AtRetPin c st' ∧ PassEnds c s) ∨ (AtHead c s st' ∧ NoReady c s) ∨ AllocAbort st') st := by
  refine (two_back G h).bind fun st1 h1 ↦ ?_
  rcases h1 with ⟨y, t, u, mk, e, sm, g1, bl, tb, σ1, fb, hT, hF, hcu, hH⟩ | h1 | h1
  · let p : Ps := ⟨s, y, t, u, mk, e, sm, es', bl, tb, fb⟩
    have hB : Bas c p [] a2j σ1 g1 st1 := ⟨⟨hT, hF, hcu⟩, hH⟩
    have hw := hT.one.it1.walk1
    have kX : ∀ st', Quit c p st' → AtHead c s st' ∧ NoReady c s := fun _ ⟨hq, σ2, h2⟩ ↦
      ⟨⟨y, u, _, _, _, _, hw, hq, h2⟩, .of_exit hw hq⟩
    exact steps_start G hres hB (fun _ h ↦ .inr (.inr (.inr h))) (fun _ h ↦ .inr (.inr (.inl (kX _ h)))) fun cp pp σ2 g2 st2 h2 h141 h140 ↦
      (dj_step G h2 h141 h140 (hsh y mk hw hT.one.it1.mark)).mono fun _ h ↦
        h.elim (fun ⟨σ3, g3, h3⟩ ↦ .inl ⟨p.X c, σ3, g3, rfl, hT.one.it1.walk2, hT.two.walk, h3⟩) fun h ↦ .inr (.inr (.inl (kX _ h)))
  · exact .done _ (.inr (.inl h1))
  · exact .done _ (.inr (.inr (.inr h1)))

/-- **From the return of the walk to iteration 2** (373): `predict`'s loop (704), the epilogue, or the loop's head, or a failed allocation. -/
theorem two_any [LanesPin] (G : Lib c) (hres : ReserveAbort c.rt (c.S + walkFrame)) {s : WalkState GPow}
    {es' : List ProverAsm.Model.Trace.Emit} (hsh : Short c s) (h : Two373 c s es' st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ X σ g, X.s = s ∧ PredAt704 c X 0 [] σ g st') ∨ (AtRetPin c st' ∧ PassEnds c s) ∨
      (AtHead c s st' ∧ NoReady c s) ∨ AllocAbort st') st :=
  (two_any_walked G hres hsh h).mono fun _ h ↦ h.imp_left fun ⟨X, σ, g, e, _, _, h⟩ ↦ ⟨X, σ, g, e, h⟩

/-- **From the return of the walk to iteration 2 to `predict`'s loop** (373 to 704), in a pass that dispatches. -/
theorem two_pred [LanesPin] (G : Lib c) (hres : ReserveAbort c.rt (c.S + walkFrame)) {s y0 v : WalkState GPow} {q : Prediction Arg} {n : Nat}
    {es' : List ProverAsm.Model.Trace.Emit} (hwf : Walk (execInterp c.plan) .first s (.ok (true, y0)))
    (hready : prep (execDriver (T := GPow) c.plan) c.threads y0 (.ready q n v)) (h : Two373 c s es' st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ X σ g, X.s = s ∧ X.y = y0 ∧ PredAt704 c X 0 [] σ g st') ∨ AllocAbort st') st := by
  refine (two_any G hres (short_of_ready hwf hready) h).mono fun st1 h1 ↦ ?_
  rcases h1 with ⟨X, σ, g, hs, h1⟩ | ⟨-, hn, -⟩ | ⟨-, hn⟩ | h1
  · subst hs
    exact .inl ⟨X, σ, g, rfl, by cases h1.model.walk.det hwf; rfl, h1⟩
  · exact absurd hready (hn _ _ _ _ hwf)
  · exact absurd hready (hn _ _ _ _ hwf)
  · exact .inr h1

end

#guard_axioms two_any
#guard_axioms two_pred
#guard_axioms reserveAbort_of

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
