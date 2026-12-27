module

public import ProverX64V3Clmul.Ntt.Transform.GaWords
public import ProverX64V3Clmul.Ntt.Transform.WpAt
import all ProverX64V3Clmul.Ntt.Transform.GaWalks
import ProverAsm.Heavy

/-!
# `transform`: the values of the words of a pass whose source is in the window

`LeafK` lays out the values of a leaf of the setup (461 to 602) as symbols, for the tag `1` (`inP`: the source is the
window's first block) and the tag `0` (the window's replicas). `Call.wordsW` gives their values (`PassWords`): the words
of `GatheredRunSpec`'s environment for the pass from the layer `s` (`Call.gpAt`).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs
open ProverAsm.Commit.X64.Keep (sub_nat ult_nat planFit_lt)

set_option Elab.async false

@[expose] public section

/-! ## The pass from a layer -/

/-- The layers of the gathered pass from the layer `s`. -/
def Call.gAt (c : Call) (s : Nat) : Nat :=
  min (planDeepStart c.T c.a.N c.a.numNtts c.a.start - s) (planFit (2 ^ 17) c.a.numNtts)

/-- The step of the gathered pass from the layer `s`. -/
def Call.stepAt (c : Call) (s : Nat) : Nat := 2 ^ (c.a.N - s - c.gAt s)

/-- **The gathered pass from the layer `s`**, as the model's. -/
def Call.gpAt (c : Call) (s : Nat) : ProverAsm.Model.Ntt.Gathered where
  D := c.a.N
  layer := s
  g := c.gAt s
  numNtts := c.a.numNtts
  firstRow := c.a.firstRow
  held := c.a.windowRows

/-- **The source of a pass in the window**: its first block (`inP`), or its replicas. -/
def winSrc : Bool → GSrc
  | true => .inPlace
  | false => .replicas

/-- A layer from which a gathered pass runs. -/
def Call.LayerOk (c : Call) (s : Nat) : Prop := c.a.start ≤ s ∧ s < planDeepStart c.T c.a.N c.a.numNtts c.a.start

/-- **The words of a pass as ghosts**: the address of the window's words (`100`), the stream byte (`131`), `1` only for
a window on 64-byte lines whose rows are whole lines, and `gpassWords`, the word at `8 i` the ghost `106 + i`. -/
def PassWords (w : BitVec 64) (gp : ProverAsm.Model.Ntt.Gathered) (src : GSrc) (g : Nat → BitVec 64) : Prop :=
  g 100 = w ∧ ∃ stream : Bool, (g 131).toNat % 256 = (if stream then 1 else 0) ∧
    (stream = true → w.toNat % 64 = 0 ∧ gp.numNtts % 8 = 0) ∧
    ∀ x ∈ gpassWords gp src stream, (g (106 + x.1 / 8)).toNat = x.2

theorem PassWords.congr {w : BitVec 64} {gp : ProverAsm.Model.Ntt.Gathered} {src : GSrc} {g g' : Nat → BitVec 64}
    (h : PassWords w gp src g) (hg : ∀ j, 100 ≤ j → g' j = g j) : PassWords w gp src g' := by
  obtain ⟨hw, stream, hs, hal, hp⟩ := h
  refine ⟨by rw [hg 100 (by decide)]; exact hw, stream, by rw [hg 131 (by decide)]; exact hs, hal, fun x hx => ?_⟩
  rw [hg (106 + x.1 / 8) (by omega)]
  exact hp x hx

/-! ## A leaf's values -/

/-- A group's words for a source in place: `num_ntts` by `2^g`. -/
def gaGrpN : Sym := .bin .shl .W64 gaNn gaG

/-- The stage's words (`488(%rsp)`): a group's for a source in place, else none. -/
def wpStage : Bool → Sym
  | true => gaGrpN
  | false => .lit 0

/-- The scratch's words (`496(%rsp)`): for a source in place, none for one block. -/
def wpScr (q : Nat) : Bool → Sym
  | true => .ite (.cmp .ult .W64 (gaNb q) (.lit 2)) (.lit 0)
      (.ite (.cmp .ult .W64 gaFb (.bin .add .W64 (gaNb q) gaFb)) gaGrpN (.lit 0))
  | false => gaGrp

/-- **The edge into `c602` laid out** for a source in the window. -/
def σK (inP : Bool) (S : SState) (q : Nat) (st : Bool) : List (Nat × Sym) :=
  [(83, regV S .r12), (84, regV S .r14), (85, regV S .rbx), (86, regV S .r15), (100, .load 1 0 8),
    (101, memV S 0 144), (130, memV S 0 16), (131, gaByte st), (106, .var 82), (107, .load 3 8 8),
    (108, .load 3 16 8), (109, .load 3 24 8), (110, .lit 0), (111, .load 0 216 8), (112, .load 0 224 8),
    (113, gaLs), (114, .bin .shl .W64 (.lit 1) gaSh), (115, gaNn), (116, .var 80), (117, gaG), (118, gaNn),
    (119, gaFb), (120, gaFb), (121, .bin .add .W64 (gaNb q) gaFb), (122, .bin .shl .W64 (.lit 1) gaSh),
    (123, .bin .shl .W64 (.lit 1) gaLs), (124, gaWid), (125, .ite gaT3 (.lit 8) (.lit 1)), (126, wpStage inP),
    (127, wpScr q inP), (128, gaS176 st), (129, .ite gaT3 gaNn (gaS176 st))]

/-- A leaf's values are `σK`'s. -/
def LeafK (inP : Bool) (S : SState) (q : Nat) (st : Bool) : Prop := σ602 S = σK inP S q st

theorem w486K_0 : LeafK false w486.S0 90 false := by
  unfold LeafK
  decide +kernel

theorem w486K_1 : LeafK false w486.S1 90 true := by
  unfold LeafK
  decide +kernel

theorem w486K_4 : LeafK true w486.S4 90 false := by
  unfold LeafK
  decide +kernel

theorem w486K_5 : LeafK true w486.S5 90 true := by
  unfold LeafK
  decide +kernel

theorem w491K_0 : LeafK false w491.S0 92 false := by
  unfold LeafK
  decide +kernel

theorem w491K_1 : LeafK false w491.S1 92 true := by
  unfold LeafK
  decide +kernel

theorem w491K_4 : LeafK true w491.S4 92 false := by
  unfold LeafK
  decide +kernel

theorem w491K_5 : LeafK true w491.S5 92 true := by
  unfold LeafK
  decide +kernel

theorem w486L_0 : LeafL w486.S0 := by
  unfold LeafL
  decide +kernel

theorem w486L_1 : LeafL w486.S1 := by
  unfold LeafL
  decide +kernel

theorem w486L_4 : LeafL w486.S4 := by
  unfold LeafL
  decide +kernel

theorem w486L_5 : LeafL w486.S5 := by
  unfold LeafL
  decide +kernel

theorem w491L_0 : LeafL w491.S0 := by
  unfold LeafL
  decide +kernel

theorem w491L_1 : LeafL w491.S1 := by
  unfold LeafL
  decide +kernel

theorem w491L_4 : LeafL w491.S4 := by
  unfold LeafL
  decide +kernel

theorem w491L_5 : LeafL w491.S5 := by
  unfold LeafL
  decide +kernel

/-! ## The values of the symbols -/

section
variable [Kraken.Labels] {E : Env}

theorem σK_100 (inP : Bool) (S : SState) (q : Nat) (st : Bool) :
    gOf (σK inP S q st) E 100 = Sym.eval E (Sym.load 1 0 8) := rfl

theorem σK_131 (inP : Bool) (S : SState) (q : Nat) (st : Bool) :
    gOf (σK inP S q st) E 131 = Sym.eval E (gaByte st) := rfl

theorem σK_106 (inP : Bool) (S : SState) (q : Nat) (st : Bool) :
    gOf (σK inP S q st) E 106 = Sym.eval E (Sym.var 82) := rfl

theorem σK_110 (inP : Bool) (S : SState) (q : Nat) (st : Bool) :
    gOf (σK inP S q st) E 110 = Sym.eval E (Sym.lit 0) := rfl

theorem σK_113 (inP : Bool) (S : SState) (q : Nat) (st : Bool) :
    gOf (σK inP S q st) E 113 = Sym.eval E gaLs := rfl

theorem σK_114 (inP : Bool) (S : SState) (q : Nat) (st : Bool) :
    gOf (σK inP S q st) E 114 = Sym.eval E (Sym.bin .shl .W64 (.lit 1) gaSh) := rfl

theorem σK_115 (inP : Bool) (S : SState) (q : Nat) (st : Bool) :
    gOf (σK inP S q st) E 115 = Sym.eval E gaNn := rfl

theorem σK_116 (inP : Bool) (S : SState) (q : Nat) (st : Bool) :
    gOf (σK inP S q st) E 116 = Sym.eval E (Sym.var 80) := rfl

theorem σK_117 (inP : Bool) (S : SState) (q : Nat) (st : Bool) :
    gOf (σK inP S q st) E 117 = Sym.eval E gaG := rfl

theorem σK_118 (inP : Bool) (S : SState) (q : Nat) (st : Bool) :
    gOf (σK inP S q st) E 118 = Sym.eval E gaNn := rfl

theorem σK_119 (inP : Bool) (S : SState) (q : Nat) (st : Bool) :
    gOf (σK inP S q st) E 119 = Sym.eval E gaFb := rfl

theorem σK_120 (inP : Bool) (S : SState) (q : Nat) (st : Bool) :
    gOf (σK inP S q st) E 120 = Sym.eval E gaFb := rfl

theorem σK_121 (inP : Bool) (S : SState) (q : Nat) (st : Bool) :
    gOf (σK inP S q st) E 121 = Sym.eval E (Sym.bin .add .W64 (gaNb q) gaFb) := rfl

theorem σK_122 (inP : Bool) (S : SState) (q : Nat) (st : Bool) :
    gOf (σK inP S q st) E 122 = Sym.eval E (Sym.bin .shl .W64 (.lit 1) gaSh) := rfl

theorem σK_123 (inP : Bool) (S : SState) (q : Nat) (st : Bool) :
    gOf (σK inP S q st) E 123 = Sym.eval E (Sym.bin .shl .W64 (.lit 1) gaLs) := rfl

theorem σK_124 (inP : Bool) (S : SState) (q : Nat) (st : Bool) :
    gOf (σK inP S q st) E 124 = Sym.eval E gaWid := rfl

theorem σK_125 (inP : Bool) (S : SState) (q : Nat) (st : Bool) :
    gOf (σK inP S q st) E 125 = Sym.eval E (Sym.ite gaT3 (.lit 8) (.lit 1)) := rfl

theorem σK_126 (inP : Bool) (S : SState) (q : Nat) (st : Bool) :
    gOf (σK inP S q st) E 126 = Sym.eval E (wpStage inP) := rfl

theorem σK_127 (inP : Bool) (S : SState) (q : Nat) (st : Bool) :
    gOf (σK inP S q st) E 127 = Sym.eval E (wpScr q inP) := rfl

theorem σK_128 (inP : Bool) (S : SState) (q : Nat) (st : Bool) :
    gOf (σK inP S q st) E 128 = Sym.eval E (gaS176 st) := rfl

theorem σK_129 (inP : Bool) (S : SState) (q : Nat) (st : Bool) :
    gOf (σK inP S q st) E 129 = Sym.eval E (Sym.ite gaT3 gaNn (gaS176 st)) := rfl

/-- A choice on the source's tag, for a tag that is not `3`. -/
theorem ite_f3 (ht3 : gaT3.eval E = false) (a b : Sym) : (Sym.ite gaT3 a b).eval E = b.eval E := by
  show (if gaT3.eval E = true then a.eval E else b.eval E) = _
  rw [ht3]
  rfl

/-- The tag of a source in the window is not `3`. -/
theorem gaT3_win {inP : Bool} (h : E.vars 82 = BitVec.ofNat 64 (winSrc inP).tag) : gaT3.eval E = false := by
  show CmpOp.apply .eq .W64 (E.vars 82) (BitVec.ofNat 64 3) = false
  rw [h]
  cases inP <;> decide +kernel

/-- **The stream byte and the drain's piece** under one test: `8` words where the pass streams, else a row. -/
theorem stream_vals (ht3 : gaT3.eval E = false) (st : Bool) :
    ∃ stream : Bool, ((gaByte st).eval E).toNat % 256 = (if stream then 1 else 0) ∧
      (stream = true → st = true ∧ (E.load 1 0 8).toNat % 64 = 0) ∧
      (gaS176 st).eval E = if stream then BitVec.ofNat 64 8 else E.load 1 16 8 := by
  cases st
  · exact ⟨false, rfl, fun h => absurd h (by decide), ite_f3 ht3 _ _⟩
  · have h : gaSt.eval E = (BitVec.ofNat 64 0).replaceLow (low .W8 (if gaStB.eval E = true then BitVec.ofNat 64 1 else
        BitVec.ofNat 64 0)) := rfl
    refine ⟨gaStB.eval E, ?_, fun h => ⟨rfl, gaStB_align h⟩, (ite_f3 ht3 _ _).trans ?_⟩
    · show (UnOp.apply .trunc .W8 (gaSt.eval E)).toNat % 256 = _
      rw [h]
      cases gaStB.eval E <;> decide +kernel
    · show (if (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (gaSt.eval E) (gaSt.eval E)) (BitVec.ofNat 64 0)) = true then
        BitVec.ofNat 64 8 else E.load 1 16 8) = _
      have e : (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (gaSt.eval E) (gaSt.eval E)) (BitVec.ofNat 64 0)) =
          gaStB.eval E := by
        rw [h]
        cases gaStB.eval E <;> decide +kernel
      rw [e]

/-- With a tag that is not `3`, a group's words are the ones of a source in place. -/
theorem gaGrpN_eval (ht3 : gaT3.eval E = false) : gaGrpN.eval E = gaGrp.eval E := by
  show BinOp.apply .shl .W64 (gaNn.eval E) (gaG.eval E) = BinOp.apply .shl .W64 (gaWid.eval E) (gaG.eval E)
  rw [show gaWid.eval E = gaNn.eval E from ite_f3 ht3 _ _]

/-- The scratch's words of a source in place are `gaW127`'s. -/
theorem wpScr_eval (ht3 : gaT3.eval E = false) (q : Nat) : (wpScr q true).eval E = (gaW127 q).eval E := by
  show (if SBool.eval E (.cmp .ult .W64 (gaNb q) (.lit 2)) = true then BitVec.ofNat 64 0 else
      if SBool.eval E (.cmp .ult .W64 gaFb (.bin .add .W64 (gaNb q) gaFb)) = true then gaGrpN.eval E else
        BitVec.ofNat 64 0) = _
  rw [gaGrpN_eval ht3]
  rfl

end

/-! ## The pass's numbers -/

section
variable [Kraken.Labels] {c : Call} {s : Nat}

/-- **The bounds of a pass** from the layer `s`. -/
theorem Call.LayerOk.lt (h : c.LayerOk s) (hp : Pre c) :
    s + c.gAt s ≤ planDeepStart c.T c.a.N c.a.numNtts c.a.start ∧
      planDeepStart c.T c.a.N c.a.numNtts c.a.start ≤ c.a.N ∧ s ≤ c.a.N ∧ c.gAt s ≤ c.a.N - s ∧ c.a.N ≤ 63 ∧
      c.stepAt s < 2 ^ 64 := by
  obtain ⟨_, _, -, -, -, -, hsN, hN63, -⟩ := hp.args
  have hds : planDeepStart c.T c.a.N c.a.numNtts c.a.start ≤ c.a.N := planDeepStart_le hsN
  have hG : c.gAt s ≤ planDeepStart c.T c.a.N c.a.numNtts c.a.start - s := Nat.min_le_left _ _
  obtain ⟨-, h2⟩ := h
  exact ⟨by omega, hds, by omega, by omega, hN63, Nat.pow_lt_pow_right (by decide) (by omega)⟩

/-- **The model's pass is well formed.** -/
theorem Call.LayerOk.gp_ok (h : c.LayerOk s) (hp : Pre c) : (c.gpAt s).Ok := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, h1, hsN, -, hrows, hmod, -⟩ := hp.pre
  obtain ⟨-, -, hs, hG, -, -⟩ := h.lt hp
  have h0 : c.a.start ≤ s := h.1
  have hw : 2 ^ (c.a.N - c.a.start) ∣ c.a.windowRows := by
    rcases hrows with h | ⟨h, -⟩
    · rw [h]
      exact Nat.pow_dvd_pow 2 (by omega)
    · rw [h]
      exact Nat.pow_dvd_pow 2 (by omega)
  have hb : 2 ^ (c.a.N - s) ∣ 2 ^ (c.a.N - c.a.start) := Nat.pow_dvd_pow 2 (by omega)
  refine ⟨?_, ?_, Nat.dvd_trans hb hw⟩
  · show s + c.gAt s ≤ c.a.N
    omega
  · show 2 ^ (c.a.N - s) ∣ c.a.firstRow
    exact Nat.dvd_trans hb (Nat.dvd_trans hw (Nat.dvd_of_mod_eq_zero hmod))

variable {it : BitVec 64} {t : Nat} {g : Nat → BitVec 64} {d : MachineData}

/-- **The setup's values**: the pass's layers and its step. -/
theorem Call.WAt.vals (hD : c.WAt it s t g d) (hp : Pre c) (hs : c.LayerOk s) {E : Env} (hE : E.vars = g) :
    gaG.eval E = BitVec.ofNat 64 (c.gAt s) ∧
      (Sym.bin .shl .W64 (.lit 1) gaLs).eval E = BitVec.ofNat 64 (c.stepAt s) := by
  obtain ⟨-, hds, hsN, hGN, hN63, -⟩ := hs.lt hp
  have hlt := hs.2
  have hmg : planFit (2 ^ 17) c.a.numNtts < 19 := planFit_lt (by decide)
  have v21 : E.vars 21 = BitVec.ofNat 64 c.a.N := hE ▸ ofNat_of_toNat hD.plan.logD
  have v26 : E.vars 26 = BitVec.ofNat 64 (planDeepStart c.T c.a.N c.a.numNtts c.a.start) :=
    hE ▸ ofNat_of_toNat hD.plan.deepStart
  have v27 : E.vars 27 = BitVec.ofNat 64 (planFit (2 ^ 17) c.a.numNtts) := hE ▸ ofNat_of_toNat hD.plan.maxG
  have v80 : E.vars 80 = BitVec.ofNat 64 s := hE ▸ hD.layer
  have eG : gaG.eval E = BitVec.ofNat 64 (c.gAt s) := by
    show (if CmpOp.apply .ult .W64 (E.vars 27) (BinOp.apply .sub .W64 (E.vars 26) (E.vars 80)) = true then
      E.vars 27 else BinOp.apply .sub .W64 (E.vars 26) (E.vars 80)) = _
    rw [v27, v26, v80, sub_nat (Nat.le_of_lt hlt) (by omega), ult_nat (by omega) (by omega)]
    unfold Call.gAt
    split
    · next h =>
      simp only [decide_eq_true_eq] at h
      rw [Nat.min_eq_right (Nat.le_of_lt h)]
    · next h =>
      simp only [decide_eq_true_eq, Nat.not_lt] at h
      rw [Nat.min_eq_left h]
  refine ⟨eG, ?_⟩
  have eLs : gaLs.eval E = BitVec.ofNat 64 (c.a.N - s - c.gAt s) := by
    show BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (E.vars 21) (E.vars 80)) (gaG.eval E) = _
    rw [v21, v80, sub_nat hsN (by omega), eG, sub_nat hGN (by omega)]
  show BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (gaLs.eval E) = _
  rw [eLs, shl_one (by omega)]
  rfl

/-- **The loads that the setup reads** from the window's record. -/
structure Call.LoadsW (c : Call) (E : Env) : Prop where
  w : E.load 1 0 8 = c.a.w
  len : E.load 1 8 8 = BitVec.ofNat 64 (c.a.windowRows * c.a.numNtts)
  num : E.load 1 16 8 = BitVec.ofNat 64 c.a.numNtts
  first : E.load 1 24 8 = BitVec.ofNat 64 c.a.firstRow

end

section
variable [Host] {c : Call} {s : Nat} {it : BitVec 64} {g : Nat → BitVec 64} {d : MachineData}

/-- A group's words are at most the domain's. -/
theorem Call.LayerOk.group (h : c.LayerOk s) (hp : Pre c) : c.a.numNtts * 2 ^ c.gAt s < 2 ^ 64 := by
  have hdom := hp.num_dom
  obtain ⟨-, -, -, hG, -, -⟩ := h.lt hp
  have h1 : c.a.numNtts * 2 ^ c.gAt s ≤ c.a.numNtts * 2 ^ c.a.N :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  have h62 : (2 : Nat) ^ 62 < 2 ^ 64 := by decide
  omega

/-- **The pass's words at a leaf.** -/
theorem Call.wordsW {inP : Bool} (hp : Pre c) (hs : c.LayerOk s) (hD : c.WAt it s (winSrc inP).tag g d) {E : Env}
    (hE : E.vars = g) (hl : c.LoadsW E) {q : Nat} (hq : g q = BitVec.ofNat 64 c.a.windowRows) {S : SState} {st : Bool}
    (h8 : st = true → c.a.numNtts % 8 = 0) (hW : LeafK inP S q st) :
    PassWords c.a.w (c.gpAt s) (winSrc inP) (gOf (σ602 S) E) := by
  obtain ⟨eG, eStep⟩ := hD.vals hp hs hE
  obtain ⟨-, -, hsN, hGN, hN63, hstep⟩ := hs.lt hp
  obtain ⟨_, _, -, -, hwin, -⟩ := hp.args
  obtain ⟨-, -, -, -, -, -, -, -, -, -, _, _, -, -, -, -, -, -, -, -, -, hfr, -⟩ := hp.pre
  have hn64 : c.a.numNtts < 2 ^ 64 := hwin.2.2.1.1
  have hgrp := hs.group hp
  have hgrp' : 2 ^ c.gAt s * c.a.numNtts < 2 ^ 64 := by
    rw [Nat.mul_comm]
    exact hgrp
  have hP : 2 ^ c.a.N < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hB : 2 ^ (c.a.N - s) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hf : c.a.firstRow / 2 ^ (c.a.N - s) ≤ c.a.firstRow := Nat.div_le_self _ _
  have hr : c.a.windowRows / 2 ^ (c.a.N - s) ≤ c.a.windowRows := Nat.div_le_self _ _
  have hfr' : c.a.firstRow + c.a.windowRows ≤ 2 ^ c.a.N := hfr
  have hfb : c.a.firstRow / 2 ^ (c.a.N - s) < 2 ^ 64 := by omega
  have hnb : c.a.firstRow / 2 ^ (c.a.N - s) + c.a.windowRows / 2 ^ (c.a.N - s) < 2 ^ 64 := by omega
  have v21 : E.vars 21 = BitVec.ofNat 64 c.a.N := hE ▸ ofNat_of_toNat hD.plan.logD
  have v80 : E.vars 80 = BitVec.ofNat 64 s := hE ▸ hD.layer
  have v82 : E.vars 82 = BitVec.ofNat 64 (winSrc inP).tag := hE ▸ hD.tag
  have vq : E.vars q = BitVec.ofNat 64 c.a.windowRows := hE ▸ hq
  have ht3 : gaT3.eval E = false := gaT3_win v82
  obtain ⟨eLs, eB, eFb, eNb, eGrp, e127⟩ := setup_vals v21 v80 eG hl.first vq ((ite_f3 ht3 _ _).trans hl.num) hsN hN63
    hGN hgrp hfr'
  have h127 : (if 1 < c.a.windowRows / 2 ^ (c.a.N - s) then 2 ^ c.gAt s * c.a.numNtts else 0) < 2 ^ 64 := by
    split
    · exact hgrp'
    · decide
  obtain ⟨stream, hby, hal, e176⟩ := stream_vals ht3 st
  have hS : (if stream then BitVec.ofNat 64 8 else E.load 1 16 8).toNat = if stream then 8 else c.a.numNtts := by
    cases stream
    · exact toNat_of hl.num hn64
    · rfl
  have x126 : ((wpStage inP).eval E).toNat = if inP then 2 ^ c.gAt s * c.a.numNtts else 0 := by
    cases inP
    · rfl
    · exact toNat_of ((gaGrpN_eval ht3).trans eGrp) hgrp'
  have x127 : ((wpScr q inP).eval E).toNat =
      if inP then (if decide (1 < c.a.windowRows / 2 ^ (c.a.N - s)) = true then 2 ^ c.gAt s * c.a.numNtts else 0) else
        2 ^ c.gAt s * c.a.numNtts := by
    cases inP
    · exact toNat_of eGrp hgrp'
    · refine (toNat_of ((wpScr_eval ht3 q).trans e127) h127).trans ?_
      by_cases h1 : 1 < c.a.windowRows / 2 ^ (c.a.N - s) <;> simp [h1]
  have htag : (winSrc inP).tag < 2 ^ 64 := by cases inP <;> decide
  unfold LeafK at hW
  rw [hW]
  refine ⟨hl.w, stream, hby, fun e => ⟨hl.w ▸ (hal e).2, h8 (hal e).1⟩, fun x hx => ?_⟩
  obtain ⟨o, v⟩ := x
  have hx' : (o, v) ∈ ([(0, (winSrc inP).tag), (56, c.a.N - s - c.gAt s), (64, 2 ^ (c.a.N - s)), (72, c.a.numNtts),
      (80, s), (88, c.gAt s), (96, c.a.numNtts), (104, c.a.firstRow / 2 ^ (c.a.N - s)),
      (112, c.a.firstRow / 2 ^ (c.a.N - s)),
      (120, c.a.firstRow / 2 ^ (c.a.N - s) + c.a.windowRows / 2 ^ (c.a.N - s)),
      (128, 2 ^ (c.a.N - s)), (136, c.stepAt s), (144, c.a.numNtts), (152, 1),
      (160, if inP then 2 ^ c.gAt s * c.a.numNtts else 0),
      (168, if inP then (if decide (1 < c.a.windowRows / 2 ^ (c.a.N - s)) = true then 2 ^ c.gAt s * c.a.numNtts else 0)
        else
        2 ^ c.gAt s * c.a.numNtts), (176, if stream then 8 else c.a.numNtts),
      (184, if stream then 8 else c.a.numNtts), (32, 0)] : List (Nat × Nat)) := by
    cases inP
    · exact hx
    · exact hx
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx'
  dsimp only
  rcases hx' with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · show (gOf (σK inP S q st) E 106).toNat = _
    rw [σK_106]
    exact toNat_of v82 htag
  · show (gOf (σK inP S q st) E 113).toNat = _
    rw [σK_113]
    exact toNat_of eLs (by omega)
  · show (gOf (σK inP S q st) E 114).toNat = _
    rw [σK_114]
    exact toNat_of eB hB
  · show (gOf (σK inP S q st) E 115).toNat = _
    rw [σK_115]
    exact toNat_of hl.num hn64
  · show (gOf (σK inP S q st) E 116).toNat = _
    rw [σK_116]
    exact toNat_of v80 (by omega)
  · show (gOf (σK inP S q st) E 117).toNat = _
    rw [σK_117]
    exact toNat_of eG (by omega)
  · show (gOf (σK inP S q st) E 118).toNat = _
    rw [σK_118]
    exact toNat_of hl.num hn64
  · show (gOf (σK inP S q st) E 119).toNat = _
    rw [σK_119]
    exact toNat_of eFb hfb
  · show (gOf (σK inP S q st) E 120).toNat = _
    rw [σK_120]
    exact toNat_of eFb hfb
  · show (gOf (σK inP S q st) E 121).toNat = _
    rw [σK_121]
    exact toNat_of eNb hnb
  · show (gOf (σK inP S q st) E 122).toNat = _
    rw [σK_122]
    exact toNat_of eB hB
  · show (gOf (σK inP S q st) E 123).toNat = _
    rw [σK_123]
    exact toNat_of eStep hstep
  · show (gOf (σK inP S q st) E 124).toNat = _
    rw [σK_124]
    exact toNat_of ((ite_f3 ht3 _ _).trans hl.num) hn64
  · show (gOf (σK inP S q st) E 125).toNat = _
    rw [σK_125]
    exact toNat_of (ite_f3 ht3 (.lit 8) (.lit 1)) (by decide)
  · show (gOf (σK inP S q st) E 126).toNat = _
    rw [σK_126]
    exact x126
  · show (gOf (σK inP S q st) E 127).toNat = _
    rw [σK_127]
    exact x127
  · show (gOf (σK inP S q st) E 128).toNat = _
    rw [σK_128]
    exact (congrArg BitVec.toNat e176).trans hS
  · show (gOf (σK inP S q st) E 129).toNat = _
    rw [σK_129]
    exact (congrArg BitVec.toNat ((ite_f3 ht3 _ _).trans e176)).trans hS
  · show (gOf (σK inP S q st) E 110).toNat = _
    rw [σK_110]
    exact rfl

end

end

#guard_axioms Call.wordsW
#guard_axioms Call.LayerOk.gp_ok

end ProverX64V3Clmul.Ntt.Transform
