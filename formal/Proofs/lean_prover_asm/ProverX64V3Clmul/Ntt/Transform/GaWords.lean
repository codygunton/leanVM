module

public import ProverX64V3Clmul.Ntt.Transform.GaVals
public import ProverAsm.Contract.Commit.TransformJobs
import all ProverX64V3Clmul.Ntt.Transform.GaWalks
import ProverAsm.Heavy

/-!
# `transform`'s first gathered pass: the values of its words

The setup (461 to 602) writes the pass's 24 words, the address of the window's words and the stream byte in the frame.
`LeafW` lays out a leaf's values as symbols, for a pass that reads the lanes. `Call.passV` gives their values
(`Call.PassV`): the words of `GatheredRunSpec`'s environment (`gpassWords`) for the pass `Call.passGp` and the source
`Call.passSrc`, the message in lane blocks.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs
open ProverAsm.Commit.X64.Keep (sub_nat add_nat ult_nat)

set_option Elab.async false

@[expose] public section

/-! ## A leaf's values -/

/-- `log_d - layer` masked to `6` bits, the pass's blocks' shift. -/
def gaSh : Sym := .bin .and .W32 (.un .trunc .W32 (.bin .sub .W64 (.var 21) (.var 80))) (.lit 63)

/-- The window's `num_ntts`. -/
def gaNn : Sym := .load 1 16 8

/-- The pass's first block: the window's first row shifted. -/
def gaFb : Sym := .bin .shr .W64 (.load 1 24 8) gaSh

/-- The pass's blocks: the window's rows (ghost `q`, a division's quotient) shifted. -/
def gaNb (q : Nat) : Sym := .bin .shr .W64 (.var q) gaSh

/-- A group's row width: `64` for a pass that reads the lanes, else `num_ntts`. -/
def gaWid : Sym := .ite gaT3 (.lit 64) gaNn

/-- A group's words: the row width by `2^g`. -/
def gaGrp : Sym := .bin .shl .W64 gaWid gaG

/-- The window's words 64-byte aligned: `(w + 56) & !63 = w`. -/
def gaStB : SBool :=
  .cmp .eq .W64 (.bin .and .W64 (.bin .add .W64 (.load 1 0 8) (.lit 56)) (.lit 18446744073709551552)) (.load 1 0 8)

/-- The stream test's byte. -/
def gaSt : Sym := .bin .merge .W8 (.lit 0) (.ite gaStB (.lit 1) (.lit 0))

/-- The stream's word at `504(%rsp)` (`st`: the test ran). -/
def gaS176 : Bool → Sym
  | false => .ite gaT3 (.lit 8) gaNn
  | true => .ite gaT3 (.lit 8) (.ite (.not (.cmp .eq .W8 (.bin .and .W8 gaSt gaSt) (.lit 0))) (.lit 8) gaNn)

/-- The stream byte (`512(%rsp)`). -/
def gaByte : Bool → Sym
  | false => .lit 0
  | true => .un .trunc .W8 gaSt

/-- The scratch's words (`496(%rsp)`): a group's, but none for one block. -/
def gaW127 (q : Nat) : Sym :=
  .ite (.cmp .ult .W64 (gaNb q) (.lit 2)) (.lit 0)
    (.ite (.cmp .ult .W64 gaFb (.bin .add .W64 (gaNb q) gaFb)) gaGrp (.lit 0))

/-- **The edge into `c602` laid out** for a pass that reads the lanes, the window's rows in the ghost `q`, the stream
test run or not (`st`): the ghosts `83` to `86` as the leaf left them, then the address of the window's words, the
stream byte and the pass's 24 words (`106` to `129`). -/
def σV (S : SState) (q : Nat) (st : Bool) : List (Nat × Sym) :=
  [(83, regV S .r12), (84, regV S .r14), (85, regV S .rbx), (86, regV S .r15), (100, .load 1 0 8),
    (101, memV S 0 144), (130, memV S 0 16), (131, gaByte st), (106, .var 82), (107, .load 3 8 8),
    (108, .load 3 16 8), (109, .load 3 24 8), (110, .load 3 8 8), (111, .load 3 16 8), (112, .load 3 24 8),
    (113, gaLs), (114, .bin .shl .W64 (.lit 1) gaSh), (115, gaNn), (116, .var 80), (117, gaG), (118, gaNn),
    (119, gaFb), (120, gaFb), (121, .bin .add .W64 (gaNb q) gaFb), (122, .bin .shl .W64 (.lit 1) gaSh),
    (123, .bin .shl .W64 (.lit 1) gaLs), (124, gaWid), (125, .ite gaT3 (.lit 8) (.lit 1)), (126, gaGrp),
    (127, gaW127 q), (128, gaS176 st), (129, .ite gaT3 gaNn (gaS176 st))]

/-- A leaf's values are `σV`'s. -/
def LeafW (S : SState) (q : Nat) (st : Bool) : Prop := σ602 S = σV S q st

theorem w486W_2 : LeafW w486.S2 90 false := by
  unfold LeafW
  decide +kernel

theorem w486W_3 : LeafW w486.S3 90 true := by
  unfold LeafW
  decide +kernel

theorem w491W_2 : LeafW w491.S2 92 false := by
  unfold LeafW
  decide +kernel

theorem w491W_3 : LeafW w491.S3 92 true := by
  unfold LeafW
  decide +kernel

/-! ## 64-bit values -/

/-- `a >> m` of a value. -/
theorem shr_nat {a m : Nat} (hm : m < 64) (ha : a < 2 ^ 64) :
    BinOp.apply .shr .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 m) = BitVec.ofNat 64 (a / 2 ^ m) := by
  simp only [BinOp.apply, low_W64, ext_W64, shiftCount_table m hm]
  apply BitVec.eq_of_toNat_eq
  rw [show ∀ (x : BitVec 64) (n : Nat), (x.ushiftRight n).toNat = x.toNat >>> n from fun _ _ => rfl,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)]

theorem toNat_of {x : BitVec 64} {n : Nat} (h : x = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) : x.toNat = n := by
  rw [h, toNat_lit hn]

section
variable [Kraken.Labels] {E : Env}

/-! `σV`'s ghosts for the pass's words, each at its literal index. -/

theorem σV_106 (S : SState) (q : Nat) (st : Bool) :
    gOf (σV S q st) E 106 = (.var 82 : Sym).eval E := rfl

theorem σV_107 (S : SState) (q : Nat) (st : Bool) :
    gOf (σV S q st) E 107 = (.load 3 8 8 : Sym).eval E := rfl

theorem σV_108 (S : SState) (q : Nat) (st : Bool) :
    gOf (σV S q st) E 108 = (.load 3 16 8 : Sym).eval E := rfl

theorem σV_109 (S : SState) (q : Nat) (st : Bool) :
    gOf (σV S q st) E 109 = (.load 3 24 8 : Sym).eval E := rfl

theorem σV_110 (S : SState) (q : Nat) (st : Bool) :
    gOf (σV S q st) E 110 = (.load 3 8 8 : Sym).eval E := rfl

theorem σV_111 (S : SState) (q : Nat) (st : Bool) :
    gOf (σV S q st) E 111 = (.load 3 16 8 : Sym).eval E := rfl

theorem σV_112 (S : SState) (q : Nat) (st : Bool) :
    gOf (σV S q st) E 112 = (.load 3 24 8 : Sym).eval E := rfl

theorem σV_113 (S : SState) (q : Nat) (st : Bool) :
    gOf (σV S q st) E 113 = (gaLs : Sym).eval E := rfl

theorem σV_114 (S : SState) (q : Nat) (st : Bool) :
    gOf (σV S q st) E 114 = (.bin .shl .W64 (.lit 1) gaSh : Sym).eval E := rfl

theorem σV_115 (S : SState) (q : Nat) (st : Bool) :
    gOf (σV S q st) E 115 = (gaNn : Sym).eval E := rfl

theorem σV_116 (S : SState) (q : Nat) (st : Bool) :
    gOf (σV S q st) E 116 = (.var 80 : Sym).eval E := rfl

theorem σV_117 (S : SState) (q : Nat) (st : Bool) :
    gOf (σV S q st) E 117 = (gaG : Sym).eval E := rfl

theorem σV_118 (S : SState) (q : Nat) (st : Bool) :
    gOf (σV S q st) E 118 = (gaNn : Sym).eval E := rfl

theorem σV_119 (S : SState) (q : Nat) (st : Bool) :
    gOf (σV S q st) E 119 = (gaFb : Sym).eval E := rfl

theorem σV_120 (S : SState) (q : Nat) (st : Bool) :
    gOf (σV S q st) E 120 = (gaFb : Sym).eval E := rfl

theorem σV_121 (S : SState) (q : Nat) (st : Bool) :
    gOf (σV S q st) E 121 = (.bin .add .W64 (gaNb q) gaFb : Sym).eval E := rfl

theorem σV_122 (S : SState) (q : Nat) (st : Bool) :
    gOf (σV S q st) E 122 = (.bin .shl .W64 (.lit 1) gaSh : Sym).eval E := rfl

theorem σV_123 (S : SState) (q : Nat) (st : Bool) :
    gOf (σV S q st) E 123 = (.bin .shl .W64 (.lit 1) gaLs : Sym).eval E := rfl

theorem σV_124 (S : SState) (q : Nat) (st : Bool) :
    gOf (σV S q st) E 124 = (gaWid : Sym).eval E := rfl

theorem σV_125 (S : SState) (q : Nat) (st : Bool) :
    gOf (σV S q st) E 125 = (.ite gaT3 (.lit 8) (.lit 1) : Sym).eval E := rfl

theorem σV_126 (S : SState) (q : Nat) (st : Bool) :
    gOf (σV S q st) E 126 = (gaGrp : Sym).eval E := rfl

theorem σV_127 (S : SState) (q : Nat) (st : Bool) :
    gOf (σV S q st) E 127 = (gaW127 q : Sym).eval E := rfl

theorem σV_128 (S : SState) (q : Nat) (st : Bool) :
    gOf (σV S q st) E 128 = (gaS176 st : Sym).eval E := rfl

theorem σV_129 (S : SState) (q : Nat) (st : Bool) :
    gOf (σV S q st) E 129 = (.ite gaT3 gaNn (gaS176 st) : Sym).eval E := rfl

/-- A choice on the source's tag, for the tag `3`. -/
theorem ite_t3 (ht3 : gaT3.eval E = true) (a b : Sym) : (Sym.ite gaT3 a b).eval E = a.eval E := by
  show (if gaT3.eval E = true then a.eval E else b.eval E) = _
  rw [ht3]
  rfl

/-- The stream's word for the tag `3`. -/
theorem gaS176_eval (ht3 : gaT3.eval E = true) (st : Bool) : (gaS176 st).eval E = BitVec.ofNat 64 8 := by
  cases st
  · exact ite_t3 ht3 _ _
  · exact ite_t3 ht3 _ _

/-- The stream test holds only for a window on 64-byte lines. -/
theorem gaStB_align (h : gaStB.eval E = true) : (E.load 1 0 8).toNat % 64 = 0 := by
  have h1 : (low .W64 (BinOp.apply .and .W64 (BinOp.apply .add .W64 (E.load 1 0 8) (BitVec.ofNat 64 56))
      (BitVec.ofNat 64 18446744073709551552)) == low .W64 (E.load 1 0 8)) = true := h
  rw [beq_iff_eq] at h1
  simp only [BinOp.apply, low_W64, ext_W64] at h1
  have h2 : E.load 1 0 8 &&& BitVec.ofNat 64 63 = 0#64 := by
    rw [← h1, BitVec.and_assoc,
      show BitVec.ofNat 64 18446744073709551552 &&& BitVec.ofNat 64 63 = 0#64 by decide, BitVec.and_zero]
  have h3 : (E.load 1 0 8).toNat &&& 63 = 0 := (BitVec.toNat_and _ _).symm.trans (congrArg BitVec.toNat h2)
  rwa [show (E.load 1 0 8).toNat &&& 63 = (E.load 1 0 8).toNat % 64 from Nat.and_two_pow_sub_one_eq_mod _ 6] at h3

/-- The stream byte is `0`, or `1` for a window on 64-byte lines. -/
theorem gaByte_eval (st : Bool) :
    ∃ stream : Bool, ((gaByte st).eval E).toNat % 256 = (if stream then 1 else 0) ∧
      (stream = true → (E.load 1 0 8).toNat % 64 = 0) := by
  cases st
  · exact ⟨false, rfl, fun h => absurd h (by decide)⟩
  · have h : gaSt.eval E = (BitVec.ofNat 64 0).replaceLow (low .W8 (if gaStB.eval E = true then BitVec.ofNat 64 1 else
        BitVec.ofNat 64 0)) := rfl
    refine ⟨gaStB.eval E, ?_, gaStB_align⟩
    show (UnOp.apply .trunc .W8 (gaSt.eval E)).toNat % 256 = _
    rw [h]
    cases gaStB.eval E <;> decide +kernel

/-- **The blocks' and the group's values**: `D = N - s` the layers left, `G` the pass's, `fr` the window's first row,
`rows` its rows in the ghost `q`. -/
theorem setup_vals {N s G fr rows q : Nat} (v21 : E.vars 21 = BitVec.ofNat 64 N)
    (v80 : E.vars 80 = BitVec.ofNat 64 s) (eG : gaG.eval E = BitVec.ofNat 64 G)
    (l24 : E.load 1 24 8 = BitVec.ofNat 64 fr) (vq : E.vars q = BitVec.ofNat 64 rows) (ht3 : gaT3.eval E = true)
    (hsN : s ≤ N) (hN : N ≤ 63) (hG : G ≤ N - s) (hgrp : 64 * 2 ^ G < 2 ^ 64) (hfr : fr + rows ≤ 2 ^ N) :
    gaLs.eval E = BitVec.ofNat 64 (N - s - G) ∧
      (Sym.bin .shl .W64 (.lit 1) gaSh).eval E = BitVec.ofNat 64 (2 ^ (N - s)) ∧
      gaFb.eval E = BitVec.ofNat 64 (fr / 2 ^ (N - s)) ∧
      (Sym.bin .add .W64 (gaNb q) gaFb).eval E = BitVec.ofNat 64 (fr / 2 ^ (N - s) + rows / 2 ^ (N - s)) ∧
      gaGrp.eval E = BitVec.ofNat 64 (2 ^ G * 64) ∧
      (gaW127 q).eval E = BitVec.ofNat 64 (if 1 < rows / 2 ^ (N - s) then 2 ^ G * 64 else 0) := by
  have hN64 : N < 2 ^ 64 := by omega
  have hD : N - s < 64 := by omega
  have hD64 : N - s < 2 ^ 64 := by omega
  have hG6 : G < 64 := by omega
  have hP : 2 ^ N < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hfr64 : fr < 2 ^ 64 := by omega
  have hro64 : rows < 2 ^ 64 := by omega
  have hf : fr / 2 ^ (N - s) ≤ fr := Nat.div_le_self _ _
  have hr : rows / 2 ^ (N - s) ≤ rows := Nat.div_le_self _ _
  have hf64 : fr / 2 ^ (N - s) < 2 ^ 64 := by omega
  have hr64 : rows / 2 ^ (N - s) < 2 ^ 64 := by omega
  have hsum : rows / 2 ^ (N - s) + fr / 2 ^ (N - s) < 2 ^ 64 := by omega
  have eD : BinOp.apply .sub .W64 (E.vars 21) (E.vars 80) = BitVec.ofNat 64 (N - s) := by
    rw [v21, v80, sub_nat hsN hN64]
  have eSh : gaSh.eval E = BitVec.ofNat 64 (N - s) := by
    show BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (BinOp.apply .sub .W64 (E.vars 21) (E.vars 80)))
      (BitVec.ofNat 64 63) = _
    have h32 : (BitVec.ofNat 64 (N - s)).toNat < 2 ^ 32 := by
      rw [toNat_lit hD64]
      omega
    rw [eD, show UnOp.apply .trunc .W32 (BitVec.ofNat 64 (N - s)) = BitVec.ofNat 64 (N - s) from ext_low_W32 h32]
    exact and63_table _ hD
  have eFb : gaFb.eval E = BitVec.ofNat 64 (fr / 2 ^ (N - s)) := by
    show BinOp.apply .shr .W64 (E.load 1 24 8) (gaSh.eval E) = _
    rw [l24, eSh, shr_nat hD hfr64]
  have eNb : (gaNb q).eval E = BitVec.ofNat 64 (rows / 2 ^ (N - s)) := by
    show BinOp.apply .shr .W64 (E.vars q) (gaSh.eval E) = _
    rw [vq, eSh, shr_nat hD hro64]
  have eGrp : gaGrp.eval E = BitVec.ofNat 64 (2 ^ G * 64) := by
    show BinOp.apply .shl .W64 (gaWid.eval E) (gaG.eval E) = _
    rw [show gaWid.eval E = BitVec.ofNat 64 64 from ite_t3 ht3 _ _, eG, shl_nat hG6 hgrp, Nat.mul_comm]
  refine ⟨?_, ?_, eFb, ?_, eGrp, ?_⟩
  · show BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (E.vars 21) (E.vars 80)) (gaG.eval E) = _
    rw [eD, eG, sub_nat hG hD64]
  · show BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (gaSh.eval E) = _
    rw [eSh, shl_one hD]
  · show BinOp.apply .add .W64 ((gaNb q).eval E) (gaFb.eval E) = _
    rw [eNb, eFb, add_nat, Nat.add_comm]
  · show (if CmpOp.apply .ult .W64 ((gaNb q).eval E) (BitVec.ofNat 64 2) = true then BitVec.ofNat 64 0 else
      if CmpOp.apply .ult .W64 (gaFb.eval E) (BinOp.apply .add .W64 ((gaNb q).eval E) (gaFb.eval E)) = true then
        gaGrp.eval E else BitVec.ofNat 64 0) = _
    rw [eNb, eFb, eGrp, add_nat, ult_nat hr64 (show 2 < 2 ^ 64 by decide), ult_nat hf64 hsum]
    by_cases h1 : 1 < rows / 2 ^ (N - s)
    · rw [decide_eq_false (show ¬ rows / 2 ^ (N - s) < 2 by omega),
        decide_eq_true (show fr / 2 ^ (N - s) < rows / 2 ^ (N - s) + fr / 2 ^ (N - s) by omega), ite_eq_left h1]
      rfl
    · rw [decide_eq_true (show rows / 2 ^ (N - s) < 2 by omega), ite_eq_right h1]
      rfl

end

/-! ## The pass -/

/-- **The first gathered pass**, as the model's: from the layer `start`, of `passG` layers, on the window. -/
def Call.passGp (c : Call) : ProverAsm.Model.Ntt.Gathered where
  D := c.a.N
  layer := c.a.start
  g := c.passG
  numNtts := c.a.numNtts
  firstRow := c.a.firstRow
  held := c.a.windowRows

/-- **The first gathered pass's source**: the message in lane blocks. -/
def Call.passSrc (c : Call) : GSrc := .lanes c.a.msgPtr c.a.msg.length c.a.nLanes

/-- **The pass's words as ghosts**: the address of the window's words (`100`), the stream byte (`131`), `1`
only for a window on 64-byte lines, and `gpassWords`, the word at `8 i` the ghost `106 + i`. -/
def Call.PassV (c : Call) (g : Nat → BitVec 64) : Prop :=
  g 100 = c.a.w ∧ ∃ stream : Bool, (g 131).toNat % 256 = (if stream then 1 else 0) ∧
    (stream = true → c.a.w.toNat % 64 = 0) ∧ ∀ w ∈ gpassWords c.passGp c.passSrc stream, (g (106 + w.1 / 8)).toNat = w.2

theorem Call.PassV.congr {c : Call} {g g' : Nat → BitVec 64} (h : c.PassV g) (hg : ∀ j, 100 ≤ j → g' j = g j) :
    c.PassV g' := by
  obtain ⟨hw, stream, hs, hal, hp⟩ := h
  refine ⟨by rw [hg 100 (by decide)]; exact hw, stream, by rw [hg 131 (by decide)]; exact hs, hal,
    fun w hw => ?_⟩
  rw [hg (106 + w.1 / 8) (by omega)]
  exact hp w hw

/-- **The loads that the setup reads**: the window's words, length, `num_ntts` and first row; the message's words,
length and lanes from the source's record. -/
structure Call.Loads [Kraken.Labels] (c : Call) (E : Env) : Prop where
  w : E.load 1 0 8 = c.a.w
  len : E.load 1 8 8 = BitVec.ofNat 64 (c.a.windowRows * c.a.numNtts)
  num : E.load 1 16 8 = BitVec.ofNat 64 c.a.numNtts
  first : E.load 1 24 8 = BitVec.ofNat 64 c.a.firstRow
  msg : E.load 3 8 8 = c.a.msgPtr
  msgLen : E.load 3 16 8 = BitVec.ofNat 64 c.a.msg.length
  lanes : E.load 3 24 8 = BitVec.ofNat 64 c.a.nLanes

section
variable [Host] {k : Nat} {c : Call} {Sc : Nat} {it : BitVec 64}

/-- **A row of `num_ntts` words of the domain's rows** is at most `2^62` words. -/
theorem Pre.num_dom (hp : Pre c) : c.a.numNtts * 2 ^ c.a.N ≤ 2 ^ 62 := by
  obtain ⟨_, _, -, -, hwin, -, hsN, -⟩ := hp.args
  have hnw : c.a.w.toNat + 8 * (c.a.windowRows * c.a.numNtts) ≤ 2 ^ 64 := hwin.2.2.2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, _, _, -, -, -, -, hs1, -, -, hrows, -⟩ := hp.pre
  rcases hrows with he | ⟨he, -⟩
  · rw [he, Nat.mul_comm (2 ^ c.a.N)] at hnw
    generalize c.a.numNtts * 2 ^ c.a.N = P at hnw ⊢
    omega
  · have e : 2 ^ c.a.N = 2 ^ (c.a.N - 1) * 2 := by
      rw [← Nat.pow_succ]
      congr 1
      omega
    rw [he] at hnw
    rw [e, ← Nat.mul_assoc, Nat.mul_comm c.a.numNtts]
    generalize 2 ^ (c.a.N - 1) * c.a.numNtts = P at hnw ⊢
    omega

/-- **The pass's words at a leaf** (`Call.PassV`). -/
theorem Call.passV (hp : Pre c) {g : Nat → BitVec 64} {d : MachineData} (hD : c.DAt Sc it g d)
    (h2 : (g 2).toNat = c.a.start) {E : Env} (hE : E.vars = g) (hl : c.Loads E) {q : Nat}
    (hq : g q = BitVec.ofNat 64 c.a.windowRows) {S : SState} {st : Bool} (hW : LeafW S q st) :
    c.PassV (gOf (σ602 S) E) := by
  obtain ⟨eG, eStep⟩ := hD.vals hp h2 hE
  obtain ⟨-, h21, -, -, -, -, -, -, -, hrl⟩ := hD.plan
  obtain ⟨hGN, hLs, hG64, hstep⟩ := Call.pass_lt hp hrl
  obtain ⟨_, _, -, -, hwin, -, hsN, hN63, -, -, -, hu16, hu24, -⟩ := hp.args
  obtain ⟨-, -, -, -, -, -, -, -, -, -, _, _, -, -, -, -, -, -, -, -, -, hfr, -⟩ := hp.pre
  have hn0 := hp.num_pos
  have hdom := hp.num_dom
  have hn64 : c.a.numNtts < 2 ^ 64 := hwin.2.2.1.1
  have hlen64 : c.a.msg.length < 2 ^ 64 := hu16.1
  have hnl64 : c.a.nLanes < 2 ^ 64 := hu24.1
  have h3 : 3 ≤ c.a.N - c.a.start - c.passG := hrl.2.2
  have h8 : c.a.numNtts % 8 = 0 := hrl.2.1
  -- a group's words are at most the domain's
  have hgrp : 64 * 2 ^ c.passG < 2 ^ 64 := by
    have e : 64 * 2 ^ c.passG = 8 * 2 ^ (c.passG + 3) := by
      rw [Nat.pow_add]
      omega
    have h1 : 8 * 2 ^ (c.passG + 3) ≤ c.a.numNtts * 2 ^ c.a.N :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
    have h62 : (2 : Nat) ^ 62 < 2 ^ 64 := by decide
    omega
  have hgrp' : 2 ^ c.passG * 64 < 2 ^ 64 := by
    rw [Nat.mul_comm]
    exact hgrp
  have hP : 2 ^ c.a.N < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hB : 2 ^ (c.a.N - c.a.start) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hf : c.a.firstRow / 2 ^ (c.a.N - c.a.start) ≤ c.a.firstRow := Nat.div_le_self _ _
  have hr : c.a.windowRows / 2 ^ (c.a.N - c.a.start) ≤ c.a.windowRows := Nat.div_le_self _ _
  have hfr' : c.a.firstRow + c.a.windowRows ≤ 2 ^ c.a.N := hfr
  have hfb : c.a.firstRow / 2 ^ (c.a.N - c.a.start) < 2 ^ 64 := by omega
  have hnb : c.a.firstRow / 2 ^ (c.a.N - c.a.start) + c.a.windowRows / 2 ^ (c.a.N - c.a.start) < 2 ^ 64 := by omega
  have hs64 : c.a.start < 2 ^ 64 := by omega
  have hLs64 : c.a.N - c.a.start - c.passG < 2 ^ 64 := by omega
  -- the ghosts' values
  have v21 : E.vars 21 = BitVec.ofNat 64 c.a.N := by
    rw [hE]
    exact ofNat_of_toNat h21
  have v80 : E.vars 80 = BitVec.ofNat 64 c.a.start := by
    rw [hE, hD.layer]
    exact ofNat_of_toNat h2
  have v82 : E.vars 82 = BitVec.ofNat 64 3 := by
    rw [hE]
    exact hD.tag
  have vq : E.vars q = BitVec.ofNat 64 c.a.windowRows := by
    rw [hE]
    exact hq
  have ht3 : gaT3.eval E = true := gaT3_eval v82
  obtain ⟨eLs, eB, eFb, eNb, eGrp, e127⟩ := setup_vals v21 v80 eG hl.first vq ht3 hsN hN63 hGN hgrp hfr'
  have h127 : (if 1 < c.a.windowRows / 2 ^ (c.a.N - c.a.start) then 2 ^ c.passG * 64 else 0) < 2 ^ 64 := by
    split
    · exact hgrp'
    · decide
  obtain ⟨stream, hs, hal⟩ := gaByte_eval (E := E) st
  unfold LeafW at hW
  rw [hW]
  refine ⟨hl.w, stream, hs, fun e => hl.w ▸ hal e, fun w hw => ?_⟩
  obtain ⟨o, v⟩ := w
  have hw' : (o, v) ∈ ([(0, 3), (56, c.a.N - c.a.start - c.passG), (64, 2 ^ (c.a.N - c.a.start)), (72, c.a.numNtts),
      (80, c.a.start), (88, c.passG), (96, c.a.numNtts), (104, c.a.firstRow / 2 ^ (c.a.N - c.a.start)),
      (112, c.a.firstRow / 2 ^ (c.a.N - c.a.start)),
      (120, c.a.firstRow / 2 ^ (c.a.N - c.a.start) + c.a.windowRows / 2 ^ (c.a.N - c.a.start)),
      (128, 2 ^ (c.a.N - c.a.start)), (136, c.passStep), (144, 64), (152, 8), (160, 2 ^ c.passG * 64),
      (168, if decide (1 < c.a.windowRows / 2 ^ (c.a.N - c.a.start)) = true then 2 ^ c.passG * 64 else 0), (176, 8),
      (184, c.a.numNtts)] ++ [(8, c.a.msgPtr.toNat), (16, c.a.msg.length), (24, c.a.nLanes),
      (32, c.a.msgPtr.toNat), (40, c.a.msg.length), (48, c.a.nLanes)] : List (Nat × Nat)) := hw
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hw'
  dsimp only
  rcases hw' with
    (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · show (gOf (σV S q st) E 106).toNat = _
    rw [σV_106]
    exact toNat_of v82 (by decide)
  · show (gOf (σV S q st) E 113).toNat = _
    rw [σV_113]
    exact toNat_of eLs hLs64
  · show (gOf (σV S q st) E 114).toNat = _
    rw [σV_114]
    exact toNat_of eB hB
  · show (gOf (σV S q st) E 115).toNat = _
    rw [σV_115]
    exact toNat_of hl.num hn64
  · show (gOf (σV S q st) E 116).toNat = _
    rw [σV_116]
    exact toNat_of v80 hs64
  · show (gOf (σV S q st) E 117).toNat = _
    rw [σV_117]
    exact toNat_of eG hG64
  · show (gOf (σV S q st) E 118).toNat = _
    rw [σV_118]
    exact toNat_of hl.num hn64
  · show (gOf (σV S q st) E 119).toNat = _
    rw [σV_119]
    exact toNat_of eFb hfb
  · show (gOf (σV S q st) E 120).toNat = _
    rw [σV_120]
    exact toNat_of eFb hfb
  · show (gOf (σV S q st) E 121).toNat = _
    rw [σV_121]
    exact toNat_of eNb hnb
  · show (gOf (σV S q st) E 122).toNat = _
    rw [σV_122]
    exact toNat_of eB hB
  · show (gOf (σV S q st) E 123).toNat = _
    rw [σV_123]
    exact toNat_of eStep hstep
  · show (gOf (σV S q st) E 124).toNat = _
    rw [σV_124]
    exact toNat_of (ite_t3 ht3 (.lit 64) gaNn) (by decide)
  · show (gOf (σV S q st) E 125).toNat = _
    rw [σV_125]
    exact toNat_of (ite_t3 ht3 (.lit 8) (.lit 1)) (by decide)
  · show (gOf (σV S q st) E 126).toNat = _
    rw [σV_126]
    exact toNat_of eGrp hgrp'
  · show (gOf (σV S q st) E 127).toNat = _
    rw [σV_127]
    refine (toNat_of e127 h127).trans ?_
    by_cases h1 : 1 < c.a.windowRows / 2 ^ (c.a.N - c.a.start) <;> simp [h1]
  · show (gOf (σV S q st) E 128).toNat = _
    rw [σV_128]
    exact toNat_of (gaS176_eval ht3 st) (by decide)
  · show (gOf (σV S q st) E 129).toNat = _
    rw [σV_129]
    exact toNat_of ((ite_t3 ht3 gaNn (gaS176 st)).trans hl.num) hn64
  · show (gOf (σV S q st) E 107).toNat = _
    rw [σV_107]
    exact congrArg BitVec.toNat hl.msg
  · show (gOf (σV S q st) E 108).toNat = _
    rw [σV_108]
    exact toNat_of hl.msgLen hlen64
  · show (gOf (σV S q st) E 109).toNat = _
    rw [σV_109]
    exact toNat_of hl.lanes hnl64
  · show (gOf (σV S q st) E 110).toNat = _
    rw [σV_110]
    exact congrArg BitVec.toNat hl.msg
  · show (gOf (σV S q st) E 111).toNat = _
    rw [σV_111]
    exact toNat_of hl.msgLen hlen64
  · show (gOf (σV S q st) E 112).toNat = _
    rw [σV_112]
    exact toNat_of hl.lanes hnl64

/-! ## The loads -/

/-- **The source's words from `8` on are the entry's**: the code writes only its tag. -/
theorem Call.DAt.src_same {g : Nat → BitVec 64} {d : MachineData} (h : c.DAt Sc it g d) (hp : Pre c)
    (hit : c.ItOk it) (harg : ∀ q, InRange (off (rspOf c.m0) 8) 8 q → ¬ c.σ.own q ∧ ¬ scratchRet c.m0 c.S q)
    (hSc : Sc + 624 ≤ c.S) {i : Nat} (h8 : 8 ≤ i) (hi : i < 32) :
    d.dmem.get? (reg c.m0 .r8 + BitVec.ofNat 64 i) = c.m0.dmem.get? (reg c.m0 .r8 + BitVec.ofNat 64 i) := by
  obtain ⟨hall, hpw⟩ := hp.entry_facts
  have aFS : Apart (rspOf c.m0 - BitVec.ofNat 64 fsz) (fsz + 8) (reg c.m0 .r8) 32 :=
    List.pairwise_iff_getElem.mp hpw 0 3 (by simp) (by simp) (by decide)
  have hnF : NoWrap (rspOf c.m0 - BitVec.ofNat 64 fsz) (fsz + 8) :=
    (hall (rspOf c.m0 - BitVec.ofNat 64 fsz, fsz + 8) (by simp)).1
  obtain ⟨hnS, hmS⟩ := hall (reg c.m0 .r8, 32) (by simp)
  have hin : InRange (reg c.m0 .r8) 32 (reg c.m0 .r8 + BitVec.ofNat 64 i) := in_off hi (by decide)
  have hreg : InRegions c.regs (reg c.m0 .r8 + BitVec.ofNat 64 i) := ⟨(reg c.m0 .r8, 32), by simp [Call.regs], hin⟩
  refine h.mem _ fun hw => ?_
  rcases hw with (hw | hw | hw) | hw | hw | hw
  · exact Fragment.not_apart hnF hnS (Nat.lt_of_lt_of_le hw (Nat.le_add_right _ _)) hin aFS
  · unfold InRange at hw
    rw [BitVec.add_comm, BitVec.add_sub_cancel, toNat_lit (show i < 2 ^ 64 by omega)] at hw
    omega
  · have e := eq_one hw
    rw [e] at hreg
    exact hit.1 hreg
  · exact (hp.regs_off harg hSc hreg).1 hw
  · exact (hp.regs_off harg hSc hreg).2 hw
  · have hs := hmS i hi
    unfold Unm at hw
    rw [Option.isNone_iff_eq_none.mp hw] at hs
    cases hs

/-- **The setup's loads** at `c461k` are the entry's window and source. -/
theorem Call.loads461 (hp : Pre c) (hit : c.ItOk it)
    (harg : ∀ q, InRange (off (rspOf c.m0) 8) 8 q → ¬ c.σ.own q ∧ ¬ scratchRet c.m0 c.S q) (hSc : Sc + 624 ≤ c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c461k (c.DAt Sc it) g st (rtRel c.σ.own)) :
    c.Loads (c461k.envAt k g st.data) := by
  obtain ⟨_, _, -, -, hwin, -, -, -, hr8, -, hu8, hu16, hu24, -⟩ := hp.args
  have win : ∀ {o v : Nat}, o + 8 ≤ 32 → UsizeAt c.m0.dmem (off c.a.win o) v →
      (c461k.envAt k g st.data).load 1 o 8 = BitVec.ofNat 64 v := fun ho hw =>
    Call.DAt.win_load hp hit harg hSc (A := c461k) rfl hA hA.p ho hw
  have hb3 : (c461k.envAt k g st.data).regions[3]? = some (reg c.m0 .r8, 32) :=
    (regions_at (A := c461k) (r := 3) (j := Reg64.r8.idx) (n := 32) rfl).trans
      (congrArg (fun x => some (x, 32)) (hA.fixed.regs .r8))
  have src : ∀ {o v : Nat}, 8 ≤ o → o + 8 ≤ 32 → UsizeAt c.m0.dmem (off c.a.src o) v →
      (c461k.envAt k g st.data).load 3 o 8 = BitVec.ofNat 64 v := by
    intro o v h8 ho hw
    have hw' : UsizeAt c.m0.dmem (reg c.m0 .r8 + BitVec.ofNat 64 o) v := by
      rw [hr8]
      exact hw
    refine ProverAsm.Bus.X64.Coarsen.load_usize hb3 (ProverAsm.Bus.X64.UsizeAt.of_eq hw' fun j hj => ?_)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hA.p.src_same hp hit harg hSc (by omega) (by omega)
  have h0 : UsizeAt c.m0.dmem (off c.a.win 0) c.a.w.toNat := by
    rw [show off c.a.win 0 = c.a.win from BitVec.add_zero _]
    exact hwin.1
  exact ⟨(win (by decide) h0).trans (ofNat_of_toNat rfl).symm, win (by decide) hwin.2.1, win (by decide) hwin.2.2.1,
    win (by decide) hwin.2.2.2.1, (src (by decide) (by decide) hu8).trans (ofNat_of_toNat rfl).symm,
    src (by decide) (by decide) hu16, src (by decide) (by decide) hu24⟩

end

end

#guard_axioms Call.passV
#guard_axioms Call.loads461

end ProverX64V3Clmul.Ntt.Transform
