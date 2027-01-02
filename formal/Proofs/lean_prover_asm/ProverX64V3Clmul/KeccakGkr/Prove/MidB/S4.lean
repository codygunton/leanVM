module

public import ProverX64V3Clmul.KeccakGkr.Prove.MidState
public import ProverX64V3Clmul.KeccakGkr.Prove.MidB.Alloc
public import ProverX64V3Clmul.KeccakGkr.Prove.Mu
public import ProverAsm.Heavy
import ProverAsm.Runtime.X64.CallRuleTac
public meta import ProverAsm.Heavy
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessProve
import Mathlib.Tactic.IntervalCases

/-!
# `Witness::prove`'s scratch, to the layer loop's head (x86-64)

From the first claim cloned (`c1765`, `P1765`) to the layer loop's head at step `0` (`c1992`,
`LoopH`): `Scratch::new`'s `24 / depth` (`c1780` to `c1781`, `div_step`), the table's
`__rust_alloc` (`c1817`), `24 / depth` again (`c1953` to `c1954`) and the pads'
`__rust_alloc_zeroed` (`c1965`), then the scratch's and the claim's words (`w1965`). A null block or
an overflowing size stops (directives `1808`, `2633`); the table's zero-size branch (`1943`) cannot
be taken, its size `8 (x + x / 2)` for `x = 4800 · 2 ^ (n_log + slot_log - 8)` being nonzero.

- `Core`: `PEnd` with the run's blocks `bl`, the clone's value, blocks and `mu`, as `P1765`;
  `Core.walkLeaf`, `Core.congr`, `Core.ofCall` carry it across a walk's leaf, an edge and a call;
- `allocT_step`: a call of an allocation (`Allocated`) from a leaf of a cut over `OutT`;
- `claimAt_mk`: the claim at code offset `1032` from its words, the copies and `mu`;
- `s1765`, `s1780`, `s1781`, `s1817`, `s1953`, `s1954`, `s1965`, and `s4_step` (`S4Stmt`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open ProverAsm.Contract.Prove.Cut (RefusedExit)
open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverAsm.Statement (SliceAt F192At NatAt VecEAt at')
open ProverX64V3Clmul.KeccakGkr.WitnessProve

namespace S4

/-! ## The states -/

@[expose] public section

variable [Host]

/-- The ghosts the facts name across the scratch's stretch. -/
def coreG : List Nat := [30, 31, 35, 36, 37, 38, 39, 43, 71, 73, 96, 97, 98]

/-- The table's block (ghosts `78` buffer, `77` capacity in words). -/
def tblBl (g : Nat → BitVec 64) : Region := (g 78, 8 * (g 77).toNat)

/-- The pads' block (ghost `80`), `38400 · 2 ^ slot_log` bytes (ghost `103`). -/
def pdsBl (g : Nat → BitVec 64) : Region := (g 80, 38400 * 2 ^ (g 103).toNat)

/-- The table's capacity in words, `Scratch::new`'s `rows · ROW + rows · ROW / 2` for
`rows = 2^(y_vars - SKIP)` (`ScratchSized`). -/
def tblCap (c : Call) : Nat :=
  2 ^ (ptLen c - 4) * 4800 + 2 ^ (ptLen c - 4) * 4800 / 2

/-- The run's new blocks after the table's allocation and after the pads'. -/
def bl1817 (c : Call) (g : Nat → BitVec 64) : List Region := tblBl g :: firstBl c g
def bl1965 (c : Call) (g : Nat → BitVec 64) : List Region := pdsBl g :: bl1817 c g

/-- **The clone held**, the run's new blocks `bl g` (the clone's among them): `PEnd`, the clone's
value in its ghosts, its two blocks holding the point and the weights, its `mu` at code `1104`. -/
structure Core (c : Call)
    (pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
      LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim)
    (bl : (Nat → BitVec 64) → List Region) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  pb : PEnd c pl bl g d
  val : Val c g
  ne71 : g 71 ≠ 0 ∧ (g 71).toNat % 8 = 0
  ne73 : g 73 ≠ 0 ∧ (g 73).toNat % 8 = 0
  ptCopy : SliceAt 24 8 (F192At (fun _ ↦ True)) d.dmem (g 71).toNat (pointM c)
  wCopy : SliceAt 24 8 (F192At (fun _ ↦ True)) d.dmem (g 73).toNat c.output.weights
  muCopy : SliceAt 24 8 (F192At (fun _ ↦ True)) d.dmem (fr c 1104) (firstM c).mu
  sub : ∀ b ∈ firstBl c g, b ∈ bl g

/-- Before the first division (`c1780`): AX `24` (ghost `99`), its quotient ghost `100`. -/
def P1780 (c : Call)
    (pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
      LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Core c pl (firstBl c) g d ∧ c.w.shape.depth ≤ 12 ∧ g 99 = 24#64 ∧
    g 100 = BitVec.ofNat 64 (24 / c.w.shape.depth)

/-- After it (`c1781`): AX the quotient (ghost `100`). -/
def P1781 (c : Call)
    (pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
      LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Core c pl (firstBl c) g d ∧ c.w.shape.depth ≤ 12 ∧ g 100 = BitVec.ofNat 64 (24 / c.w.shape.depth)

/-- **After the table's `__rust_alloc`** (`c1817`): its capacity (ghost `77`) positive, `tblCap`;
its block (`78`) null, or a new block of the run. -/
structure P1817 (c : Call)
    (pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
      LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim)
    (g : Nat → BitVec 64) (d : MachineData) : Prop where
  g77 : 0 < (g 77).toNat ∧ (g 77).toNat = tblCap c
  res : (g 78 = 0 ∧ Host.refuses ∧ Core c pl (firstBl c) g d) ∨ ((g 78 ≠ 0 ∧ (g 78).toNat % 8 = 0) ∧ Core c pl (bl1817 c) g d)

/-- The table allocated. -/
def PT (c : Call)
    (pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
      LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (0 < (g 77).toNat ∧ (g 77).toNat = tblCap c) ∧ (g 78 ≠ 0 ∧ (g 78).toNat % 8 = 0) ∧ Core c pl (bl1817 c) g d

/-- Before the second division (`c1953`): AX `24` (ghost `101`), its quotient ghost `102`. -/
def P1953 (c : Call)
    (pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
      LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PT c pl g d ∧ c.w.shape.depth ≤ 12 ∧ g 101 = 24#64 ∧
    g 102 = BitVec.ofNat 64 (24 / c.w.shape.depth)

/-- After it (`c1954`): AX the quotient (ghost `102`). -/
def P1954 (c : Call)
    (pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
      LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PT c pl g d ∧ c.w.shape.depth ≤ 12 ∧ g 102 = BitVec.ofNat 64 (24 / c.w.shape.depth)

/-- **After the pads' `__rust_alloc_zeroed`** (`c1965`): `slot_log` (ghost `103`) the segment's
variables (`segN`); the pads' block (`80`) null, or a new block of the run holding zeros. -/
structure P1965 (c : Call)
    (pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
      LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim)
    (g : Nat → BitVec 64) (d : MachineData) : Prop where
  g77 : 0 < (g 77).toNat ∧ (g 77).toNat = tblCap c
  ne78 : g 78 ≠ 0 ∧ (g 78).toNat % 8 = 0
  g103 : (g 103).toNat = segN c
  res : (g 80 = 0 ∧ Host.refuses ∧ Core c pl (bl1817 c) g d) ∨ (g 80 ≠ 0 ∧ Core c pl (bl1965 c) g d ∧
    ∀ i < 38400 * 2 ^ (g 103).toNat, d.dmem.get? (g 80 + BitVec.ofNat 64 i) = some 0)

end

/-! ## Values -/

public section

variable [Host]

/-- The test of a value against zero (`test %r, %r`). -/
theorem andSelf_cond {env : Env} {x : Sym} :
    (SBool.cmp .eq .W64 (.bin .and .W64 x x) (.lit 0)).eval env = decide (x.eval env = 0) := by
  rw [zero_cond (x := x) (a := (x.eval env).toNat)
    (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]) (x.eval env).isLt]
  simp only [decide_eq_decide]
  exact ⟨fun h ↦ BitVec.eq_of_toNat_eq h, fun h ↦ by rw [h]; rfl⟩

/-- The code's overflow test (`or` of two flags, directives `1796` to `1802`): the second flag
clear. -/
theorem or_flag {env : Env} {u v : Sym} {c1 c2 : SBool}
    (h : (SBool.cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 u (.ite c1 (.lit 1) (.lit 0)))
      (.bin .merge .W8 v (.ite c2 (.lit 1) (.lit 0)))) (.lit 0)).eval env = true) :
    c2.eval env = false := by
  cases h2 : c2.eval env
  · rfl
  · exfalso
    have hm : ∀ x y : BitVec 64, low .W8 (x.replaceLow (low .W8 y)) = low .W8 y := low8_merge
    simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, h2, ite_true, hm] at h
    cases h1 : c1.eval env <;>
      simp only [h1, Bool.false_eq_true, ite_false, ite_true] at h <;> revert h <;> decide

/-- `x >> 61 = 0` (the size's overflow test): `x` below `2 ^ 61`. -/
theorem shr61 {env : Env} {x : Sym}
    (h : (SBool.not (.cmp .eq .W64 (.bin .shr .W64 x (.lit 61)) (.lit 0))).eval env = false) :
    (x.eval env).toNat < 2 ^ 61 := by
  simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, Bool.not_eq_false',
    beq_iff_eq] at h
  have h1 := congrArg BitVec.toNat h
  have e : ((x.eval env).ushiftRight (shiftCount .W64 (BitVec.ofNat 64 61))).toNat =
      (x.eval env).toNat / 2 ^ 61 := by
    show ((x.eval env) >>> 61).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [e] at h1
  have h0 : (x.eval env).toNat / 2 ^ 61 = 0 := h1
  rcases Nat.div_eq_zero_iff.mp h0 with h' | h'
  · exact absurd h' (by norm_num)
  · exact h'

/-- `n_log + t` in 32 bits. -/
theorem tblT_eval {env : Env} {t : Sym} {n s : Nat} (h31 : env.vars 31 = BitVec.ofNat 64 n)
    (ht : t.eval env = BitVec.ofNat 64 s) (hns : n + s < 2 ^ 32) :
    (Sym.bin .add .W32 (.var 31) t).eval env = BitVec.ofNat 64 (n + s) := by
  have hn : n < 2 ^ 32 := by omega
  have hs : s < 2 ^ 32 := by omega
  have h64 : (2 : Nat) ^ 32 ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  apply BitVec.eq_of_toNat_eq
  simp only [Sym.eval, BinOp.apply, h31, ht, ext, low, Width.bits, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hn h64), Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hs h64), Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hns,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hns h64)]

/-- **The table's capacity is nonzero**: `x + x / 2` for `x = 4800 << (a - 8)`, `9 ≤ a ≤ 63`. -/
theorem tblR_ne {env : Env} {t : Sym} {a : Nat} (ht : t.eval env = BitVec.ofNat 64 a)
    (h9 : 9 ≤ a) (h63 : a ≤ 63) : (tblR t).eval env ≠ 0 := by
  simp only [tblR, tblX, Sym.eval, ht]
  interval_cases a <;> decide

/-- The table's bytes, `8` times its capacity, modulo `2 ^ 64`. -/
theorem tblB_toNat {env : Env} {t : Sym} :
    ((tblB t).eval env).toNat = ((tblR t).eval env).toNat * 8 % 2 ^ 64 := by
  show (BinOp.apply .mul .W64 ((tblR t).eval env) (BitVec.ofNat 64 8)).toNat = _
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat]

/-- **The table's size** below the overflow bound: `8` times its capacity, both positive. -/
theorem tbl_size {env : Env} {t : Sym} {a : Nat} (ht : t.eval env = BitVec.ofNat 64 a)
    (h9 : 9 ≤ a) (h63 : a ≤ 63) (hlt : ((tblR t).eval env).toNat < 2 ^ 61) :
    ((tblB t).eval env).toNat = 8 * ((tblR t).eval env).toNat ∧
      0 < ((tblR t).eval env).toNat := by
  have h8 : ((tblR t).eval env).toNat * 8 < 2 ^ 64 :=
    calc ((tblR t).eval env).toNat * 8 < 2 ^ 61 * 8 := Nat.mul_lt_mul_of_pos_right hlt (by norm_num)
      _ = 2 ^ 64 := by norm_num
  have hne := tblR_ne ht h9 h63
  refine ⟨by rw [tblB_toNat, Nat.mod_eq_of_lt h8, Nat.mul_comm], Nat.pos_of_ne_zero fun h0 ↦ ?_⟩
  exact hne (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))

/-- **The table's zero-size branch** (`1943`) is not taken: its size below the overflow bound is
nonzero. -/
theorem tbl_zero_false {env : Env} {t : Sym} {a : Nat} (ht : t.eval env = BitVec.ofNat 64 a)
    (h9 : 9 ≤ a) (h63 : a ≤ 63) (hlt : ((tblR t).eval env).toNat < 2 ^ 61)
    (hz : (SBool.cmp .eq .W64 (.bin .and .W64 (tblB t) (tblB t)) (.lit 0)).eval env = true) :
    False := by
  rw [andSelf_cond, decide_eq_true_eq] at hz
  obtain ⟨hB, hR⟩ := tbl_size ht h9 h63 hlt
  rw [hz] at hB
  simp at hB
  omega

/-- **The table's size does not overflow** for a shift of at most `55`, so the size test passes. -/
theorem size_false {env : Env} {t u v : Sym} {a : Nat} (ht : t.eval env = BitVec.ofNat 64 a) (h9 : 9 ≤ a) (h55 : a ≤ 55)
    (h : (SBool.cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 u (.ite (.and (.not (.cmp .ult .W64 (tblB t) (.lit 9223372036854775800)))
      (.not (.cmp .eq .W64 (tblB t) (.lit 9223372036854775800)))) (.lit 1) (.lit 0)))
      (.bin .merge .W8 v (.ite (.not (.cmp .eq .W64 (.bin .shr .W64 (tblR t) (.lit 61)) (.lit 0))) (.lit 1) (.lit 0)))) (.lit 0)).eval env = false) : False := by
  refine absurd ((or_flag_clear ?_ ?_).symm.trans h) (by decide)
  · refine gt_false (d := ((tblB t).eval env).toNat) (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]) ?_ (BitVec.isLt _) (by decide)
    simp only [tblB, tblR, tblX, Sym.eval, ht]
    interval_cases a <;> decide
  · simp only [tblR, tblX, SBool.eval, Sym.eval, ht]
    interval_cases a <;> decide

/-- `slot_log`, `64 - lzcnt(24 / depth - 1)`, for `depth ≤ 12`: `log2_ceil(24 / depth)`, at most
`5`. -/
theorem slotS_eval {env : Env} {j d : Nat} (hj : env.vars j = BitVec.ofNat 64 (24 / d))
    (hd : d ∣ 24) (h0 : 0 < d) (h12 : d ≤ 12) :
    LeanVM.log2Ceil (24 / d) ≤ 5 ∧
      (slotS j).eval env = BitVec.ofNat 64 (LeanVM.log2Ceil (24 / d)) := by
  simp only [slotS, Sym.eval, hj]
  interval_cases d <;> first
    | (exfalso; revert hd; decide)
    | exact ⟨by decide, by decide⟩

/-- **The table's capacity**, `x + x / 2` for `x = 4800 << (a - 8)`, `9 ≤ a ≤ 58`: no word
wraps around. -/
theorem tblR_toNat {env : Env} {t : Sym} {a : Nat} (ht : t.eval env = BitVec.ofNat 64 a)
    (h9 : 9 ≤ a) (h58 : a ≤ 58) :
    ((tblR t).eval env).toNat = 2 ^ (a - 8) * 4800 + 2 ^ (a - 8) * 4800 / 2 := by
  simp only [tblR, tblX, Sym.eval, ht]
  interval_cases a <;> decide

/-- A shift of `4800` or `38400` by at most `5`. -/
theorem shl_eval {env : Env} {x : Sym} {s m : Nat} (hx : x.eval env = BitVec.ofNat 64 s)
    (hs : s ≤ 5) (hm : m = 4800 ∨ m = 38400) :
    (Sym.bin .shl .W64 (.lit m) x).eval env = BitVec.ofNat 64 (m * 2 ^ s) := by
  simp only [Sym.eval, hx]
  rcases hm with rfl | rfl <;> interval_cases s <;> decide

/-- The point's length as the code forms it, `seg_len + (n_log - 4)`. -/
theorem ptLenS_eval {c : Call} {env : Env}
    (h37 : env.vars 37 = BitVec.ofNat 64 (segment c).length)
    (h31 : env.vars 31 = BitVec.ofNat 64 c.w.shape.nLog) (h4 : 4 ≤ c.w.shape.nLog) :
    ptLenS.eval env = BitVec.ofNat 64 (ptLen c) := by
  simp only [ptLenS, nl4, Sym.eval, BinOp.apply, low_W64, ext_W64, h37, h31]
  rw [BitVec.add_comm (BitVec.ofNat 64 c.w.shape.nLog), ofNat_sub4 h4, ← BitVec.ofNat_add, ptLen]
  congr 1
  omega

end

/-! ## Facts -/

public section

variable [Host] {c : Call}
  {pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
    LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim}

omit [Kraken.Labels] in
/-- The segment's variables, `log2_ceil(24 / depth)`. -/
theorem segN_eq : segN c = LeanVM.log2Ceil (24 / c.w.shape.depth) := rfl

omit [Host] in
theorem bl2058_congr {g g' : Nat → BitVec 64} (hk : ∀ i ∈ coreG, g' i = g i) :
    bl2058 g' = bl2058 g := by
  simp only [bl2058, bl2063, bl2066, hk 35 (by decide), hk 36 (by decide), hk 38 (by decide),
    hk 39 (by decide), hk 43 (by decide)]

omit [Host] in
theorem cloneBl_congr {g g' : Nat → BitVec 64} (hk : ∀ i ∈ coreG, g' i = g i) :
    firstBl c g' = firstBl c g := by
  simp only [firstBl, hk 71 (by decide), hk 73 (by decide)]

/-- `PEnd` with other ghosts and blocks, the same at `coreG`. -/
theorem PEnd.congr {bl bl' : (Nat → BitVec 64) → List Region} {g g' : Nat → BitVec 64}
    {d : MachineData} (h : PEnd c pl bl g d) (hk : ∀ i ∈ coreG, g' i = g i)
    (hbl : bl' g' = bl g) : PEnd c pl bl' g' d := by
  refine ⟨h.df, (hk 30 (by decide)).trans h.g30, (hk 31 (by decide)).trans h.g31,
    (hk 37 (by decide)).trans h.g37, ?_, by rw [hk 38 (by decide)]; exact h.point,
    ⟨h.pointLen.1, (hk 39 (by decide)).trans h.pointLen.2⟩, by rw [hk 43 (by decide)]; exact h.clone,
    h.weightsLen, h.mu⟩
  unfold MidRunT
  rw [hbl, bl2058_congr hk]
  exact h.run

/-- `PEnd` with another block function agreeing at `g`. -/
theorem PEnd.congrBl {bl bl' : (Nat → BitVec 64) → List Region} {g : Nat → BitVec 64}
    {d : MachineData} (h : PEnd c pl bl g d) (hb : bl' g = bl g) : PEnd c pl bl' g d :=
  { h with run := by rw [hb]; exact h.run }

/-- `Core` with other ghosts and blocks, the same at `coreG`. -/
theorem Core.congr {bl bl' : (Nat → BitVec 64) → List Region} {g g' : Nat → BitVec 64}
    {d : MachineData} (h : Core c pl bl g d) (hk : ∀ i ∈ coreG, g' i = g i)
    (hbl : bl' g' = bl g) : Core c pl bl' g' d := by
  obtain ⟨v1, v2, v3⟩ := h.val
  refine ⟨PEnd.congr h.pb hk hbl, ⟨by rw [hk 96 (by decide)]; exact v1, by rw [hk 97 (by decide)]; exact v2,
      by rw [hk 98 (by decide)]; exact v3⟩, by rw [hk 71 (by decide)]; exact h.ne71,
    by rw [hk 73 (by decide)]; exact h.ne73, by rw [hk 71 (by decide)]; exact h.ptCopy,
    by rw [hk 73 (by decide)]; exact h.wCopy, h.muCopy, ?_⟩
  rw [cloneBl_congr hk, hbl]
  exact h.sub

omit [Host] in
/-- The bytes of a slice of `F192`s at a block's address lie in the block. -/
theorem slice_inRange {b : Region} {n i : Nat} (hn : 24 * n ≤ b.2) (hi : i < 24 * n) :
    InRange b.1 b.2 (BitVec.ofNat 64 b.1.toNat + BitVec.ofNat 64 i) := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact inRange_of_lt _ (by omega)

/-- The bytes of `mu` at code offset `1560` lie in region `0`'s `[1576, 1960)`. -/
theorem mu_inRange (he : Entry c) {i : Nat} (hi : i < 24 * (firstM c).mu.length) :
    InRange (fa c 1576) 384 (BitVec.ofNat 64 (fr c 1560) + BitVec.ofNat 64 i) := by
  rw [show (firstM c).mu.length = 16 from muM_length he] at hi
  rw [fr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact inRange_of_lt _ hi

/-- The bytes of the clone's `mu` at code offset `1104` lie in region `0`'s `[1120, 1504)`. -/
theorem muC_inRange (he : Entry c) {i : Nat} (hi : i < 24 * (firstM c).mu.length) :
    InRange (fa c 1120) 384 (BitVec.ofNat 64 (fr c 1104) + BitVec.ofNat 64 i) := by
  rw [show (firstM c).mu.length = 16 from muM_length he] at hi
  rw [fr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact inRange_of_lt _ hi

/-- The point's block among the drops' blocks. -/
theorem pt_mem (he : Entry c) {g : Nat → BitVec 64} (h39 : g 39 = BitVec.ofNat 64 (ptLen c)) :
    (g 38, 24 * ptLen c) ∈ bl2058 g := by
  have hb := ptLen_bounds he
  have ht : (g 39).toNat = ptLen c := by rw [h39, toNat_ofNat_lt (by omega)]
  have hne : g 39 ≠ 0 := fun h0 ↦ by rw [h0] at ht; simp at ht; omega
  rw [bl2058, vecBl_ne hne, ht]
  exact List.mem_append_left _ (List.mem_singleton_self _)

omit [Host] in
/-- The weights' clone's block among the drops' blocks. -/
theorem clone_mem {g : Nat → BitVec 64} : (g 43, 38400) ∈ bl2058 g := by
  rw [bl2058, bl2063]
  exact List.mem_append_right _ List.mem_cons_self

omit [Host] in
theorem pt71_mem {g : Nat → BitVec 64} : (g 71, 24 * ptLen c) ∈ firstBl c g :=
  List.mem_cons_of_mem _ List.mem_cons_self

omit [Host] in
theorem w73_mem {g : Nat → BitVec 64} : (g 73, 38400) ∈ firstBl c g := List.mem_cons_self

/-- **`Core` across a walk's leaf** whose writes lie in region `0` below `1120` and off `open`'s
moved arguments (`[360, 432)`, `[512, 536)`). -/
theorem Core.walkLeaf (he : Entry c) {bl : (Nat → BitVec 64) → List Region}
    {g : Nat → BitVec 64} {d d1 : MachineData} {env : Env}
    (hb0 : env.regions[0]? = some (c.base, 2016)) (h : Core c pl bl g d)
    {lim : List (Nat × Nat × Nat)}
    (hlim : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 1120 ∧ (q.2.2 ≤ 360 ∨ 432 ≤ q.2.1) ∧
      (q.2.2 ≤ 512 ∨ 536 ≤ q.2.1))
    (hk : Kept d.dmem d1.dmem) (hs : SameOutside d.dmem d1.dmem (InLim env lim))
    (hdf : d1.df = d.df) : Core c pl bl g d1 := by
  have hlim0 : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 2016 := fun q hq ↦
    ⟨(hlim q hq).1, by have := (hlim q hq).2.1; omega⟩
  have hfr : ∀ {o n : Nat}, o + n ≤ 2016 → (∀ q ∈ lim, q.2.2 ≤ o ∨ o + n ≤ q.2.1) → ∀ p,
      InRange (fa c o) n p → d1.dmem.get? p = d.dmem.get? p := fun hon hq p hp ↦
    hs p fun hl ↦ inLim_off he hb0 hon (fun q hq' ↦ ⟨(hlim q hq').1, hq q hq'⟩) hp hl
  obtain ⟨a, lines, pv, σc, sp, pf, haeq, haai, hrun, hpos, hdisj, hmv, hwh⟩ := h.pb.run
  have hbl : ∀ p, InRegions (bl g ++ (a.taken ++ bl2058 g)) p →
      d1.dmem.get? p = d.dmem.get? p :=
    fun p ⟨b, hb, hin⟩ ↦ hs p fun hl ↦
      he.prov_off ((hrun.blocks b hb).2 p hin) (inLim_stack he hb0 hlim0 hl)
  have hB : ∀ {b : Region}, b ∈ bl g ++ (a.taken ++ bl2058 g) → ∀ {n i : Nat}, 24 * n ≤ b.2 →
      i < 24 * n → d1.dmem.get? (BitVec.ofNat 64 b.1.toNat + BitVec.ofNat 64 i) =
        d.dmem.get? (BitVec.ofNat 64 b.1.toNat + BitVec.ofNat 64 i) :=
    fun {_} hb {_ _} hn hi ↦ hbl _ ⟨_, hb, slice_inRange hn hi⟩
  have h360 := hfr (o := 360) (n := 72) (by norm_num) fun q hq ↦ by have := hlim q hq; omega
  have h512 := hfr (o := 512) (n := 24) (by norm_num) fun q hq ↦ by have := hlim q hq; omega
  have h1120 := hfr (o := 1120) (n := 384) (by norm_num) fun q hq ↦ by have := hlim q hq; omega
  have h1576 := hfr (o := 1576) (n := 384) (by norm_num) fun q hq ↦ by have := hlim q hq; omega
  have hR : ∀ {b : Region}, b ∈ bl2058 g → b ∈ bl g ++ (a.taken ++ bl2058 g) := fun hb ↦
    List.mem_append_right _ (List.mem_append_right _ hb)
  have hC : ∀ {b : Region}, b ∈ firstBl c g → b ∈ bl g ++ (a.taken ++ bl2058 g) := fun hb ↦
    List.mem_append_left _ (h.sub _ hb)
  refine ⟨⟨hdf.trans h.pb.df, h.pb.g30, h.pb.g31, h.pb.g37,
      ⟨a, lines, pv, σc, sp, pf, haeq, haai,
        hrun.stackWrite he hk hs fun p hp ↦ inLim_stack he hb0 hlim0 hp, hpos, hdisj,
        movedAt_held (F := fun p ↦ InRange (fa c 512) 24 p ∨ InRange (fa c 360) 72 p)
          (bl := bl g ++ (a.taken ++ bl2058 g)) hmv (fun p hp ↦ .inl hp) (fun p hp ↦ .inr hp)
          (fun b hb ↦ List.mem_append_right _ (List.mem_append_left _ hb)) fun p hp ↦ ?_, hwh⟩,
      sliceE_agree h.pb.point fun i hi ↦ hB (hR (pt_mem he h.pb.pointLen.2))
        (by rw [h.pb.pointLen.1]) hi,
      h.pb.pointLen,
      sliceE_agree h.pb.clone fun i hi ↦ hB (hR clone_mem) (by rw [h.pb.weightsLen]) hi,
      h.pb.weightsLen, sliceE_agree h.pb.mu fun i hi ↦ h1576 _ (mu_inRange he hi)⟩,
    h.val, h.ne71, h.ne73,
    sliceE_agree h.ptCopy fun i hi ↦ hB (hC pt71_mem) (by rw [pointM_length he]) hi,
    sliceE_agree h.wCopy fun i hi ↦ hB (hC w73_mem) (by rw [h.pb.weightsLen]) hi,
    sliceE_agree h.muCopy fun i hi ↦ h1120 _ (muC_inRange he hi), h.sub⟩
  rcases hp with (hp | hp) | hp
  · exact h512 p hp
  · exact h360 p hp
  · exact hbl p hp

/-- **`Core` after a call** that kept the frame's pieces and the blocks `bl0 g`, with `PEnd` there. -/
theorem Core.ofCall (he : Entry c) {bl0 bl' : (Nat → BitVec 64) → List Region}
    {g g' : Nat → BitVec 64} {d0 d : MachineData} (h : Core c pl bl0 g d0)
    (hpb : PEnd c pl bl' g' d) (hk : ∀ i ∈ coreG, g' i = g i)
    (hsub : ∀ b ∈ firstBl c g', b ∈ bl' g')
    (hag : ∀ p, FrameP c p ∨ InRegions (bl0 g) p → d.dmem.get? p = d0.dmem.get? p) :
    Core c pl bl' g' d := by
  obtain ⟨v1, v2, v3⟩ := h.val
  refine ⟨hpb, ⟨by rw [hk 96 (by decide)]; exact v1, by rw [hk 97 (by decide)]; exact v2,
      by rw [hk 98 (by decide)]; exact v3⟩, by rw [hk 71 (by decide)]; exact h.ne71,
    by rw [hk 73 (by decide)]; exact h.ne73, ?_, ?_,
    sliceE_agree h.muCopy fun i hi ↦
      hag _ (.inl (frameP_of (by norm_num) (by norm_num) (muC_inRange he hi))), hsub⟩
  · rw [hk 71 (by decide)]
    exact sliceE_agree h.ptCopy fun i hi ↦ hag _ (.inr ⟨_, h.sub _ pt71_mem,
      slice_inRange (b := (g 71, 24 * ptLen c)) (by rw [pointM_length he]) hi⟩)
  · rw [hk 73 (by decide)]
    exact sliceE_agree h.wCopy fun i hi ↦ hag _ (.inr ⟨_, h.sub _ w73_mem,
      slice_inRange (b := (g 73, 38400)) (by rw [h.pb.weightsLen]) hi⟩)

/-- `P1765` is `Core` with the clone's blocks. -/
theorem Core.of1765 {g : Nat → BitVec 64} {d : MachineData} (h : P1765 c pl g d) :
    Core c pl (firstBl c) g d :=
  ⟨h.pb, h.val, h.ne71, h.ne73, h.ptCopy, h.wCopy, h.muCopy, fun _ hb ↦ hb⟩

end

/-! ## The claim at code offset `1032` -/

public section

variable [Host] {c : Call}

omit [Kraken.Labels] in
/-- A slice whose bytes satisfy `R`. -/
theorem slice_R {R : BitVec 64 → Prop} {d : DataMem} {ptr : Nat} {xs : List LeanVM.Parameters.E}
    (h : SliceAt 24 8 (F192At (fun _ ↦ True)) d ptr xs)
    (hR : ∀ j < 24 * xs.length, R (BitVec.ofNat 64 ptr + BitVec.ofNat 64 j)) :
    SliceAt 24 8 (F192At R) d ptr xs := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun i hi ↦ f192At_on (h.2.2.2 i hi) fun j hj ↦ ⟨?_, rfl⟩⟩
  have := hR (24 * i + j) (by have := Nat.mul_le_mul_left 24 (Nat.succ_le_of_lt hi); omega)
  rwa [BitVec.ofNat_add ptr, BitVec.add_assoc, ← BitVec.ofNat_add]

omit [Kraken.Labels] in
/-- A word in the claim's 456 bytes as the claim's number. -/
theorem nat_of_word {pb wb : BitVec 64 × Nat} {d : DataMem} {o v : Nat}
    (h : WordAt d (fa c o) 8 v) (ho : 1048 ≤ o) (ho' : o + 8 ≤ 1504) :
    NatAt (ClaimR (fa c 1048) pb wb) d (fa c o) 8 v := by
  have hv : v < 256 ^ 8 := by
    rw [← h.2]; exact Nat.lt_of_lt_of_le (ProverAsm.Runtime.LibcWitness.wordOf_lt _ _) (by norm_num)
  refine natAt_on (natAt_of_wordAt h hv) fun i hi ↦ ⟨.inl ?_, rfl⟩
  show InRange (fa c 1048) 456 (fa c o + BitVec.ofNat 64 i)
  rw [add_add_ofNat, show o + i = 1048 + (o - 1048 + i) by omega, ← add_add_ofNat]
  exact inRange_of_lt _ (by omega)

/-- **The claim at code offset `1032`** (frame byte `1048`) from its words, the point's and the
weights' copies and `mu`: `claim0M`. -/
theorem claimAt_mk (he : Entry c) {d : DataMem} {p71 p73 : BitVec 64}
    (w0 : WordAt d (fa c 1048) 8 (ptLen c)) (w1 : WordAt d (fa c 1056) 8 p71.toNat)
    (w2 : WordAt d (fa c 1064) 8 (ptLen c)) (w3 : WordAt d (fa c 1072) 8 1600)
    (w4 : WordAt d (fa c 1080) 8 p73.toNat) (w5 : WordAt d (fa c 1088) 8 1600)
    (v0 : WordAt d (fa c 1096) 8 (claim0M c).value.c0.lane.toNat)
    (v1 : WordAt d (fa c 1104) 8 (claim0M c).value.c1.lane.toNat)
    (v2 : WordAt d (fa c 1112) 8 (claim0M c).value.c2.lane.toNat)
    (hpt : SliceAt 24 8 (F192At (fun _ ↦ True)) d p71.toNat (pointM c))
    (hwt : SliceAt 24 8 (F192At (fun _ ↦ True)) d p73.toNat c.output.weights)
    (hmu : SliceAt 24 8 (F192At (fun _ ↦ True)) d (fr c 1104) (firstM c).mu)
    (hwl : c.output.weights.length = 1600) :
    ClaimAt (ClaimR (fa c 1048) (p71, ptLen c) (p73, 1600)) d (fa c 1048) (p71, ptLen c)
      (p73, 1600) (claim0M c) := by
  have hL := ptLen_bounds he
  have hpl : (claim0M c).point.length = ptLen c := pointM_length he
  have hmuL : (claim0M c).mu.length = 16 := muM_length he
  have hwl : (claim0M c).weights.length = 1600 := hwl
  have hpt : SliceAt 24 8 (F192At (fun _ ↦ True)) d p71.toNat (claim0M c).point := hpt
  have hwt : SliceAt 24 8 (F192At (fun _ ↦ True)) d p73.toNat (claim0M c).weights := hwt
  have hmu : SliceAt 24 8 (F192At (fun _ ↦ True)) d (fr c 1104) (claim0M c).mu := hmu
  have ha : ∀ o, at' (fa c 1048) o = fa c (1048 + o) := fun o ↦ add_add_ofNat _ _ _
  refine ⟨⟨ptLen c, p71.toNat, nat_of_word w0 (by norm_num) (by norm_num),
      by simp only [add_add_ofNat, Nat.reduceAdd]; exact nat_of_word w1 (by norm_num) (by norm_num),
      by simp only [add_add_ofNat, Nat.reduceAdd]; rw [hpl]
         exact nat_of_word w2 (by norm_num) (by norm_num),
      by rw [hpl], by omega, slice_R hpt fun j hj ↦ .inr (vecBlock_claim ?_)⟩,
    w0, by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat]; exact w1,
    ⟨1600, p73.toNat,
      by simp only [add_add_ofNat, Nat.reduceAdd]; exact nat_of_word w3 (by norm_num) (by norm_num),
      by simp only [add_add_ofNat, Nat.reduceAdd]; exact nat_of_word w4 (by norm_num) (by norm_num),
      by simp only [add_add_ofNat, Nat.reduceAdd]; rw [hwl]
         exact nat_of_word w5 (by norm_num) (by norm_num),
      by rw [hwl], by norm_num, slice_R hwt fun j hj ↦ .inr (vecBlock_claim' ?_)⟩,
    by simp only [add_add_ofNat, Nat.reduceAdd]; exact w3,
    by simp only [add_add_ofNat, Nat.reduceAdd]; exact w4,
    ⟨by simp only [add_add_ofNat, Nat.reduceAdd]; exact nat_of_word v0 (by norm_num) (by norm_num),
      by simp only [add_add_ofNat, Nat.reduceAdd]; exact nat_of_word v1 (by norm_num) (by norm_num),
      by simp only [add_add_ofNat, Nat.reduceAdd]; exact nat_of_word v2 (by norm_num) (by norm_num)⟩,
    hmuL, ?_⟩
  · rw [hpl] at hj
    exact slice_inRange (b := (p71, 24 * ptLen c)) (Nat.le_refl _) hj
  · rw [hwl] at hj
    exact slice_inRange (b := (p73, 24 * 1600)) (Nat.le_refl _) hj
  · have hfr : (at' (fa c 1048) 72).toNat = fr c 1104 := by rw [ha]; rfl
    rw [hfr]
    refine slice_R hmu fun j hj ↦ .inl ?_
    rw [hmuL] at hj
    rw [ofNat_fr, add_add_ofNat, show 1104 + 16 + j = 1048 + (72 + j) by omega,
      ← add_add_ofNat]
    exact inRange_of_lt _ (by omega)

end

/-! ## The steps' tools -/

public section

variable [Host] {k : Nat} {c : Call}
  {pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
    LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim}

omit [Host] in
theorem dropCut_1765 : DropCut c1765 := ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩
omit [Host] in
theorem dropCut_1780 : DropCut c1780 := ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩
omit [Host] in
theorem dropCut_1781 : DropCut c1781 := ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩
omit [Host] in
theorem dropCut_1817 : DropCut c1817 := ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩
omit [Host] in
theorem dropCut_1953 : DropCut c1953 := ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩
omit [Host] in
theorem dropCut_1954 : DropCut c1954 := ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩
omit [Host] in
theorem dropCut_1965 : DropCut c1965 := ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩
omit [Host] in
theorem dropCut_1992 : DropCut c1992 := dropCut_tbase _ _ _ _

/-- **A leaf at a drops cut** of a walk from a drops cut over `OutT`, its writes in the frame. -/
theorem edgeT (he : Entry c) {A B : Cut2} (hBc : DropCut B)
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st1 : MachineState} (hA : At2 k c.m0 2008 (OutT c) NoH A P g st (rtRel (RelC c))) {S : SState}
    (hm : Match (A.envAt k g st.data) S st1.data) (hpc : st1.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} (hok : edgeOkF 18 σ A B 8 S lim0 = true)
    (hcv : (A.dirty ++ lim0).all (covered σ [] A B) = true) (h17 : ∀ q ∈ σ, q.1 ≠ 17)
    (hP : P' (gOf σ (A.envAt k g st.data)) st1.data) :
    At2 k c.m0 2008 (OutT c) NoH B P' (gOf σ (A.envAt k g st.data)) st1 (rtRel (RelC c)) := by
  refine At2.nextF (H' := NoH) hA hm hpc hok
    (fresh2_none (by rw [hBc.entry.rs]; exact Nat.le_refl _))
    (fun q hq ↦ by rw [hBc.aliases] at hq; cases hq) (fun q hq ↦ ?_)
    (covered_cov (fun _ _ ↦ rfl) hcv fun a h ↦ h) hP
  rw [hBc.bounds, List.mem_singleton] at hq
  subst hq
  exact align0 he (drop_region0 hBc ((gOf_keep h17).trans hA.fixed.base_eq) st1.data)

/-- **A cut's word in the frame across a walk** whose writes, in region `0`, miss it. -/
theorem cutWordT (he : Entry c) {A : Cut2} (hAc : DropCut A) {O : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 2008 O H A P g st (rtRel (RelC c))) {S : SState}
    {d1 : MachineData} (hm : Match (A.envAt k g st.data) S d1) {l : List (Nat × Nat × Nat)}
    (hw : writesWithin S l = true) {w : Write} (hwA : w ∈ A.words) (hr : w.r = 0) (hn : w.n = 8)
    (hb : w.off + 8 ≤ 2016) (hl : ∀ q ∈ l, q.1 = 0 ∧ (w.off + 8 ≤ q.2.1 ∨ q.2.2 ≤ w.off)) :
    WordAt d1.dmem (fa c w.off) 8 (w.v.eval (A.envAt k g st.data)).toNat := by
  have hb0 := drop_region0 (k := k) hAc hA.fixed.base_eq st.data
  refine ProverAsm.Runtime.LibcWitness.wordAt_of_byteOf fun i hi ↦ ?_
  simp only [List.length_map, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_range]
  rw [add_add_ofNat, (hm.sameOutside_within hA.wf hw) _ (not_inLim_frame he hb0 (by omega)
    fun q hq ↦ ⟨(hl q hq).1, (hl q hq).2.imp (fun h ↦ by omega) fun h ↦ by omega⟩)]
  have := hA.m.known w hwA i (by rw [hn]; exact hi)
  rw [hr, Env.base_eq hb0] at this
  exact this

/-- **A call of an allocation** (`Allocated`, of `n > 0` bytes) from a leaf `st1` of a drops cut
`A` over `OutT`, with `PEnd` at the leaf: at `B`, the result in ghost `j`, null and `PEnd` as before,
or a new block of the run in front of the blocks; the frame's pieces and the blocks `bl g`
kept; the callee's further fact `Z` on the memory after it (`__rust_alloc_zeroed`'s zeros). -/
theorem allocT_step (he : Entry c) (hal : AllocStmt) (hnull : AllocNullStmt) {A B : Cut2}
    (hAc : DropCut A) (hBc : DropCut B) {PA PB' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState} (hA : At2 k c.m0 2008 (OutT c) NoH A PA g st (rtRel (RelC c)))
    {S : SState} (hm : Match (A.envAt k g st.data) S st1.data) {l : Label}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i))
    (hrsp : S.reg .rsp = some (.ptr 0 8)) {bl : (Nat → BitVec 64) → List Region}
    (hP : PEnd c pl bl g st1.data) {Pc : RtState → MachineData → Prop}
    {Qc : RtState → MachineData → MachineData → Prop}
    (hspec : ∀ σ, Spec (Kraken.Labels.label! l) (Pc σ) (Qc σ))
    (hPc : ∀ σ, RtPre c.rt c.S σ st1.data → Pc σ st1.data) {n : Nat} {al : BitVec 64 → Prop}
    {Z : MachineData → Prop}
    (hQc : ∀ σ d', Qc σ st1.data d' →
      (∃ σ', Allocated c.rt c.S σ σ' st1.data d' (reg d' .rax) n al) ∧ d'.df = false ∧ Z d')
    (hn : 0 < n) {σ' : List (Nat × Sym)} {j : Nat}
    (hok : callOk2 σ' [(.rax, j)] [] A B 8 S lim0 [cstk] [] = true)
    (hcv : (A.dirty ++ lim0 ++ [cstk]).all (covered σ' (exOf [(.rax, j)] []) A B) = true)
    (hkeep : ∀ i ∈ 17 :: coreG, i ≠ j ∧ ∀ q ∈ σ', q.1 ≠ i)
    (hPB : ∀ d : MachineData, d.df = false → Z d →
      (∀ p, FrameP c p ∨ InRegions (bl g) p → d.dmem.get? p = st1.data.dmem.get? p) →
      ((gC σ' [(.rax, j)] [] (A.envAt k g st.data) d j = 0 ∧
          PEnd c pl (fun _ ↦ bl g) (gC σ' [(.rax, j)] [] (A.envAt k g st.data) d) d) ∨
        (gC σ' [(.rax, j)] [] (A.envAt k g st.data) d j ≠ 0 ∧
          al (gC σ' [(.rax, j)] [] (A.envAt k g st.data) d j) ∧
          PEnd c pl (fun _ ↦ (gC σ' [(.rax, j)] [] (A.envAt k g st.data) d j, n) :: bl g)
            (gC σ' [(.rax, j)] [] (A.envAt k g st.data) d) d)) →
      PB' (gC σ' [(.rax, j)] [] (A.envAt k g st.data) d) d) :
    Eventually (step1 Host.exe) (fun st2 ↦ ∃ g', At2 k c.m0 2008 (OutT c) NoH B PB' g' st2 (rtRel (RelC c)))
      st1 := by
  let env := A.envAt k g st.data
  have hk01 := hA.kept.trans (hm.kept_ro hA.wf)
  have hr1 := drop_rsp hAc hA hm hrsp
  obtain ⟨a, lines, pv, σc, sp, pf, haeq, haai, hrun1, hpos, hdisj, hmv, hwh⟩ := hP.run
  have hpre := hrun1.rtPre he hr1
  refine (At2.call hA hm hpc (hspec σc) (hPc σc hpre) rfl (σ := σ') (res := [(.rax, j)])
    (resM := []) (p := 8) (lim := lim0) (clim := [cstk]) (cp := []) (Rc := RcOfT c env) hok
    fun st2 hq ↦ ?_).mono fun _ h ↦ ⟨_, h⟩
  obtain ⟨⟨σ2, hpost, hres⟩, hdf2, hZ⟩ := hQc σc _ hq
  set g' := gC σ' [(.rax, j)] [] env st2.data with hg'
  have hg : ∀ i ∈ 17 :: coreG, g' i = g i := fun i hi ↦
    gC_keep (hkeep i hi).2 (fun q hq ↦ by
      rw [List.mem_singleton] at hq; subst hq; exact Ne.symm (hkeep i hi).1) fun q hq ↦ by cases hq
  have hgc : ∀ i ∈ coreG, g' i = g i := fun i hi ↦ hg i (List.mem_cons_of_mem _ hi)
  have hgj : g' j = reg st2.data .rax := by simp [hg', gC]
  set L := bl g ++ (a.taken ++ bl2058 g)
  -- What the call keeps: the frame's pieces and the run's blocks.
  have hag : ∀ p, FrameP c p ∨ InRegions L p → st2.data.dmem.get? p = st1.data.dmem.get? p :=
    fun p hp ↦ hrun1.callKeep he hr1 (G := fun _ ↦ False) hpost.2.2.2.1 hp id
  have h58 : bl2058 g' = bl2058 g := bl2058_congr hgc
  have hmid : ∀ {L' : List Region},
      RunT c lines (L' ++ (a.taken ++ bl2058 g)) sp pf pv σ2 st2.data →
      (∀ b ∈ L' ++ (a.taken ++ bl2058 g), 0 < b.2) →
      (L' ++ (a.taken ++ bl2058 g)).Pairwise (fun x y ↦ Apart x.1 x.2 y.1 y.2) →
      PEnd c pl (fun _ ↦ L') g' st2.data := fun hr hp hd ↦ by
    have hblk : ∀ b ∈ bl2058 g, ∀ p, InRange b.1 b.2 p →
        st2.data.dmem.get? p = st1.data.dmem.get? p := fun b hb p hin ↦
      hag p (.inr ⟨b, List.mem_append_right _ (List.mem_append_right _ hb), hin⟩)
    refine ⟨hdf2, (hgc 30 (by decide)).trans hP.g30, (hgc 31 (by decide)).trans hP.g31,
      (hgc 37 (by decide)).trans hP.g37,
      ⟨a, lines, pv, σ2, sp, pf, haeq, haai, by rw [h58]; exact hr, by rw [h58]; exact hp,
        by rw [h58]; exact hd,
        movedAt_held (F := fun p ↦ InRange (fa c 512) 24 p ∨ InRange (fa c 360) 72 p) hmv
          (fun p hp ↦ .inl hp) (fun p hp ↦ .inr hp) (fun b hb ↦ hb) fun p hp ↦ ?_, hwh⟩,
      ?_, ⟨hP.pointLen.1, (hgc 39 (by decide)).trans hP.pointLen.2⟩, ?_, hP.weightsLen,
      sliceE_agree hP.mu fun i hi ↦
        hag _ (.inl (frameP_of (by norm_num) (by norm_num) (mu_inRange he hi)))⟩
    · rcases hp with (hp | hp) | ⟨b, hb, hin⟩
      · exact hag p (.inl (frameP_of (by norm_num) (by norm_num) hp))
      · exact hag p (.inl (frameP_of (by norm_num) (by norm_num) hp))
      · exact hag p (.inr ⟨b, List.mem_append_right _ (List.mem_append_left _ hb), hin⟩)
    · rw [hgc 38 (by decide)]
      exact sliceE_agree hP.point fun i hi ↦ hblk _ (pt_mem he hP.pointLen.2) _
        (slice_inRange (b := (g 38, 24 * ptLen c)) (by rw [hP.pointLen.1]) hi)
    · rw [hgc 43 (by decide)]
      exact sliceE_agree hP.clone fun i hi ↦ hblk _ clone_mem _
        (slice_inRange (b := (g 43, 38400)) (by rw [hP.weightsLen]) hi)
  refine ⟨callEffT he hA hAc.born hAc.entry hrun1 hr1 (List.mem_singleton_self _)
      (Wx := fun _ ↦ False) (fun _ h ↦ h.elim) hpost.1.2 hpost.2.2.2.1 hpost.1.1 _ _,
    fun q hq ↦ (by cases hq), fresh2_none (by rw [hBc.entry.rs]; exact Nat.le_refl _),
    fun q hq ↦ (by rw [hBc.aliases] at hq; cases hq), fun q hq ↦ ?_,
    fun a h ↦ (covered_cov (gC_gok σ' [(.rax, j)] [] env st2.data) hcv (H' := NoH _)
      (fun a h ↦ h) a h).elim .inl fun h ↦ .inr (.inl h),
    hPB st2.data hdf2 hZ (fun p hp ↦ hp.elim (fun h ↦ hag p (.inl h))
      fun ⟨b, hb, hin⟩ ↦ hag p (.inr ⟨b, List.mem_append_left _ hb, hin⟩)) ?_⟩
  · rw [hBc.bounds, List.mem_singleton] at hq
    subst hq
    exact align0 he (drop_region0 hBc ((hg 17 List.mem_cons_self).trans hA.fixed.base_eq)
      st2.data)
  · rw [show gC σ' [(.rax, j)] [] (A.envAt k g st.data) st2.data j = reg st2.data .rax by
      simp [gC]]
    rcases hres with ⟨h0, hl⟩ | ⟨hne, hh, hal', hl⟩
    · exact .inl ⟨h0, hmid (hnull he hrun1 hr1 hpost hl) hpos hdisj⟩
    · refine .inr ⟨hne, hal', hmid (hal he hrun1 hr1 hpost hh hl) (fun b hb ↦ ?_)
        (hrun1.pairwise_new hh hn hpos hdisj)⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hn
      · exact hpos b hb

end

/-! ## The divisions' checks -/

public section

theorem code_1780 : WitnessProve.code[1780]? = some (divbDir .rdx) := by decide +kernel
theorem code_1953 : WitnessProve.code[1953]? = some (divbDir .rdx) := by decide +kernel

theorem e1781 [Kraken.Labels] : edgeOkF 18 [] c1780 c1781 8 (afterDivb c1780.S 100) [] = true := by
  decide +kernel
theorem e1781_cov [Kraken.Labels] : (c1780.dirty ++ []).all (covered [] [] c1780 c1781) = true := by
  decide +kernel
theorem e1954 [Kraken.Labels] : edgeOkF 18 [] c1953 c1954 8 (afterDivb c1953.S 102) [] = true := by
  decide +kernel
theorem e1954_cov [Kraken.Labels] : (c1953.dirty ++ []).all (covered [] [] c1953 c1954) = true := by
  decide +kernel

end

/-! ## The steps -/

public section

variable [Host] {k : Nat} {c : Call}
  {pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
    LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim}

/-- A ghost an edge keeps, among `coreG`. -/
theorem gOf_core {σ : List (Nat × Sym)} (hσ : ∀ q ∈ σ, q.1 ∉ 17 :: coreG) {env : Env} :
    ∀ i ∈ 17 :: coreG, gOf σ env i = env.vars i := fun _ hi ↦
  gOf_keep fun q hq h ↦ hσ q hq (h ▸ hi)

/-- The segment's variables for `depth > 12` (so `depth = 24`): none. -/
theorem segN_of_gt (he : Entry c) (h : ¬ c.w.shape.depth ≤ 12) : segN c = 0 := by
  obtain ⟨hd0, hd24, hdvd⟩ := depth_facts he
  rw [segN_eq]
  generalize c.w.shape.depth = d at hd0 hd24 hdvd h
  interval_cases d <;> first | (exfalso; revert hdvd; decide) | omega | decide

/-- **The table's shift `n_log + slot_log` is at most `58`**: the committed block's
`2^(n_log + log2_ceil(25 · segments))` elements are its length, a 64-bit word (R8), and
`log2_ceil(25 · segments) = slot_log + 5`. -/
theorem shift_le58 (he : Entry c) : c.w.shape.nLog + segN c ≤ 58 := by
  obtain ⟨hd0, hd24, hdvd⟩ := depth_facts he
  have hlt : 2 ^ (c.w.shape.nLog + LeanVM.log2Ceil (25 * (24 / c.w.shape.depth))) < 2 ^ 64 := by
    rw [← he.block, ← he.committed.1]
    exact BitVec.isLt _
  have h5 : LeanVM.log2Ceil (25 * (24 / c.w.shape.depth)) = segN c + 5 := by
    rw [segN_eq]
    generalize c.w.shape.depth = d at hd0 hd24 hdvd
    interval_cases d <;> first | (exfalso; revert hdvd; decide) | decide
  have h64 : c.w.shape.nLog + LeanVM.log2Ceil (25 * (24 / c.w.shape.depth)) < 64 := by
    by_contra hc
    exact absurd hlt (not_lt.2 (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hc)))
  omega

/-- **The shift is at most `55`**: the block's `8`-byte elements are in memory, past address `0`. -/
theorem shift_le55 (he : Entry c) : c.w.shape.nLog + segN c ≤ 55 := by
  obtain ⟨hd0, hd24, hdvd⟩ := depth_facts he
  have h5 : LeanVM.log2Ceil (25 * (24 / c.w.shape.depth)) = segN c + 5 := by
    rw [segN_eq]
    generalize c.w.shape.depth = d at hd0 hd24 hdvd
    interval_cases d <;> first | (exfalso; revert hdvd; decide) | decide
  have h1 := he.committed.2.1
  have h2 := he.committed.2.2.2.1
  rw [Array.length_toList, he.block, h5] at h2
  by_contra hc
  have h3 := Nat.pow_le_pow_right (n := 2) (by decide) (show 61 ≤ c.w.shape.nLog + (segN c + 5) by omega)
  omega

/-- `depth > 12` from a leaf's condition list holding `depth ≤ 12`'s test false. -/
theorem not_le12 {env : Env} (hle : (SBool.or (.cmp .ult .W64 (.var 30) (.lit 12))
      (.cmp .eq .W64 (.var 30) (.lit 12))).eval env = decide (c.w.shape.depth ≤ 12))
    (h : (SBool.or (.cmp .ult .W64 (.var 30) (.lit 12))
      (.cmp .eq .W64 (.var 30) (.lit 12))).eval env = false) : ¬ c.w.shape.depth ≤ 12 := by
  rw [hle] at h
  simpa using h

/-- The table's call from a leaf of `w1765` or `w1781` (`t` the shift), to `c1817`. -/
theorem table_call (he : Entry c) (hra : RustAllocSpec c.rt c.S) (hal : AllocStmt)
    (hnull : AllocNullStmt) {A : Cut2} (hAc : DropCut A) {PA : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState} (hA : At2 k c.m0 2008 (OutT c) NoH A PA g st (rtRel (RelC c)))
    {S : SState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1
      (.call "_RNvCs5fGHjzWXRav_7___rustc12___rust_alloc" c1817.i))
    (hrs : Reaches st st1)
    (hrsp : S.reg .rsp = some (.ptr 0 8)) {t : Sym} (hrdi : S.reg .rdi = some (tblB t))
    (hrsi : S.reg .rsi = some (.lit 8)) (hr13 : S.reg .r13 = some (tblR t))
    {a : Nat} (ht : t.eval (A.envAt k g st.data) = BitVec.ofNat 64 a) (h9 : 9 ≤ a) (h63 : a ≤ 63)
    (ha : a = c.w.shape.nLog + segN c)
    (hlt : ((tblR t).eval (A.envAt k g st.data)).toNat < 2 ^ 61)
    (hC : Core c pl (firstBl c) g st1.data)
    (hok : callOk2 [(77, regOf S .r13)] [(.rax, 78)] [] A c1817 8 S lim0 [cstk] [] = true)
    (hcv : (A.dirty ++ lim0 ++ [cstk]).all
      (covered [(77, regOf S .r13)] (exOf [(.rax, 78)] []) A c1817) = true) :
    Eventually (step1 Host.exe) (Back k c (OutT c) st "_RNvCs5fGHjzWXRav_7___rustc12___rust_alloc" c1817 (P1817 c pl)) st1 := by
  let env := A.envAt k g st.data
  have hr1 := drop_rsp hAc hA hm hrsp
  obtain ⟨hB8, hRpos⟩ := tbl_size ht h9 h63 hlt
  have hcap : ((tblR t).eval env).toNat = tblCap c := by
    have h58 := shift_le58 he
    have h9' := he.shape.nLog_ge
    rw [tblR_toNat ht h9 (by omega), tblCap, ptLen,
      show (segment c).length = segN c from length_sampledN _ _,
      show c.w.shape.nLog - 4 + segN c - 4 = a - 8 by omega]
  have hn : (reg st1.data .rdi).toNat = 8 * ((tblR t).eval env).toNat := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi, hB8]
  have hsi : reg st1.data .rsi = BitVec.ofNat 64 8 := hm.regs .rsi _ hrsi
  refine back_of hrs hpc hr1 rfl rfl rfl (allocT_step (l := "_RNvCs5fGHjzWXRav_7___rustc12___rust_alloc") he hal hnull hAc
    dropCut_1817 hA hm hpc hrsp hC.pb (hspec := hra)
    (n := (reg st1.data .rdi).toNat) (Z := fun _ ↦ True)
    (fun σ hpre ↦ ⟨hpre, by
      show 0 < (reg st1.data .rdi).toNat; rw [hn]; exact Nat.mul_pos (by norm_num) hRpos,
      ⟨3, by rw [hsi]; rfl⟩, (by call_rule hC.pb.df)⟩)
    (fun σ d' h ↦ ⟨h.1, h.2, trivial⟩) (by rw [hn]; exact Nat.mul_pos (by norm_num) hRpos) hok hcv
    (fun i hi ↦ ⟨by simp only [coreG, List.mem_cons, List.not_mem_nil, or_false] at hi; omega,
      fun q hq ↦ by
        simp only [List.mem_singleton] at hq; subst hq
        simp only [coreG, List.mem_cons, List.not_mem_nil, or_false] at hi; omega⟩)
    fun d hdf _ hag hres ↦ ?_)
  set g' := gC [(77, regOf S .r13)] [(.rax, 78)] [] env d
  have hk : ∀ i ∈ coreG, g' i = g i := fun i hi ↦
    gC_keep (fun q hq ↦ by
        simp only [List.mem_singleton] at hq; subst hq
        simp only [coreG, List.mem_cons, List.not_mem_nil, or_false] at hi; omega)
      (fun q hq ↦ by
        simp only [List.mem_singleton] at hq; subst hq
        simp only [coreG, List.mem_cons, List.not_mem_nil, or_false] at hi; omega)
      fun q hq ↦ by cases hq
  have h77 : g' 77 = (tblR t).eval env := by
    show (sv [(77, regOf S .r13)] 77).eval env = _
    simp [sv, regOf, hr13]
  refine ⟨⟨by rw [h77]; exact hRpos, by rw [h77]; exact hcap⟩, ?_⟩
  rcases hres with ⟨h0, hpb⟩ | ⟨hne, hal8, hpb⟩
  · exact .inl ⟨h0, hC.ofCall he (PEnd.congrBl hpb (cloneBl_congr hk)) hk (fun b hb ↦ hb) hag⟩
  · refine .inr ⟨⟨hne, by rwa [hsi] at hal8⟩, hC.ofCall he (PEnd.congrBl hpb ?_) hk
      (fun b hb ↦ List.mem_cons_of_mem _ hb) hag⟩
    rw [bl1817, tblBl, cloneBl_congr hk, h77, hn]

/-- The pads' call from a leaf of `w1817` or `w1954` (`x` the shift `slot_log`), to `c1965`. -/
theorem pads_call (he : Entry c) (hraz : RustAllocZeroedSpec c.rt c.S) (hal : AllocStmt)
    (hnull : AllocNullStmt) {A : Cut2} (hAc : DropCut A)
    {PA : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState} (hA : At2 k c.m0 2008 (OutT c) NoH A PA g st (rtRel (RelC c)))
    {S : SState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1
      (.call "_RNvCs5fGHjzWXRav_7___rustc19___rust_alloc_zeroed" c1965.i))
    (hrs : Reaches st st1)
    (hrsp : S.reg .rsp = some (.ptr 0 8)) {s : Nat} (hs : s ≤ 5) (hsN : s = segN c)
    (hrdi : (reg st1.data .rdi).toNat = 38400 * 2 ^ s)
    (hrsi : S.reg .rsi = some (.lit 8))
    (hr14 : (regOf S .r14).eval (A.envAt k g st.data) = BitVec.ofNat 64 s)
    (h77 : 0 < (g 77).toNat ∧ (g 77).toNat = tblCap c) (h78 : g 78 ≠ 0 ∧ (g 78).toNat % 8 = 0)
    (hC : Core c pl (bl1817 c) g st1.data)
    (hok : callOk2 [(103, regOf S .r14)] [(.rax, 80)] [] A c1965 8 S lim0 [cstk] [] = true)
    (hcv : (A.dirty ++ lim0 ++ [cstk]).all
      (covered [(103, regOf S .r14)] (exOf [(.rax, 80)] []) A c1965) = true) :
    Eventually (step1 Host.exe) (Back k c (OutT c) st "_RNvCs5fGHjzWXRav_7___rustc19___rust_alloc_zeroed" c1965 (P1965 c pl)) st1 := by
  let env := A.envAt k g st.data
  have hr1 := drop_rsp hAc hA hm hrsp
  have hsi : reg st1.data .rsi = BitVec.ofNat 64 8 := hm.regs .rsi _ hrsi
  have hpos : 0 < 38400 * 2 ^ s := by positivity
  refine back_of hrs hpc hr1 rfl rfl rfl (allocT_step (l := "_RNvCs5fGHjzWXRav_7___rustc19___rust_alloc_zeroed") he hal hnull hAc
    dropCut_1965 hA hm hpc hrsp hC.pb (hspec := hraz)
    (n := (reg st1.data .rdi).toNat)
    (Z := fun d' ↦ reg d' .rax ≠ 0 →
      BytesAt d'.dmem (reg d' .rax) (List.replicate (reg st1.data .rdi).toNat 0))
    (fun σ hpre ↦ ⟨hpre, by show 0 < (reg st1.data .rdi).toNat; rw [hrdi]; exact hpos,
      ⟨3, by rw [hsi]; rfl⟩, fun _ ↦ by rw [hsi]; decide, (by call_rule hC.pb.df)⟩)
    (fun σ d' h ↦ by obtain ⟨⟨σ', ha, hz⟩, hdf⟩ := h; exact ⟨⟨σ', ha⟩, hdf, hz⟩)
    (by rw [hrdi]; exact hpos) hok hcv
    (fun i hi ↦ ⟨by simp only [coreG, List.mem_cons, List.not_mem_nil, or_false] at hi; omega,
      fun q hq ↦ by
        simp only [List.mem_singleton] at hq; subst hq
        simp only [coreG, List.mem_cons, List.not_mem_nil, or_false] at hi; omega⟩)
    fun d hdf hz hag hres ↦ ?_)
  set g' := gC [(103, regOf S .r14)] [(.rax, 80)] [] env d
  have hk : ∀ i ∈ [77, 78] ++ coreG, g' i = g i := fun i hi ↦
    gC_keep (fun q hq ↦ by
        simp only [List.mem_singleton] at hq; subst hq
        simp only [coreG, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hi; omega)
      (fun q hq ↦ by
        simp only [List.mem_singleton] at hq; subst hq
        simp only [coreG, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hi; omega)
      fun q hq ↦ by cases hq
  have hkc : ∀ i ∈ coreG, g' i = g i := fun i hi ↦ hk i (List.mem_append_right _ hi)
  have h103 : g' 103 = BitVec.ofNat 64 s := by
    show (sv [(103, regOf S .r14)] 103).eval env = _
    simpa [sv] using hr14
  have hs' : (g' 103).toNat = s := by rw [h103, toNat_ofNat_lt (by omega)]
  have hb17 : bl1817 c g' = bl1817 c g := by
    rw [bl1817, bl1817, tblBl, tblBl, cloneBl_congr hkc, hk 77 (by decide), hk 78 (by decide)]
  have h80 : g' 80 = reg d .rax := by
    show (gC [(103, regOf S .r14)] [(.rax, 80)] [] env d) 80 = _
    simp [gC]
  refine ⟨by rw [hk 77 (by decide)]; exact h77, by rw [hk 78 (by decide)]; exact h78,
    hs'.trans hsN, ?_⟩
  rcases hres with ⟨h0, hpb⟩ | ⟨hne, -, hpb⟩
  · exact .inl ⟨h0, hC.ofCall he (PEnd.congrBl hpb hb17) hkc
      (fun b hb ↦ List.mem_cons_of_mem _ hb) hag⟩
  · refine .inr ⟨hne, hC.ofCall he (PEnd.congrBl hpb ?_) hkc
      (fun b hb ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)) hag, fun i hi ↦ ?_⟩
    · rw [bl1965, pdsBl, hb17, hs', hrdi]
    · rw [h80] at hne ⊢
      have := hz hne i (by rw [List.length_replicate, hrdi, ← hs']; exact hi)
      simpa using this

/-- **From `c1765`**: the table's shift and size; the first division (`c1780`), or (`depth > 12`)
the table's `__rust_alloc` (`c1817`); a stop on an overflowing size. -/
theorem s1765 (hp : Placed WitnessProve.code k) (he : Entry c) (hra : RustAllocSpec c.rt c.S)
    (hal : AllocStmt) (hnull : AllocNullStmt) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (OutT c) NoH c1765 (P1765 c pl) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k c.m0 2008 (OutT c) NoH c1780 (P1780 c pl) g' st' (rtRel (RelC c))) ∨
      Back k c (OutT c) st "_RNvCs5fGHjzWXRav_7___rustc12___rust_alloc" c1817 (P1817 c pl) st') st := by
  have hC := Core.of1765 hA.p
  obtain ⟨z0, ww0, r2, rdi2, rsi2, r13_2, ww2, r3⟩ := w1765_ok
  have hb0 := drop_region0 (k := k) dropCut_1765 hA.fixed.base_eq st.data
  let env := c1765.envAt k g st.data
  obtain ⟨hd0, hd24, hdvd⟩ := depth_facts he
  have h9 := he.shape.nLog_ge
  have h59 := he.nLog59
  have h30 : (Sym.var 30).eval env = BitVec.ofNat 64 c.w.shape.depth := hC.pb.g30
  have hle : (SBool.or (.cmp .ult .W64 (.var 30) (.lit 12))
      (.cmp .eq .W64 (.var 30) (.lit 12))).eval env = decide (c.w.shape.depth ≤ 12) :=
    le_cond h30 (by omega) (by decide)
  have ht : tblT0.eval env = BitVec.ofNat 64 (c.w.shape.nLog + 0) :=
    tblT_eval hC.pb.g31 (s := 0) rfl (by omega)
  refine walkReach hp hA w1765 ⟨trivial, trivial, rfl, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ _ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ _ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ hrs ↦ ?_,
      fun st1 ⟨_, hc, _⟩ _ ↦ (size_false ht (by omega) (by have := shift_le55 he; omega) hc.1).elim, trivial⟩
  · -- the first division, `depth ≤ 12`
    have h12 : c.w.shape.depth ≤ 12 := by
      have h1 : (SBool.or (.cmp .ult .W64 (.var 30) (.lit 12))
        (.cmp .eq .W64 (.var 30) (.lit 12))).eval env = true := hc.1
      rw [hle] at h1
      simpa using h1
    have hC1 := hC.walkLeaf he hb0 (lim := [(0, 1048, 1096)]) (by decide) (hm.kept_ro hA.wf)
      (hm.sameOutside_within hA.wf ww0) hm.df
    have hσ : ∀ q ∈ [(99, regOf w1765.S0 .rax), (100, quotS (.var 30))], q.1 ∉ 17 :: coreG := by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> decide
    have hk := gOf_core hσ (env := env)
    refine .done _ (.inl ⟨_, edgeT he dropCut_1780 hA hm hpc e1780 e1780_cov
      (fun q hq h ↦ hσ q hq (h ▸ List.mem_cons_self)) ⟨hC1.congr (fun i hi ↦
        hk i (List.mem_cons_of_mem _ hi)) rfl, h12, ?_, ?_⟩⟩)
    · show (sv [(99, regOf w1765.S0 .rax), (100, quotS (.var 30))] 99).eval env = _
      exact isZ24_eval z0
    · show (sv [(99, regOf w1765.S0 .rax), (100, quotS (.var 30))] 100).eval env = _
      exact quotS_eval h30 hdvd hd0
  · -- the zero-size branch
    exact (tbl_zero_false ht (by omega) (by omega) (shr61 (or_flag hc.2.1)) hc.1).elim
  · -- the table's `__rust_alloc`, `depth > 12`
    have hC1 := hC.walkLeaf he hb0 (lim := [(0, 8, 16), (0, 1048, 1096)]) (by decide)
      (hm.kept_ro hA.wf) (hm.sameOutside_within hA.wf ww2) hm.df
    have h12 : ¬ c.w.shape.depth ≤ 12 := not_le12 hle hc.2.2.1
    refine (table_call he hra hal hnull dropCut_1765 hA hm hpc hrs r2 rdi2 rsi2 r13_2 ht (by omega)
      (by omega) (by rw [segN_of_gt he h12]) (shr61 (or_flag hc.2.1)) hC1 e1817a
      e1817a_cov).mono fun _ h ↦ .inr h

/-- **The first division**, to `c1781`. -/
theorem s1780 (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (OutT c) NoH c1780 (P1780 c pl) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe)
      (fun st' ↦ At2 k c.m0 2008 (OutT c) NoH c1781 (P1781 c pl) g st' (rtRel (RelC c))) st := by
  obtain ⟨hC, h12, h99, h100⟩ := hA.p
  have hb0 := drop_region0 (k := k) dropCut_1780 hA.fixed.base_eq st.data
  have hcode : WitnessProve.code[c1780.i]? = some (divbDir .rdx) := code_1780
  have hBi : c1781.i = c1780.i + 1 := rfl
  have hB0 : c1781.rs[0]? = some (17, 2016) := rfl
  have hlen : c1781.rs.length ≤ 8 := Nat.le_refl _
  have hal : c1781.aliases = [] := rfl
  have hbd : c1781.bounds = [alignFact 0 16] := rfl
  have hrdx : c1780.S.reg .rdx = some (.var 30) := rfl
  exact div_step (j := 100) (r := .rdx) hp he hcode hBi hB0 hlen hal hbd hrdx e1781
    e1781_cov hA hC.pb.g30 h100 (by rw [hA.m.regs .rax (.var 99) rfl]; exact h99)
    fun d hd hdf ↦ ⟨hC.walkLeaf he hb0 (lim := []) (by decide) (by rw [hd]; exact Kept.refl _)
      (fun p _ ↦ by rw [hd]) hdf, h12, h100⟩

/-- **From `c1781`**: the table's `__rust_alloc` (`c1817`); a stop on an overflowing size. -/
theorem s1781 (hp : Placed WitnessProve.code k) (he : Entry c) (hra : RustAllocSpec c.rt c.S)
    (hal : AllocStmt) (hnull : AllocNullStmt) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (OutT c) NoH c1781 (P1781 c pl) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (Back k c (OutT c) st "_RNvCs5fGHjzWXRav_7___rustc12___rust_alloc" c1817 (P1817 c pl)) st := by
  obtain ⟨hC, h12, h100⟩ := hA.p
  obtain ⟨r1, rdi1, rsi1, r13_1, ww1, r2⟩ := w1781_ok
  have hb0 := drop_region0 (k := k) dropCut_1781 hA.fixed.base_eq st.data
  let env := c1781.envAt k g st.data
  obtain ⟨hd0, hd24, hdvd⟩ := depth_facts he
  have h9 := he.shape.nLog_ge
  have h59 := he.nLog59
  obtain ⟨hs5, hs⟩ := slotS_eval (env := env) (j := 100) h100 hdvd hd0 h12
  have hsN : segN c = LeanVM.log2Ceil (24 / c.w.shape.depth) := segN_eq
  have ht : tblT1.eval env = BitVec.ofNat 64 (c.w.shape.nLog + segN c) :=
    tblT_eval hC.pb.g31 hs (by omega)
  refine walkReach hp hA w1781 ⟨trivial, rfl, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ _ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ hrs ↦ ?_,
      fun st1 ⟨_, hc, _⟩ _ ↦ (size_false ht (by omega) (by have := shift_le55 he; omega) hc.1).elim, trivial⟩
  · exact (tbl_zero_false ht (by omega) (by omega) (shr61 (or_flag hc.2.1)) hc.1).elim
  · have hC1 := hC.walkLeaf he hb0 (lim := [(0, 8, 16)]) (by decide) (hm.kept_ro hA.wf)
      (hm.sameOutside_within hA.wf ww1) hm.df
    exact table_call he hra hal hnull dropCut_1781 hA hm hpc hrs r1 rdi1 rsi1 r13_1 ht (by omega)
      (by omega) rfl (shr61 (or_flag hc.2.1)) hC1 e1817b e1817b_cov

/-- **From `c1817`**: a null table stops; otherwise the second division (`c1953`), or
(`depth > 12`) the pads' `__rust_alloc_zeroed` (`c1965`). -/
theorem s1817 (hp : Placed WitnessProve.code k) (he : Entry c)
    (hraz : RustAllocZeroedSpec c.rt c.S) (hal : AllocStmt) (hnull : AllocNullStmt)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (OutT c) NoH c1817 (P1817 c pl) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ (reg st.data .rax = 0 ∧ RefusedExit st') ∨
      (∃ g', At2 k c.m0 2008 (OutT c) NoH c1953 (P1953 c pl) g' st' (rtRel (RelC c))) ∨
      Back k c (OutT c) st "_RNvCs5fGHjzWXRav_7___rustc19___rust_alloc_zeroed" c1965 (P1965 c pl) st') st := by
  obtain ⟨h77, hres⟩ := hA.p
  obtain ⟨r0, z1, ww1, r2, rdi2, rsi2, r14_2, ww2⟩ := w1817_ok
  have hb0 := drop_region0 (k := k) dropCut_1817 hA.fixed.base_eq st.data
  let env := c1817.envAt k g st.data
  obtain ⟨hd0, hd24, hdvd⟩ := depth_facts he
  have hT : g 78 ≠ 0 → (g 78 ≠ 0 ∧ (g 78).toNat % 8 = 0) ∧ Core c pl (bl1817 c) g st.data := fun hne ↦ by
    rcases hres with ⟨h0, -⟩ | ⟨hal, h⟩
    · exact absurd h0 hne
    · exact ⟨hal, h⟩
  have hne78 : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 78) (.var 78)) (.lit 0)).eval env =
      false → g 78 ≠ 0 := fun h ↦ by
    rw [andSelf_cond] at h
    exact of_decide_eq_false h
  have hC0 : Core c pl (firstBl c) g st.data ∨ Core c pl (bl1817 c) g st.data :=
    hres.elim (fun h ↦ .inl h.2) fun h ↦ .inr h.2
  have h30 : (Sym.var 30).eval env = BitVec.ofNat 64 c.w.shape.depth := by
    rcases hC0 with h | h <;> exact h.pb.g30
  have hle : (SBool.or (.cmp .ult .W64 (.var 30) (.lit 12))
      (.cmp .eq .W64 (.var 30) (.lit 12))).eval env = decide (c.w.shape.depth ≤ 12) :=
    le_cond h30 (by omega) (by decide)
  refine walkReach hp hA w1817 ⟨trivial, trivial, rfl, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ _ ↦ null_leaf hp (at2_ofT hA rfl) rfl hm r0 w1817_rdi (by decide) hpc rfl hc.1 (fun h0 ↦ hres.elim (·.2.1) fun h ↦ absurd h0 h.1),
      fun st1 ⟨hm, hc, hpc⟩ _ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ hrs ↦ ?_, trivial⟩
  · -- the second division, `depth ≤ 12`
    have h12 : c.w.shape.depth ≤ 12 := by
      have h1 : (SBool.or (.cmp .ult .W64 (.var 30) (.lit 12))
        (.cmp .eq .W64 (.var 30) (.lit 12))).eval env = true := hc.1
      rw [hle] at h1
      simpa using h1
    have h78 := hT (hne78 hc.2.1)
    have hC1 := h78.2.walkLeaf he hb0 (lim := []) (by decide) (hm.kept_ro hA.wf)
      (hm.sameOutside_within hA.wf ww1) hm.df
    have hσ : ∀ q ∈ [(101, regOf w1817.S1 .rax), (102, quotS (.var 30))],
        q.1 ∉ [17, 77, 78] ++ coreG := by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> decide
    have hk : ∀ i ∈ [17, 77, 78] ++ coreG, gOf [(101, regOf w1817.S1 .rax),
        (102, quotS (.var 30))] env i = env.vars i := fun i hi ↦
      gOf_keep fun q hq h ↦ hσ q hq (h ▸ hi)
    refine .done _ (.inr (.inl ⟨_, edgeT he dropCut_1953 hA hm hpc e1953 e1953_cov
      (fun q hq h ↦ hσ q hq (h ▸ by simp)) ⟨⟨by rw [hk 77 (by decide)]; exact h77,
        by rw [hk 78 (by decide)]; exact h78.1,
        hC1.congr (fun i hi ↦ hk i (List.mem_append_right _ hi)) ?_⟩, h12, ?_, ?_⟩⟩))
    · rw [bl1817, bl1817, tblBl, tblBl, hk 77 (by decide), hk 78 (by decide),
        cloneBl_congr fun i hi ↦ hk i (List.mem_append_right _ hi)]
      rfl
    · show (sv [(101, regOf w1817.S1 .rax), (102, quotS (.var 30))] 101).eval env = _
      exact isZ24_eval z1
    · show (sv [(101, regOf w1817.S1 .rax), (102, quotS (.var 30))] 102).eval env = _
      exact quotS_eval h30 hdvd hd0
  · -- the pads' `__rust_alloc_zeroed`, `depth > 12`
    have h78 := hT (hne78 hc.2.1)
    have hC1 := h78.2.walkLeaf he hb0 (lim := [(0, 8, 16)]) (by decide) (hm.kept_ro hA.wf)
      (hm.sameOutside_within hA.wf ww2) hm.df
    have h12 : ¬ c.w.shape.depth ≤ 12 := not_le12 hle hc.1
    refine (pads_call he hraz hal hnull dropCut_1817 hA hm hpc hrs r2 (s := 0) (by norm_num)
      (segN_of_gt he h12).symm ?_ rsi2
      (by simp [regOf, r14_2]) h77 h78.1 hC1 e1965a e1965a_cov).mono
      fun _ h ↦ .inr (.inr h)
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ rdi2]
    rfl

/-- **The second division**, to `c1954`. -/
theorem s1953 (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (OutT c) NoH c1953 (P1953 c pl) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe)
      (fun st' ↦ At2 k c.m0 2008 (OutT c) NoH c1954 (P1954 c pl) g st' (rtRel (RelC c))) st := by
  obtain ⟨⟨h77, h78, hC⟩, h12, h101, h102⟩ := hA.p
  have hb0 := drop_region0 (k := k) dropCut_1953 hA.fixed.base_eq st.data
  have hcode : WitnessProve.code[c1953.i]? = some (divbDir .rdx) := code_1953
  have hBi : c1954.i = c1953.i + 1 := rfl
  have hB0 : c1954.rs[0]? = some (17, 2016) := rfl
  have hlen : c1954.rs.length ≤ 8 := Nat.le_refl _
  have hal : c1954.aliases = [] := rfl
  have hbd : c1954.bounds = [alignFact 0 16] := rfl
  have hrdx : c1953.S.reg .rdx = some (.var 30) := rfl
  exact div_step (j := 102) (r := .rdx) hp he hcode hBi hB0 hlen hal hbd hrdx e1954
    e1954_cov hA hC.pb.g30 h102 (by rw [hA.m.regs .rax (.var 101) rfl]; exact h101)
    fun d hd hdf ↦ ⟨⟨h77, h78, hC.walkLeaf he hb0 (lim := []) (by decide)
      (by rw [hd]; exact Kept.refl _) (fun p _ ↦ by rw [hd]) hdf⟩, h12, h102⟩

/-- **From `c1954`**: the pads' `__rust_alloc_zeroed` (`c1965`). -/
theorem s1954 (hp : Placed WitnessProve.code k) (he : Entry c)
    (hraz : RustAllocZeroedSpec c.rt c.S) (hal : AllocStmt) (hnull : AllocNullStmt)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (OutT c) NoH c1954 (P1954 c pl) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (Back k c (OutT c) st "_RNvCs5fGHjzWXRav_7___rustc19___rust_alloc_zeroed" c1965 (P1965 c pl)) st := by
  obtain ⟨⟨h77, h78, hC⟩, h12, h102⟩ := hA.p
  obtain ⟨r0, rdi0, rsi0, r14_0, ww0⟩ := w1954_ok
  have hb0 := drop_region0 (k := k) dropCut_1954 hA.fixed.base_eq st.data
  let env := c1954.envAt k g st.data
  obtain ⟨hd0, hd24, hdvd⟩ := depth_facts he
  obtain ⟨hs5, hs⟩ := slotS_eval (env := env) (j := 102) h102 hdvd hd0 h12
  refine walkReach hp hA w1954 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ hrs ↦ ?_, trivial⟩
  have hC1 := hC.walkLeaf he hb0 (lim := [(0, 8, 16)]) (by decide) (hm.kept_ro hA.wf)
    (hm.sameOutside_within hA.wf ww0) hm.df
  refine pads_call he hraz hal hnull dropCut_1954 hA hm hpc hrs r0 hs5 segN_eq.symm ?_ rsi0
    (by simp only [regOf, r14_0, Option.getD_some]; exact hs) h77 h78 hC1 e1965b e1965b_cov
  rw [show reg st1.data .rdi = _ from hm.regs .rdi _ rdi0, shl_eval hs hs5 (.inr rfl),
    toNat_ofNat_lt (by
      have : 2 ^ LeanVM.log2Ceil (24 / c.w.shape.depth) ≤ 2 ^ 5 :=
        Nat.pow_le_pow_right (by norm_num) hs5
      omega)]

/-- **From `c1965`**: a null pads' block stops; otherwise the scratch's words, at the loop's head
(`c1992`, step `0`). -/
theorem s1965 (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (OutT c) NoH c1965 (P1965 c pl) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ (reg st.data .rax = 0 ∧ RefusedExit st') ∨
      ∃ g', At2 k c.m0 2008 (OutT c) NoH c1992 (LoopH c pl) g' st' (rtRel (RelC c))) st := by
  obtain ⟨h77, h78, h103e, hres⟩ := hA.p
  have h103 : (g 103).toNat ≤ 5 := h103e ▸ segN_le5 he
  obtain ⟨r0, rcx1, ww1⟩ := w1965_ok
  have hb0 := drop_region0 (k := k) dropCut_1965 hA.fixed.base_eq st.data
  let env := c1965.envAt k g st.data
  obtain ⟨hd0, hd24, hdvd⟩ := depth_facts he
  refine At2.walk hp hA w1965 ⟨trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ null_leaf hp (at2_ofT hA rfl) rfl hm r0 w1965_rdi (by decide) hpc rfl hc.1 (fun h0 ↦ hres.elim (·.2.1) fun h ↦ absurd h0 h.1),
      fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  have h80 : g 80 ≠ 0 := by
    have h : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 80) (.var 80)) (.lit 0)).eval env =
      false := hc.1
    rw [andSelf_cond] at h
    exact of_decide_eq_false h
  obtain ⟨hC, hz⟩ : Core c pl (bl1965 c) g st.data ∧
      ∀ i < 38400 * 2 ^ (g 103).toNat, st.data.dmem.get? (g 80 + BitVec.ofNat 64 i) = some 0 := by
    rcases hres with ⟨h0, -⟩ | ⟨-, h⟩
    · exact absurd h0 h80
    · exact h
  have hC1 := hC.walkLeaf he hb0 (lim := [(0, 144, 152), (0, 256, 304), (0, 432, 440)])
    (by decide) (hm.kept_ro hA.wf) (hm.sameOutside_within hA.wf ww1) hm.df
  obtain ⟨a, lines, pv, σc, sp, pf, haeq, haai, hrun, hpos, hdisj, hmv, hwh⟩ := hC1.pb.run
  -- The ghosts at the head: the step `0`, the claim's capacities, the pads'.
  set σ := σ1992 w1965.S1
  set g' := gOf σ env with hg'
  have hσ : ∀ q ∈ σ, q.1 ∉ [17, 77, 78, 80] ++ coreG := by
    intro q hq
    simp only [σ, σ1992, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide
  have hk : ∀ i ∈ [17, 77, 78, 80] ++ coreG, g' i = g i := fun i hi ↦
    gOf_keep fun q hq h ↦ hσ q hq (h ▸ hi)
  have hkc : ∀ i ∈ coreG, g' i = g i := fun i hi ↦ hk i (List.mem_append_right _ hi)
  have h9 := he.shape.nLog_ge
  have hL := ptLen_bounds he
  have hpl : ptLenS.eval env = BitVec.ofNat 64 (ptLen c) :=
    ptLenS_eval hC.pb.g37 hC.pb.g31 (by omega)
  have g76 : g' 76 = 0 := rfl
  have g70 : g' 70 = BitVec.ofNat 64 (ptLen c) := hpl
  have g72 : g' 72 = BitVec.ofNat 64 1600 := rfl
  have g79 : g' 79 = BitVec.ofNat 64 (4800 * 2 ^ (g 103).toNat) := by
    show (regOf w1965.S1 .rcx).eval env = _
    rw [regOf, rcx1, Option.getD_some]
    exact shl_eval (s := (g 103).toNat)
      (by show g 103 = _; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]) h103 (.inl rfl)
  have h2s : 2 ^ (g 103).toNat ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) h103
  have g79n : (g' 79).toNat = 4800 * 2 ^ (g 103).toNat := by
    rw [g79, toNat_ofNat_lt (by omega)]
  have g70n : (g' 70).toNat = ptLen c := by rw [g70, toNat_ofNat_lt (by omega)]
  -- The head, its words read back.
  have hB0 : At2 k c.m0 2008 (OutT c) NoH c1992 (fun _ _ ↦ True) g' st1 (rtRel (RelC c)) :=
    edgeT he dropCut_1992 hA hm hpc e1992m e1992m_cov
      (fun q hq h ↦ hσ q hq (h ▸ by simp)) trivial
  have wH : ∀ {w : Write}, w ∈ c1992.words → w.r = 0 → w.n = 8 → w.off + 8 ≤ 2016 →
      WordAt st1.data.dmem (fa c w.off) 8 (w.v.eval (c1992.envAt k g' st1.data)).toNat :=
    fun hw hr hn hb ↦ cutWordT he dropCut_1992 hB0 hB0.m (l := []) (by decide) hw hr hn hb
      fun q hq ↦ by cases hq
  have wC : ∀ {w : Write}, w ∈ c1965.words → w.r = 0 → w.n = 8 → 1048 ≤ w.off →
      w.off + 8 ≤ 1120 → WordAt st1.data.dmem (fa c w.off) 8 (w.v.eval env).toNat :=
    fun hw hr hn h1 h2 ↦ cutWordT he dropCut_1965 hA hm ww1 hw hr hn (by omega) fun q hq ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> exact ⟨rfl, by dsimp only; omega⟩
  have hptL : (ptLenS.eval env).toNat = ptLen c := by rw [hpl, toNat_ofNat_lt (by omega)]
  obtain ⟨v1, v2, v3⟩ := hC1.val
  have hcl := claimAt_mk he (p71 := g 71) (p73 := g 73)
    (by have := wC (w := ⟨0, 1048, 8, ptLenS⟩) (by decide) rfl rfl (by norm_num) (by norm_num)
        rwa [hptL] at this)
    (wC (w := ⟨0, 1056, 8, .var 71⟩) (by decide) rfl rfl (by norm_num) (by norm_num))
    (by have := wC (w := ⟨0, 1064, 8, ptLenS⟩) (by decide) rfl rfl (by norm_num) (by norm_num)
        rwa [hptL] at this)
    (wC (w := ⟨0, 1072, 8, .lit 1600⟩) (by decide) rfl rfl (by norm_num) (by norm_num))
    (wC (w := ⟨0, 1080, 8, .var 73⟩) (by decide) rfl rfl (by norm_num) (by norm_num))
    (wC (w := ⟨0, 1088, 8, .lit 1600⟩) (by decide) rfl rfl (by norm_num) (by norm_num))
    (by have := wC (w := ⟨0, 1096, 8, .var 96⟩) (by decide) rfl rfl (by norm_num) (by norm_num)
        rwa [show (Write.v ⟨0, 1096, 8, .var 96⟩).eval env = g 96 from rfl, v1] at this)
    (by have := wC (w := ⟨0, 1104, 8, .var 97⟩) (by decide) rfl rfl (by norm_num) (by norm_num)
        rwa [show (Write.v ⟨0, 1104, 8, .var 97⟩).eval env = g 97 from rfl, v2] at this)
    (by have := wC (w := ⟨0, 1112, 8, .var 98⟩) (by decide) rfl rfl (by norm_num) (by norm_num)
        rwa [show (Write.v ⟨0, 1112, 8, .var 98⟩).eval env = g 98 from rfl, v3] at this)
    hC1.ptCopy hC1.wCopy hC1.muCopy hC1.pb.weightsLen
  -- The blocks: the claim's, the scratch's, `open`'s and the drops'.
  have hL0 : ptLen c ≠ 0 := by omega
  have hlist : claimBlocks (lastPb g') (lastWb g') ++ loopRest g' a =
      [(g 71, 24 * ptLen c), (g 73, 38400), tblBl g, pdsBl g] ++ (a.taken ++ bl2058 g) := by
    simp only [claimBlocks, lastPb, lastWb, loopRest, scratchBlocks, tbOf, pdOf, vecBlock,
      g70n, g72, hk 71 (by decide), hk 73 (by decide), hk 77 (by decide), hk 78 (by decide),
      hk 80 (by decide), g79n, bl2058_congr hkc, tblBl, pdsBl, hL0, ite_false,
      show 8 * (4800 * 2 ^ (g 103).toNat) = 38400 * 2 ^ (g 103).toNat by ring]
    simp
  have hperm : ([(g 71, 24 * ptLen c), (g 73, 38400), tblBl g, pdsBl g] ++
      (a.taken ++ bl2058 g)).Perm (bl1965 c g ++ (a.taken ++ bl2058 g)) := by
    simp only [bl1965, bl1817, firstBl]
    exact (List.reverse_perm _).symm.append_right _
  have hsc : ScratchAt st1.data.dmem (fa c 256) (tbOf g') (pdOf g') := by
    have e : ∀ o j, fa c o + BitVec.ofNat 64 j = fa c (o + j) := fun o j ↦ add_add_ofNat _ _ _
    refine ⟨wH (w := ⟨0, 256, 8, .var 77⟩) (by decide) rfl rfl (by norm_num),
      by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, e]
         exact wH (w := ⟨0, 264, 8, .var 78⟩) (by decide) rfl rfl (by norm_num),
      by rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, e]
         exact wH (w := ⟨0, 272, 8, .var 77⟩) (by decide) rfl rfl (by norm_num),
      by rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, e]
         exact wH (w := ⟨0, 280, 8, .var 79⟩) (by decide) rfl rfl (by norm_num),
      by rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, e]
         exact wH (w := ⟨0, 288, 8, .var 80⟩) (by decide) rfl rfl (by norm_num),
      by rw [show (40#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl, e]
         exact wH (w := ⟨0, 296, 8, .var 79⟩) (by decide) rfl rfl (by norm_num),
      by show 0 < (g' 77).toNat; rw [hk 77 (by decide)]; exact h77.1,
      by show 0 < (g' 79).toNat; rw [g79n]; positivity⟩
  have hsized : ScratchSized c (tbOf g') (pdOf g') := by
    refine ⟨?_, ?_, ?_⟩
    · show (g' 77).toNat = _
      rw [hk 77 (by decide)]
      exact h77.2
    · show (g' 79).toNat = _
      rw [g79n, h103e]
    · show (g' 78).toNat % 8 = 0
      rw [hk 78 (by decide)]
      exact h78.2
  refine .done _ (.inr ⟨g', { hB0 with p := ⟨⟨hC1.pb.df, (hkc 30 (by decide)).trans hC1.pb.g30,
    (hkc 31 (by decide)).trans hC1.pb.g31, by rw [g76]; exact Nat.zero_le _, hsized,
    claim0M c, a, lines, pv, σc, sp, pf, ?_, ?_, ?_, ?_, hsc, hmv, by rw [g76]; exact hwh⟩,
    by rw [g76]; exact hd0⟩ }⟩)
  · rw [hlist]; exact hrun.sub fun b hb ↦ hperm.mem_iff.mp hb
  · rw [hlist]; exact fun b hb ↦ hpos b (hperm.mem_iff.mp hb)
  · rw [hlist]; exact (hperm.pairwise_iff fun h ↦ apart_symm h).mpr hdisj
  · rw [show lastPb g' = (g 71, ptLen c) by rw [lastPb, hk 71 (by decide), g70n],
      show lastWb g' = (g 73, 1600) by rw [lastWb, hk 73 (by decide), g72]; rfl]
    exact hcl

end

end S4

/-! ## `S4Stmt` -/

public section

open S4

/-- **(S4) From `c1765` to the layer loop's head**: the scratch allocated, or a stop. -/
theorem s4_step [Host] : S4Stmt := by
  intro k c pl g st hp he hra hraz hal hnull hA
  have z1965 : ∀ {s : MachineState}, Eventually (step1 Host.exe) (Back k c (OutT c) s "_RNvCs5fGHjzWXRav_7___rustc19___rust_alloc_zeroed" c1965 (P1965 c pl)) s →
      Eventually (step1 Host.exe) (fun st' ↦ Refused k s st' ∨
        ∃ g', At2 k c.m0 2008 (OutT c) NoH c1992 (LoopH c pl) g' st' (rtRel (RelC c))) s :=
    fun h ↦ back_then ret1965 h fun _ _ h ↦ s1965 hp he h
  have b1965 : ∀ {s s' : MachineState}, Back k c (OutT c) s "_RNvCs5fGHjzWXRav_7___rustc19___rust_alloc_zeroed" c1965 (P1965 c pl) s' →
      Eventually (step1 Host.exe) (fun st' ↦ Refused k s st' ∨
        ∃ g', At2 k c.m0 2008 (OutT c) NoH c1992 (LoopH c pl) g' st' (rtRel (RelC c))) s' :=
    fun h ↦ back_go ret1965 h fun _ h ↦ s1965 hp he h
  have b1817 : ∀ {s s' : MachineState}, Back k c (OutT c) s "_RNvCs5fGHjzWXRav_7___rustc12___rust_alloc" c1817 (P1817 c pl) s' →
      Eventually (step1 Host.exe) (fun st' ↦ Refused k s st' ∨
        ∃ g', At2 k c.m0 2008 (OutT c) NoH c1992 (LoopH c pl) g' st' (rtRel (RelC c))) s' :=
    fun {s s'} h ↦ (eventually_reaches (back_go ret1817 h fun _ h ↦ s1817 hp he hraz hal hnull h)).bind fun s2 ⟨h2, hr⟩ ↦
      h2.elim (fun h ↦ .done _ (.inl h)) fun h' ↦ h'.elim
        (fun ⟨_, h3⟩ ↦ (thenRun (s1953 hp he h3) fun _ h ↦ z1965 (s1954 hp he hraz hal hnull h)).mono fun _ ↦ Or.imp_left (·.up (h.1.reaches.trans hr)))
        fun h3 ↦ (b1965 h3).mono fun _ ↦ Or.imp_left (·.up h.1.reaches)
  exact (eventually_reaches (s1765 hp he hra hal hnull hA)).bind fun _ ⟨h, hr⟩ ↦ h.elim
    (fun ⟨_, h⟩ ↦ (thenRun (s1780 hp he h) fun _ h ↦ (s1781 hp he hra hal hnull h).bind fun _ h ↦ b1817 h).mono fun _ ↦ Or.imp_left (·.up hr)) b1817

end

#guard_axioms s4_step

end ProverX64V3Clmul.KeccakGkr.Prove
