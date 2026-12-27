module

public import ProverX64V3Clmul.Ntt.Transform.Plan3
public import ProverX64V3Clmul.Ntt.Transform.TransposeWalks
public import ProverAsm.Model.Ntt.Drivers.Source
import all Elf.X64.Sym.Div
import ProverAsm.Heavy

/-!
# The numbers of the transpose's setup

`Setup`: what the setup from `c196r` reads, in numbers, with the bounds that its asserts need. From it come the values
of the walks' terms (`Setup.tile_eval`), and the ghosts of the closure at the call (`Tlm`, `Setup.tlm`).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Model.Ntt (tileRows)
open ProverAsm.Commit.X64.Keep (sub_nat)

set_option Elab.async false

@[expose] public section

/-! ## 64-bit operations on small values -/

theorem and63_table : ∀ x < 64, BinOp.apply .and .W32 (BitVec.ofNat 64 x) (BitVec.ofNat 64 63) = BitVec.ofNat 64 x := by
  decide +kernel

theorem shiftCount_table : ∀ x < 64, shiftCount .W64 (BitVec.ofNat 64 x) = x := by
  decide +kernel

/-- `a << m` of a value that does not overflow. -/
theorem shl_nat {a m : Nat} (hm : m < 64) (h : a * 2 ^ m < 2 ^ 64) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 m) = BitVec.ofNat 64 (a * 2 ^ m) := by
  simp only [BinOp.apply, low_W64, ext_W64, shiftCount_table m hm]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (show a < 2 ^ 64 from lt_of_le_of_lt (Nat.le_mul_of_pos_right a (Nat.two_pow_pos m)) h)]

/-- `a * b` of values whose product does not overflow. -/
theorem mul_nat {a b : Nat} :
    BinOp.apply .mul .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a * b) := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_mul]

/-- `a + (2^64 - 1)`, from `a ≥ 1`, is `a - 1`. -/
theorem add_m1 {a : Nat} (h1 : 1 ≤ a) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 18446744073709551615) = BitVec.ofNat 64 (a - 1) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show BitVec.ofNat 64 18446744073709551615 = -BitVec.ofNat 64 1 by decide, ← BitVec.sub_eq_add_neg,
    BitVec.ofNat_sub_ofNat_of_le _ _ (by decide) h1]

/-- `q - (2^64 - 1) - 1`, R14's task count from a quotient `q` and a zero remainder, is `q`. -/
theorem r14_nat (q : BitVec 64) :
    BinOp.apply .sub .W64 (BinOp.apply .sub .W64 q (BitVec.ofNat 64 18446744073709551615)) (BitVec.ofNat 64 1) = q := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show BitVec.ofNat 64 18446744073709551615 = -BitVec.ofNat 64 1 by decide, BitVec.sub_neg,
    BitVec.add_sub_cancel]

/-- A power of two below `2^m` has no bit in common with `2^m`. -/
theorem pred_and_pow {a m : Nat} (h : a ≤ m) : (2 ^ a - 1) &&& 2 ^ m = 0 := by
  rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 h)

/-- `2^63 >> clz(q)`, `q` a 16-bit value zero-extended, is `2^log2 q`. -/
theorem pp_eval {v : BitVec 64} {q : Nat} (hq : (low .W16 v).toNat = q) (h0 : 0 < q) :
    BinOp.apply .shr .W64 (BitVec.ofNat 64 9223372036854775808)
      (UnOp.apply .clz .W64 (UnOp.apply (.zext .W16) .W32 v)) = BitVec.ofNat 64 (2 ^ Nat.log2 q) := by
  have hq16 : q < 2 ^ 16 := hq ▸ (low .W16 v).isLt
  have hz : (UnOp.apply (.zext .W16) .W32 v).toNat = q := by
    simp only [UnOp.apply, ext, BitVec.toNat_setWidth, hq, show Width.W32.bits = 32 from rfl]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hz0 : UnOp.apply (.zext .W16) .W32 v ≠ 0#64 := fun h => by rw [h] at hz; simp at hz; omega
  have hl : Nat.log2 q < 16 := (Nat.log2_lt (by omega)).mpr hq16
  have hc : (UnOp.apply .clz .W64 (UnOp.apply (.zext .W16) .W32 v)).toNat = 63 - Nat.log2 q := by
    rw [show UnOp.apply .clz .W64 (UnOp.apply (.zext .W16) .W32 v) = (UnOp.apply (.zext .W16) .W32 v).clz by
      simp only [UnOp.apply, low_W64, ext_W64]]
    rw [ProverAsm.Commit.X64.Keep.clz_toNat hz0, hz]
  have hs : shiftCount .W64 (UnOp.apply .clz .W64 (UnOp.apply (.zext .W16) .W32 v)) = 63 - Nat.log2 q := by
    rw [← shiftCount_table _ (show 63 - Nat.log2 q < 64 by omega), ← hc, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  simp only [BinOp.apply, low_W64, ext_W64, hs]
  apply BitVec.eq_of_toNat_eq
  rw [show ∀ (x : BitVec 64) (n : Nat), (x.ushiftRight n).toNat = x.toNat >>> n from fun _ _ => rfl,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    show (9223372036854775808 : Nat) % 2 ^ 64 = 2 ^ (Nat.log2 q + (63 - Nat.log2 q)) by
      rw [show Nat.log2 q + (63 - Nat.log2 q) = 63 by omega]; rfl,
    Nat.pow_add, Nat.mul_div_cancel _ (Nat.two_pow_pos _),
    Nat.mod_eq_of_lt (show 2 ^ Nat.log2 q < 2 ^ 64 from Nat.pow_lt_pow_right (by decide) (by omega))]

/-! ## The tile -/

/-- **`transpose_lane_major`'s tile** on rows of `n ≤ 4096` words and `2^m` rows: a power of two `2^a`, `a ≤ m`,
at most `4096` words. -/
theorem tile_pow {n m : Nat} (hn0 : 0 < n) (hn : n ≤ 4096) :
    ∃ a, ProverAsm.Model.Ntt.tileRows n (2 ^ m) = 2 ^ a ∧ a ≤ m ∧ 2 ^ a * n ≤ 4096 := by
  have hq : 0 < 4096 / n := Nat.div_pos hn hn0
  have hl : 2 ^ Nat.log2 (4096 / n) ≤ 4096 / n := Nat.log2_self_le (by omega)
  have hqn : 4096 / n * n ≤ 4096 := Nat.div_mul_le_self 4096 n
  unfold ProverAsm.Model.Ntt.tileRows
  rcases Nat.le_total (Nat.log2 (4096 / n)) m with h | h
  · refine ⟨Nat.log2 (4096 / n), Nat.min_eq_left (Nat.pow_le_pow_right (by decide) h), h, ?_⟩
    exact le_trans (Nat.mul_le_mul_right n hl) hqn
  · refine ⟨m, Nat.min_eq_right (Nat.pow_le_pow_right (by decide) h), le_refl m, ?_⟩
    exact le_trans (Nat.mul_le_mul_right n (le_trans (Nat.pow_le_pow_right (by decide) h) hl)) hqn

/-- A byte merged into the low half of a word: its low half. -/
theorem low16_replaceLow (x : BitVec 64) (v : BitVec 16) : low .W16 (x.replaceLow v) = v := by
  show (x.replaceLow v).setWidth 16 = v
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.replaceLow, BitVec.drop, hi, show i < 64 by omega]
  rw [BitVec.getElem_append]
  simp [hi]

/-- `x = y`, by their numbers. -/
theorem cmp_eq_nat (x y : BitVec 64) : CmpOp.apply .eq .W64 x y = decide (x.toNat = y.toNat) := by
  rw [cmp_eq]
  simp [BitVec.toNat_eq]

/-- The number of a small value. -/
theorem toNat_small {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

/-- `4096` in the low half-word: its number. -/
theorem merge_low (x : BitVec 64) : (low .W16 (BinOp.apply .merge .W16 x (BitVec.ofNat 64 4096))).toNat = 4096 := by
  show (low .W16 (x.replaceLow (low .W16 (BitVec.ofNat 64 4096)))).toNat = 4096
  rw [low16_replaceLow]
  rfl

/-- 233's dividend, DX:AX: `4096`. -/
theorem merge_div (x : BitVec 64) :
    divwN (BinOp.apply .merge .W16 x (BitVec.ofNat 64 4096)) (BitVec.ofNat 64 0) = 4096 :=
  (congrArg (fun y => (low .W16 (BitVec.ofNat 64 0)).toNat * 2 ^ 16 + y) (merge_low x)).trans rfl

/-- R14 from a division's quotient `x` and a zero remainder. -/
theorem r14_eval [Kraken.Labels] {E : Env} {q r : Sym} {x : BitVec 64} (hq : q.eval E = x)
    (hr : r.eval E = BitVec.ofNat 64 0) : (r14S q r).eval E = x := by
  simp only [r14S, Sym.eval, SBool.eval, hq, hr]
  rw [show CmpOp.apply .ult .W64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 1) = true from rfl]
  simp only [↓reduceIte]
  exact r14_nat x

/-! ## The setup's numbers -/

/-- **What the setup reads** in the environment `E`: `log_d` `N`, `start` `s`, rows of `n` words, `nl` lanes, a message
of `len` words at `p`, the window's words at `w`, a tile of `2^a` rows. The window is the domain. The ghosts `56` to
`61` are the divisions' results. -/
structure Setup (E : Env) (N s n nl len a : Nat) (w p : BitVec 64) : Prop where
  sN : s ≤ N
  N63 : N ≤ 63
  n0 : 0 < n
  n4 : n ≤ 4096
  nl0 : 0 < nl
  nln : nl ≤ n
  lenE : len = nl * 2 ^ (N - s)
  lenlt : len < 2 ^ 64
  win : 2 ^ N * n < 2 ^ 64
  tile : tileRows n (2 ^ (N - s)) = 2 ^ a
  aN : a ≤ N - s
  chunk : 2 ^ a * n ≤ 4096
  v2 : E.vars 2 = BitVec.ofNat 64 s
  v21 : E.vars 21 = BitVec.ofNat 64 N
  v28 : E.vars 28 = BitVec.ofNat 64 (2 ^ N)
  v39 : E.vars 39 = BitVec.ofNat 64 (2 ^ N * n)
  w0 : E.load 1 0 8 = w
  w16 : E.load 1 16 8 = BitVec.ofNat 64 n
  s8 : E.load 3 8 8 = p
  s16 : E.load 3 16 8 = BitVec.ofNat 64 len
  s24 : E.load 3 24 8 = BitVec.ofNat 64 nl
  v56 : E.vars 56 = (BinOp.apply .merge .W16 (BitVec.ofNat 64 (nl * 2 ^ (N - s)))
    (BitVec.ofNat 64 4096)).replaceLow (BitVec.ofNat 16 (4096 / n))
  v57 : E.vars 57 = (BitVec.ofNat 64 0).replaceLow (BitVec.ofNat 16 (4096 % n))
  v58 : E.vars 58 = BitVec.ofNat 64 (2 ^ (N - s) / 2 ^ a)
  v59 : E.vars 59 = BitVec.ofNat 64 0
  v60 : E.vars 60 = BitVec.ofNat 64 (2 ^ (N - s) / 2 ^ a)
  v61 : E.vars 61 = BitVec.ofNat 64 0

/-- **The closure's values at the call** (`tlmWords`' ghosts), on rows of `n` words, `nl` lanes, `2^m` rows, a message
of `len` words at `p`, the window's words at `w`; the task count (ghost `31`). -/
structure Tlm (g : Nat → BitVec 64) (n nl m len : Nat) (w p : BitVec 64) : Prop where
  pad : (g 62).toNat = n - nl
  tile : (g 63).toNat = tileRows n (2 ^ m)
  stream : g 64 = if n * 2 ^ m < 8388608 then 0#64 else 1#64
  rows : (g 65).toNat = 2 ^ m
  out : g 66 = w
  chunk : (g 67).toNat = tileRows n (2 ^ m) * n
  words : (g 68).toNat = n * 2 ^ m
  msg : g 69 = p
  msgLen : (g 78).toNat = len
  row : (g 79).toNat = n
  tasks : (g 31).toNat = 2 ^ m / tileRows n (2 ^ m)

namespace Setup

variable {E : Env} {N s n nl len a : Nat} {w p : BitVec 64} (h : Setup E N s n nl len a w p)
include h

theorem m63 : N - s < 64 := by
  have := h.N63
  omega

theorem rows_lt : 2 ^ (N - s) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) h.m63

theorem dom_lt : 2 ^ N < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_of_le h.N63)

omit h in
theorem rows_le : 2 ^ (N - s) ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) (Nat.sub_le N s)

omit h in
/-- The transpose's slice is in the window. -/
theorem slice_le (_ : Setup E N s n nl len a w p) : n * 2 ^ (N - s) ≤ 2 ^ N * n :=
  Nat.le_trans (Nat.le_of_eq (Nat.mul_comm _ _)) (Nat.mul_le_mul_right n (rows_le (N := N) (s := s)))

theorem slice_lt : n * 2 ^ (N - s) < 2 ^ 64 := Nat.lt_of_le_of_lt h.slice_le h.win

theorem lanes_lt : nl * 2 ^ (N - s) < 2 ^ 64 := h.lenE ▸ h.lenlt

theorem num_lt : n < 2 ^ 64 := Nat.lt_of_le_of_lt h.n4 (by decide)

theorem a_sub : BinOp.apply .sub .W64 (BitVec.ofNat 64 N) (BitVec.ofNat 64 s) = BitVec.ofNat 64 (N - s) :=
  sub_nat h.sN (Nat.lt_of_le_of_lt h.N63 (by decide))

theorem a_and : BinOp.apply .and .W32 (BitVec.ofNat 64 (N - s)) (BitVec.ofNat 64 63) = BitVec.ofNat 64 (N - s) :=
  and63_table _ h.m63

theorem a_rows : BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 (N - s)) =
    BitVec.ofNat 64 (2 ^ (N - s)) := by
  rw [shl_nat h.m63 (by rw [Nat.one_mul]; exact h.rows_lt), Nat.one_mul]

theorem a_dom : BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 N) = BitVec.ofNat 64 (2 ^ N) := by
  rw [shl_nat (Nat.lt_succ_of_le h.N63) (by rw [Nat.one_mul]; exact h.dom_lt), Nat.one_mul]

theorem a_nm : BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 (N - s)) =
    BitVec.ofNat 64 (n * 2 ^ (N - s)) :=
  shl_nat h.m63 h.slice_lt

theorem a_lm : BinOp.apply .shl .W64 (BitVec.ofNat 64 nl) (BitVec.ofNat 64 (N - s)) =
    BitVec.ofNat 64 (nl * 2 ^ (N - s)) :=
  shl_nat h.m63 h.lanes_lt

/-- `4096 / n` is not zero, and `233` leaves it in AX. -/
theorem low56 : 0 < 4096 / n ∧ (low .W16 (E.vars 56)).toNat = 4096 / n := by
  refine ⟨Nat.div_pos h.n4 h.n0, ?_⟩
  rw [h.v56, low16_replaceLow, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by decide))

/-- The largest power of two up to `4096 / n` is below `2^64`. -/
theorem pp_lt : 2 ^ Nat.log2 (4096 / n) < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_trans (Nat.log2_self_le (Nat.ne_of_gt h.low56.1)) (Nat.div_le_self _ _)) (by decide)

theorem a_pp : BinOp.apply .shr .W64 (BitVec.ofNat 64 9223372036854775808)
    (UnOp.apply .clz .W64 (UnOp.apply (.zext .W16) .W32 (E.vars 56))) =
      BitVec.ofNat 64 (2 ^ Nat.log2 (4096 / n)) :=
  pp_eval h.low56.2 h.low56.1

/-- The tile, as the code takes it. -/
theorem tile_min : min (2 ^ Nat.log2 (4096 / n)) (2 ^ (N - s)) = 2 ^ a := h.tile

theorem tile0 : 0 < 2 ^ a * n := Nat.mul_pos (Nat.two_pow_pos a) h.n0

theorem tile_lt : 2 ^ a < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_mul_of_pos_right _ h.n0) h.chunk) (by decide)

/-- The tasks: the output's words by a tile's. -/
theorem quot : n * 2 ^ (N - s) / (2 ^ a * n) = 2 ^ (N - s) / 2 ^ a := by
  rw [Nat.mul_comm (2 ^ a) n, Nat.mul_div_mul_left _ _ h.n0]

theorem rem : n * 2 ^ (N - s) % (2 ^ a * n) = 0 := by
  rw [Nat.mul_comm (2 ^ a) n, Nat.mul_mod_mul_left, Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 h.aN), Nat.mul_zero]

/-! ## The terms' values -/

variable [Kraken.Labels]

theorem m_eval : mS.eval E = BitVec.ofNat 64 (N - s) := by
  simp only [mS, Sym.eval, h.v21, h.v2, h.a_sub, h.a_and]

theorem rows_eval : rowsS.eval E = BitVec.ofNat 64 (2 ^ (N - s)) := by
  simp only [rowsS, Sym.eval, h.m_eval, h.a_rows]

theorem tile_eval : tileS.eval E = BitVec.ofNat 64 (2 ^ a) := by
  have hmin := h.tile_min
  have hpp : ppS.eval E = BitVec.ofNat 64 (2 ^ Nat.log2 (4096 / n)) := by
    simp only [ppS, Sym.eval, h.a_pp]
  simp only [tileS, Sym.eval, SBool.eval, h.rows_eval, hpp, cmp_ult, toNat_small h.rows_lt, toNat_small h.pp_lt]
  by_cases hlt : 2 ^ (N - s) < 2 ^ Nat.log2 (4096 / n)
  · rw [ite_eq_left (decide_eq_true hlt), ← hmin, Nat.min_eq_right (Nat.le_of_lt hlt)]
  · rw [ite_eq_right (mt of_decide_eq_true hlt), ← hmin,
      Nat.min_eq_left (Nat.le_of_not_lt hlt)]

theorem words_eval : (Sym.bin .shl .W64 (.load 1 16 8) mS).eval E = BitVec.ofNat 64 (n * 2 ^ (N - s)) := by
  simp only [Sym.eval, h.m_eval, h.w16, h.a_nm]

theorem chunk_eval : (Sym.bin .mul .W64 tileS (.load 1 16 8)).eval E = BitVec.ofNat 64 (2 ^ a * n) := by
  simp only [Sym.eval, h.tile_eval, h.w16, mul_nat]

theorem stream_eval : streamS.eval E = if n * 2 ^ (N - s) < 8388608 then 0#64 else 1#64 := by
  have hw : BinOp.apply .shl .W64 (E.load 1 16 8) (mS.eval E) = BitVec.ofNat 64 (n * 2 ^ (N - s)) := h.words_eval
  simp only [streamS, Sym.eval, SBool.eval, hw, cmp_ult, toNat_small h.slice_lt,
    toNat_small (show 8388608 < 2 ^ 64 by decide)]
  by_cases hlt : n * 2 ^ (N - s) < 8388608
  · simp [hlt]
  · simp [hlt]

/-- **The closure's values at the call**, for ghosts that the edge into `c290` gives. -/
theorem tlm {q r : Sym} (hr : (r14S q r).eval E = BitVec.ofNat 64 (2 ^ (N - s) / 2 ^ a)) {g : Nat → BitVec 64}
    (hg : ∀ j, g j = (sv (σ290v (r14S q r)) j).eval E) : Tlm g n nl (N - s) len w p where
  pad := by
    rw [hg 62]
    change (BinOp.apply .sub .W64 (E.load 1 16 8) (E.load 3 24 8)).toNat = _
    rw [h.w16, h.s24, sub_nat h.nln h.num_lt]
    exact toNat_small (Nat.lt_of_le_of_lt (Nat.sub_le n nl) h.num_lt)
  tile := by
    rw [hg 63, h.tile]
    change (tileS.eval E).toNat = _
    rw [h.tile_eval]
    exact toNat_small h.tile_lt
  stream := (hg 64).trans h.stream_eval
  rows := by
    rw [hg 65]
    change (rowsS.eval E).toNat = _
    rw [h.rows_eval]
    exact toNat_small h.rows_lt
  out := (hg 66).trans h.w0
  chunk := by
    rw [hg 67, h.tile]
    change ((Sym.bin .mul .W64 tileS (.load 1 16 8)).eval E).toNat = _
    rw [h.chunk_eval]
    exact toNat_small (Nat.lt_of_le_of_lt h.chunk (by decide))
  words := by
    rw [hg 68]
    change ((Sym.bin .shl .W64 (.load 1 16 8) mS).eval E).toNat = _
    rw [h.words_eval]
    exact toNat_small h.slice_lt
  msg := (hg 69).trans h.s8
  msgLen := by
    rw [hg 78]
    change (E.load 3 16 8).toNat = _
    rw [h.s16]
    exact toNat_small h.lenlt
  row := by
    rw [hg 79]
    change (E.load 1 16 8).toNat = _
    rw [h.w16]
    exact toNat_small h.num_lt
  tasks := by
    rw [hg 31, h.tile]
    change ((r14S q r).eval E).toNat = _
    rw [hr]
    exact toNat_small (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h.rows_lt)

end Setup

end

end ProverX64V3Clmul.Ntt.Transform
