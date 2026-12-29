module

public import Elf.X64.Sym.Lemmas
public import ProverX64V3Clmul.Pool.GPowers.Seed
public import ProverX64V3Clmul.Pool.Basic
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): the values of the largest count's loops

`bytecode_count.iter().max()` runs on vectors of `u32`: `vpmaxud` keeps the larger of two dwords, lane by lane. A 64-bit
lane holds two dwords; `mx` is the larger of the two.

- `pmaxS`, `rpS`, `dpS`, `redS`, `bcS`: the lanes as the walks name them (a maximum, `vpshufd`'s copies, the last fold,
  a broadcast), with their `mx`;
- `pm bc j`: the largest of the first `j` counts;
- `and_mask`: `andq` of an index with a mask of its bits from `t` on.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

@[expose] public section

/-- The larger of a lane's two dwords. -/
def mx (v : BitVec 64) : Nat := max (v.toNat % 2 ^ 32) (v.toNat / 2 ^ 32)

/-- The largest of the first `j` counts. -/
def pm (bc : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => max (pm bc j) (bc j)

/-- A lane's low and high dword. -/
def loS (x : Sym) : Sym := .un .trunc .W32 x
def bcHi (x : Sym) : Sym := .bin .shr .W64 x (.lit 32)

/-- The larger of two dwords. -/
def mxS (a b : Sym) : Sym := .ite (.cmp .ult .W32 a b) b a

/-- A lane from two dwords. -/
def packS (a b : Sym) : Sym := .bin .or .W64 (loS a) (.bin .shl .W64 b (.lit 32))

/-- `vpmaxud` of two lanes. -/
def pmaxS (a b : Sym) : Sym := packS (mxS (loS a) (loS b)) (mxS (bcHi a) (bcHi b))

/-- `vpshufd`'s copy of a lane, and of its high dword to both. -/
def rpS (x : Sym) : Sym := packS x (bcHi x)
def dpS (x : Sym) : Sym := packS (bcHi x) (bcHi x)

/-- The fold of two lanes into a dword. -/
def redS (a b : Sym) : Sym := loS (pmaxS (pmaxS a (rpS b)) (dpS (pmaxS a (rpS b))))

/-- A dword broadcast to a lane. -/
def bcS (x : Sym) : Sym := .bin .or .W64 x (.bin .shl .W64 x (.lit 32))

end

public section

/-! ## The largest of the first counts -/

theorem pm_mono {bc : Nat → Nat} {i j : Nat} (h : i ≤ j) : pm bc i ≤ pm bc j := by
  induction j with
  | zero => rw [Nat.le_zero.mp h]
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h1 | h1
    · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)
    · rw [show i = j + 1 by omega]

theorem pm_lt {bc : Nat → Nat} {B : Nat} (hB : 0 < B) : ∀ {j : Nat}, (∀ i < j, bc i < B) → pm bc j < B
  | 0, _ => hB
  | j + 1, h => by
    have h1 := pm_lt hB (j := j) fun i hi ↦ h i (by omega)
    have h2 := h j (by omega)
    show max _ _ < B
    omega

/-- Two more counts. -/
theorem pm_two {bc : Nat → Nat} (j : Nat) : pm bc (j + 2) = max (pm bc j) (max (bc j) (bc (j + 1))) := by
  show max (max (pm bc j) (bc j)) (bc (j + 1)) = _
  omega

theorem pm_congr {f h : Nat → Nat} : ∀ {k : Nat}, (∀ j < k, f j = h j) → pm f k = pm h k
  | 0, _ => rfl
  | k + 1, H => by
    show max _ _ = max _ _
    rw [pm_congr (k := k) fun j hj ↦ H j (by omega), H k (by omega)]

theorem pm_max (f h : Nat → Nat) : ∀ k, pm (fun j ↦ max (f j) (h j)) k = max (pm f k) (pm h k)
  | 0 => rfl
  | k + 1 => by
    show max (pm _ k) (max (f k) (h k)) = max (max (pm f k) (f k)) (max (pm h k) (h k))
    rw [pm_max f h k]
    omega

theorem pm_add (f : Nat → Nat) (s : Nat) : ∀ k, pm f (s + k) = max (pm f s) (pm (fun j ↦ f (s + j)) k)
  | 0 => (Nat.max_eq_left (Nat.zero_le _)).symm
  | k + 1 => by
    show max (pm f (s + k)) (f (s + k)) = max (pm f s) (max (pm _ k) (f (s + k)))
    rw [pm_add f s k]
    omega

theorem pm_pairs (f : Nat → Nat) : ∀ k, pm (fun j ↦ max (f (2 * j)) (f (2 * j + 1))) k = pm f (2 * k)
  | 0 => rfl
  | k + 1 => by
    show max (pm _ k) (max (f (2 * k)) (f (2 * k + 1))) = max (max (pm f (2 * k)) (f (2 * k))) (f (2 * k + 1))
    rw [pm_pairs f k]
    omega

theorem pm_const (a : Nat) : ∀ k, pm (fun _ ↦ a) (k + 1) = a
  | 0 => Nat.max_eq_right (Nat.zero_le _)
  | k + 1 => by
    show max (pm _ (k + 1)) a = a
    rw [pm_const a k, Nat.max_self]

/-! ## Dwords -/

section
variable [Kraken.Labels] {E : Env}

theorem loS_nat (x : Sym) : ((loS x).eval E).toNat = (x.eval E).toNat % 2 ^ 32 := by
  show (ext .W32 (low .W32 (x.eval E))).toNat = _
  rw [toNat_ext, toNat_low]

omit [Kraken.Labels] in
/-- `cmp`/`jb` on 64 bits. -/
theorem ult64 (x y : BitVec 64) : CmpOp.apply .ult .W64 x y = decide (x.toNat < y.toNat) := by
  show (low .W64 x).ult (low .W64 y) = _
  rw [low_W64, low_W64]
  rfl

omit [Kraken.Labels] in
theorem shift32 : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := by decide

theorem bcHi_nat (x : Sym) : ((bcHi x).eval E).toNat = (x.eval E).toNat / 2 ^ 32 := by
  show (BinOp.apply .shr .W64 (x.eval E) (BitVec.ofNat 64 32)).toNat = _
  simp only [BinOp.apply, shift32, low_W64, ext_W64]
  show (x.eval E >>> 32).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem mxS_nat {a b : Sym} (ha : (a.eval E).toNat < 2 ^ 32) (hb : (b.eval E).toNat < 2 ^ 32) :
    ((mxS a b).eval E).toNat = max (a.eval E).toNat (b.eval E).toNat := by
  have hc : CmpOp.apply .ult .W32 (a.eval E) (b.eval E) = decide ((a.eval E).toNat < (b.eval E).toNat) := by
    show (low .W32 (a.eval E)).ult (low .W32 (b.eval E)) = _
    unfold BitVec.ult
    rw [toNat_low, toNat_low, show Width.W32.bits = 32 from rfl, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  show (if CmpOp.apply .ult .W32 (a.eval E) (b.eval E) then b.eval E else a.eval E).toNat = _
  rw [hc]
  by_cases h : (a.eval E).toNat < (b.eval E).toNat
  · rw [decide_eq_true h, ite_eq_left rfl]
    omega
  · rw [decide_eq_false h, ite_eq_right (by decide)]
    omega

omit [Kraken.Labels] in
/-- A dword and another 32 bits up. -/
theorem or_shl {x y : BitVec 64} (hx : x.toNat < 2 ^ 32) (hy : y.toNat < 2 ^ 32) :
    (BinOp.apply .or .W64 x (BinOp.apply .shl .W64 y (BitVec.ofNat 64 32))).toNat = x.toNat + 2 ^ 32 * y.toNat := by
  simp only [BinOp.apply, shift32, low_W64, ext_W64]
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.or_comm,
    Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hx]
  omega

theorem packS_nat {a b : Sym} (hb : (b.eval E).toNat < 2 ^ 32) :
    ((packS a b).eval E).toNat = (a.eval E).toNat % 2 ^ 32 + 2 ^ 32 * (b.eval E).toNat := by
  have h := loS_nat (E := E) a
  show (BinOp.apply .or .W64 ((loS a).eval E) (BinOp.apply .shl .W64 (b.eval E) (BitVec.ofNat 64 32))).toNat = _
  rw [or_shl (by omega) hb, h]

omit [Kraken.Labels] in
/-- A lane's halves are dwords. -/
theorem hi_lt (v : BitVec 64) : v.toNat / 2 ^ 32 < 2 ^ 32 := by
  have := v.isLt
  omega

omit [Kraken.Labels] in
theorem mx_lt (v : BitVec 64) : mx v < 2 ^ 32 := by
  have := hi_lt v
  unfold mx
  omega

omit [Kraken.Labels] in
/-- The `mx` of a lane made of two dwords. -/
theorem mx_of {v : BitVec 64} {a b : Nat} (ha : a < 2 ^ 32) (h : v.toNat = a + 2 ^ 32 * b) : mx v = max a b := by
  unfold mx
  rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt ha,
    Nat.zero_add]

theorem pmaxS_nat (a b : Sym) : ((pmaxS a b).eval E).toNat =
    max ((a.eval E).toNat % 2 ^ 32) ((b.eval E).toNat % 2 ^ 32) +
      2 ^ 32 * max ((a.eval E).toNat / 2 ^ 32) ((b.eval E).toNat / 2 ^ 32) := by
  have a1 := loS_nat (E := E) a
  have b1 := loS_nat (E := E) b
  have a2 := bcHi_nat (E := E) a
  have b2 := bcHi_nat (E := E) b
  have ha := hi_lt (a.eval E)
  have hb := hi_lt (b.eval E)
  have h1 := mxS_nat (E := E) (a := loS a) (b := loS b) (by omega) (by omega)
  have h2 := mxS_nat (E := E) (a := bcHi a) (b := bcHi b) (by omega) (by omega)
  unfold pmaxS
  rw [packS_nat (by omega), h1, h2, a1, b1, a2, b2, Nat.mod_eq_of_lt (by omega)]

theorem mx_pmaxS (a b : Sym) : mx ((pmaxS a b).eval E) = max (mx (a.eval E)) (mx (b.eval E)) := by
  rw [mx_of (by omega) (pmaxS_nat a b)]
  unfold mx
  omega

theorem mx_rpS (x : Sym) : mx ((rpS x).eval E) = mx (x.eval E) := by
  have h := bcHi_nat (E := E) x
  have hx := hi_lt (x.eval E)
  unfold rpS
  rw [mx_of (by omega) (packS_nat (by omega)), h]
  rfl

theorem redS_nat (a b : Sym) : ((redS a b).eval E).toNat = max (mx (a.eval E)) (mx (b.eval E)) := by
  have hP := mx_pmaxS (E := E) a (rpS b)
  rw [mx_rpS] at hP
  generalize hp : pmaxS a (rpS b) = P at hP
  have h := bcHi_nat (E := E) P
  have hx := hi_lt (P.eval E)
  have hd : ((dpS P).eval E).toNat = (P.eval E).toNat / 2 ^ 32 + 2 ^ 32 * ((P.eval E).toNat / 2 ^ 32) := by
    unfold dpS
    rw [packS_nat (by omega), h, Nat.mod_eq_of_lt hx]
  unfold redS
  rw [hp, loS_nat, pmaxS_nat, hd, ← hP]
  unfold mx
  omega

theorem mx_bcS {x : Sym} (hx : (x.eval E).toNat < 2 ^ 32) : mx ((bcS x).eval E) = (x.eval E).toNat := by
  have h := or_shl hx hx
  show mx (BinOp.apply .or .W64 (x.eval E) (BinOp.apply .shl .W64 (x.eval E) (BitVec.ofNat 64 32))) = _
  rw [mx_of hx h, Nat.max_self]

/-- **`cmov`'s larger dword** (2846). -/
theorem cmovS_nat {a b : Sym} (ha : (a.eval E).toNat < 2 ^ 32) (hb : (b.eval E).toNat < 2 ^ 32) :
    ((Sym.ite (.and (.not (.cmp .ult .W32 a b)) (.not (.cmp .eq .W32 a b))) a b).eval E).toNat =
      max (a.eval E).toNat (b.eval E).toNat := by
  have h1 : CmpOp.apply .ult .W32 (a.eval E) (b.eval E) = decide ((a.eval E).toNat < (b.eval E).toNat) := by
    show (low .W32 (a.eval E)).ult (low .W32 (b.eval E)) = _
    unfold BitVec.ult
    rw [toNat_low, toNat_low, show Width.W32.bits = 32 from rfl, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  have h2 : CmpOp.apply .eq .W32 (a.eval E) (b.eval E) = decide ((a.eval E).toNat = (b.eval E).toNat) := by
    show (low .W32 (a.eval E) == low .W32 (b.eval E)) = _
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, toNat_low, toNat_low,
      show Width.W32.bits = 32 from rfl, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  show (if (!CmpOp.apply .ult .W32 (a.eval E) (b.eval E) && !CmpOp.apply .eq .W32 (a.eval E) (b.eval E)) = true then
    a.eval E else b.eval E).toNat = _
  rw [h1, h2]
  by_cases h : (a.eval E).toNat ≤ (b.eval E).toNat
  · rw [ite_eq_right]
    · omega
    · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_and, Decidable.not_not]
      omega
  · rw [ite_eq_left]
    · omega
    · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      omega

end

/-! ## Loads -/

/-- **A lane loaded from two dwords.** -/
theorem mx_load [Kraken.Labels] {env : Env} {r o : Nat} {a b : Nat} (h1 : WordAt env.mem0 (env.base r + BitVec.ofNat 64 o) 4 a)
    (h2 : WordAt env.mem0 (env.base r + BitVec.ofNat 64 (o + 4)) 4 b) : mx (env.load r o 8) = max a b := by
  have hs := ProverX64V3Clmul.Pool.GPowers.wordOf_add env.mem0 (env.base r + BitVec.ofNat 64 o) 4 4
  rw [addr_add, h1.2, h2.2] at hs
  have l1 := ProverX64V3Clmul.Pool.GPowers.wordOf_lt env.mem0 (env.base r + BitVec.ofNat 64 o) 4
  have l2 := ProverX64V3Clmul.Pool.GPowers.wordOf_lt env.mem0 (env.base r + BitVec.ofNat 64 (o + 4)) 4
  rw [h1.2] at l1
  rw [h2.2] at l2
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf]
  refine mx_of (by omega) ?_
  rw [BitVec.toNat_ofNat, show (8 : Nat) = 4 + 4 from rfl, hs, Nat.mod_eq_of_lt (by omega)]
  norm_num

theorem load4 [Kraken.Labels] {env : Env} {r o a : Nat} (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 o) 4 a) :
    (env.load r o 4).toNat = a ∧ a < 2 ^ 32 := by
  have l1 := ProverX64V3Clmul.Pool.GPowers.wordOf_lt env.mem0 (env.base r + BitVec.ofNat 64 o) 4
  rw [h.2] at l1
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf, h.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl, by omega⟩

/-! ## The indices -/

/-- **The mask of the bits `t` to 61** on an index with bit 62 added. -/
theorem and_mask {n t : Nat} (hn : n < 2 ^ 62) (ht : t ≤ 62) :
    (n + 2 ^ 62) &&& (2 ^ 62 - 2 ^ t) = n / 2 ^ t * 2 ^ t := by
  have e1 : 2 ^ 62 - 2 ^ t = (2 ^ (62 - t) - 1) <<< t := by
    rw [Nat.shiftLeft_eq, Nat.sub_mul, ← Nat.pow_add, Nat.sub_add_cancel ht, Nat.one_mul]
  have e2 : n / 2 ^ t * 2 ^ t = (n >>> t) <<< t := by rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  rw [e1, e2]
  refine Nat.eq_of_testBit_eq fun i ↦ ?_
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases h4 : t ≤ i
  · rw [show t + (i - t) = i by omega, decide_eq_true (show i ≥ t from h4), Bool.true_and, Bool.true_and]
    by_cases h : i - t < 62 - t
    · rw [decide_eq_true h, Bool.and_true, Nat.add_comm, Nat.testBit_two_pow_add_gt (by omega)]
    · rw [decide_eq_false h, Bool.and_false]
      exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))).symm
  · rw [decide_eq_false (show ¬ i ≥ t from h4), Bool.false_and, Bool.false_and, Bool.and_false]

/-- `testb $28`: with no whole four past the last whole 32, zero. -/
theorem and28 {n : Nat} (h : n % 32 < 4) : n % 256 &&& 28 = 0 := by
  have key : ∀ r < 256, r % 32 < 4 → r &&& 28 = 0 := by decide +kernel
  exact key _ (Nat.mod_lt _ (by decide)) (by omega)

/-- `bzhiq` with the count 62 in the low byte of a register. -/
theorem bzhi62 {x y : BitVec 64} {n : Nat} (hn : n < 2 ^ 62) (hx : x.toNat = n + 2 ^ 62) :
    BinOp.apply .bzhi .W64 x (BinOp.apply .merge .W8 y (BitVec.ofNat 64 62)) = BitVec.ofNat 64 n := by
  have h62 : (low .W8 (BinOp.apply .merge .W8 y (BitVec.ofNat 64 62))).toNat = 62 := by
    rw [toNat_low]
    show (y.replaceLow (low .W8 (BitVec.ofNat 64 62))).toNat % 2 ^ 8 = 62
    simp only [BitVec.replaceLow, BitVec.drop, BitVec.toNat_setWidth]
    change ((BitVec.extractLsb' 8 (64 - 8) y) ++ (low .W8 (BitVec.ofNat 64 62))).toNat % 2 ^ 64 % 2 ^ 8 = 62
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (low .W8 (BitVec.ofNat 64 62)).isLt, Nat.shiftLeft_eq,
      show (low .W8 (BitVec.ofNat 64 62)).toNat = 62 by decide, show Width.W8.bits = 8 from rfl]
    omega
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply] at h62 ⊢
  rw [toNat_ext, BitVec.toNat_setWidth, BitVec.toNat_setWidth, h62, low_W64, hx, BitVec.toNat_ofNat,
    show Width.W64.bits = 64 from rfl]
  omega

end

end ProverX64V3Clmul.Execute.ExecOnce
