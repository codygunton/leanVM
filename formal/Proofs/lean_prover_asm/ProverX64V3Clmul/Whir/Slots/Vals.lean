module

public import ProverX64V3Clmul.KeccakGkr.RowsSums.Vals
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Eval

/-!
# The ghosts that an edge gives, by their symbolic values

- `valsC`, `accC`: the check that an edge's ghosts have given symbolic values (`valsC_get`, `valsC_same`, `accC_get`);
- `Acc`: twelve ghosts are the words of two unreduced sums;
- `isZero`: the code's test of a word against itself (`isZero_ev`); `mns`, `over`: the smaller of two words, and the test of a bound; `nv_shr32`, `nv_shl32`: shifts on 32 bits.
-/

namespace ProverX64V3Clmul.Whir.Slots

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.RowsSums (Sums accW nv_eq nv_lit nv_ite nv_lt nv_not num_eq)

@[expose] public section

/-- The ghosts from `b` on are the words of `s`. -/
def Acc (g : Nat → BitVec 64) (b : Nat) (s : Sums) : Prop := ∀ i < 12, g (b + i) = accW s i

/-- The ghosts of `l` get these values. -/
def valsC (σ : List (Nat × Sym)) (l : List (Nat × Sym)) : Bool := l.all fun p ↦ decide (sv σ p.1 = p.2)

/-- So do the twelve from `b` on. -/
def accC (σ : List (Nat × Sym)) (b : Nat) (f : Nat → Sym) : Bool := (List.range 12).all fun i ↦ decide (sv σ (b + i) = f i)

/-- The ghosts that an edge keeps. -/
def same (l : List Nat) : List (Nat × Sym) := l.map fun j ↦ (j, .var j)

/-- The word `a` is zero, by `test a, a`. -/
def isZero (a : Sym) : SBool := .cmp .eq .W64 (.bin .and .W64 a a) (.lit 0)

/-- The smaller of two words. -/
def mns (a b : Sym) : Sym := .ite (.cmp .ult .W64 a b) a b

/-- `a` is past `b`. -/
def over (a b : Sym) : SBool := .and (.not (.cmp .ult .W64 a b)) (.not (.cmp .eq .W64 a b))

end

public section

variable [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env}

theorem valsC_get {l : List (Nat × Sym)} (h : valsC σ l = true) {j : Nat} {s : Sym} (hm : (j, s) ∈ l) : gOf σ env j = s.eval env := by
  have := of_decide_eq_true (List.all_eq_true.mp h _ hm)
  unfold gOf
  rw [show sv σ j = s from this]

/-- A ghost that the edge keeps. -/
theorem valsC_same {l : List (Nat × Sym)} (h : valsC σ l = true) {j : Nat} (hm : (j, Sym.var j) ∈ l) : gOf σ env j = env.vars j := valsC_get h hm

theorem accC_get {b : Nat} {f : Nat → Sym} (h : accC σ b f = true) {i : Nat} (hi : i < 12) : gOf σ env (b + i) = (f i).eval env := by
  have := of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr hi))
  unfold gOf
  rw [this]

/-- The ghosts below `lo`, where the edge gives none, are kept. -/
theorem gOf_low {lo : Nat} (h : σ.all (fun p ↦ decide (lo ≤ p.1)) = true) {j : Nat} (hj : j < lo) : gOf σ env j = env.vars j := by
  have : sv σ j = .var j := by
    unfold sv
    rw [List.lookup_eq_none_iff.mpr fun p hp ↦ by
      have := of_decide_eq_true (List.all_eq_true.mp h p hp)
      have hne : j ≠ p.1 := by omega
      simpa using hne]
    rfl
  unfold gOf
  rw [this]; rfl

theorem isZero_ev {a : Sym} {v : Nat} (ha : a.eval env = BitVec.ofNat 64 v) (hv : v < 2 ^ 64) : (isZero a).eval env = decide (v = 0) := by
  refine nv_eq (x := v) (y := 0) ?_ (nv_lit 0) hv (by decide)
  show BinOp.apply .and .W64 (a.eval env) (a.eval env) = _
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self, ha]

/-- Two counts with one value have it as the smaller. -/
theorem mns_ev {a b : Sym} {v : Nat} (ha : a.eval env = BitVec.ofNat 64 v) (hb : b.eval env = BitVec.ofNat 64 v) (hv : v < 2 ^ 64) :
    (mns a b).eval env = BitVec.ofNat 64 v := (nv_ite (nv_lt ha hb hv hv) ha hb).trans (num_eq (ite_self _))

theorem over_ev {a b : Sym} {x y : Nat} (ha : a.eval env = BitVec.ofNat 64 x) (hb : b.eval env = BitVec.ofNat 64 y) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : x ≤ y) :
    (over a b).eval env = false := by
  show ((SBool.not (.cmp .ult .W64 a b)).eval env && (SBool.not (.cmp .eq .W64 a b)).eval env) = false
  rw [nv_not (nv_lt ha hb hx hy), nv_not (nv_eq ha hb hx hy), ← Bool.decide_and, decide_eq_false_iff_not]
  omega

theorem nv_shr32 {a : Sym} {x : Nat} (ha : a.eval env = BitVec.ofNat 64 x) (hx : x < 2 ^ 64) : (Sym.bin .shr .W32 a (.lit 1)).eval env = BitVec.ofNat 64 (x % 2 ^ 32 / 2) := by
  show BinOp.apply .shr .W32 (a.eval env) (BitVec.ofNat 64 1) = _
  simp only [BinOp.apply, low, ext, Width.bits, shiftCount_lit .W32 1 (by decide), ha]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.ushiftRight_eq, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

/-- A small number, shifted on 32 bits. -/
theorem nv_shl32 {a : Sym} {x n : Nat} (ha : a.eval env = BitVec.ofNat 64 x) (hx : x < 8) (hn : n < 8) : (Sym.bin .shl .W32 a (.lit n)).eval env = BitVec.ofNat 64 (x * 2 ^ n) := by
  show BinOp.apply .shl .W32 (a.eval env) (BitVec.ofNat 64 n) = _
  simp only [BinOp.apply, low, ext, Width.bits, shiftCount_lit .W32 n (show n < 32 by omega), ha]
  apply BitVec.eq_of_toNat_eq
  have h1 : x * 2 ^ n ≤ 7 * 2 ^ 7 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
  simp only [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show x < 2 ^ 32 by omega)]
  omega

end

end ProverX64V3Clmul.Whir.Slots
