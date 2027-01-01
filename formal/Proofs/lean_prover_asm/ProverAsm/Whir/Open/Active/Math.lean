module

public import ProverAsm.Whir.Open.Checks.Spec
public import ProverAsm.Contract.Whir.OpenTerms
public import ProverAsm.Bus.X64.LayoutTables.Kit
import ProverAsm.Bus.X64.BalanceCallees.FoldHalves.Inv
import NativeProver.Transcript.Bytes
import ProverAsm.Heavy

/-!
# The claims' ranges and the patterns' active blocks: what the loops compute

- `and63`, `shl_lit`, `neg_and`, `and8`, `sub_lit`: the code's arithmetic on sizes.
- `First`, `Last`: what the two searches of a claim's range find. `rangeOf_eq`: the range from them.
- `zero_test`: three loads that are zero are an element that is zero.
-/

namespace ProverAsm.Whir.Open

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Contract.Whir ProverAsm.Model.Whir.StackOpen
open ProverAsm.Statement.Whir (EsAt)
open ProverAsm.Whir.Open.Checks
open LeanVM.Parameters

public section

/-! ## Sizes -/

theorem sub_lit {x y : Nat} (h : y ≤ x) : BinOp.sub.apply .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = BitVec.ofNat 64 (x - y) := by
  show ext .W64 (low .W64 _ - low .W64 _) = _
  rw [ext64, low64, low64]
  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, Nat.add_comm, BitVec.ofNat_add, BitVec.add_sub_cancel]

/-- A count below 64, as a shift takes it. -/
theorem and63 : ∀ n : Fin 64, BinOp.and.apply .W32 (BitVec.ofNat 64 n.val) (BitVec.ofNat 64 63) = BitVec.ofNat 64 n.val ∧ shiftCount .W64 (BitVec.ofNat 64 n.val) = n.val := by decide +kernel

theorem shl_lit (x : Nat) {n : Nat} (hn : n < 64) : BinOp.shl.apply .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 n) = BitVec.ofNat 64 (x * 2 ^ n) := by
  show ext .W64 (low .W64 _ <<< shiftCount .W64 _) = _
  rw [ext64, low64, (and63 ⟨n, hn⟩).2]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]

/-- The largest multiple of `8` up to `x`. -/
theorem and8 {x : Nat} (hx : x < 2 ^ 64) : BinOp.and.apply .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 18446744073709551608) = BitVec.ofNat 64 (x / 8 * 8) := by
  show ext .W64 (low .W64 _ &&& low .W64 _) = _
  rw [ext64, low64, low64]
  apply BitVec.eq_of_toNat_eq
  have h : x / 8 * 8 ≤ x := Nat.div_mul_le_self _ _
  rw [nat64 (Nat.lt_of_le_of_lt h hx)]
  have e : BitVec.ofNat 64 x &&& BitVec.ofNat 64 18446744073709551608 = (BitVec.ofNat 64 x >>> 3) <<< 3 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hb : (BitVec.ofNat 64 18446744073709551608).getLsbD i = decide (3 ≤ i) := by
      have : ∀ i : Fin 64, (BitVec.ofNat 64 18446744073709551608).getLsbD i.val = decide (3 ≤ i.val) := by decide +kernel
      exact this ⟨i, hi⟩
    rw [BitVec.getLsbD_and, hb, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases h3 : 3 ≤ i
    · rw [show 3 + (i - 3) = i by omega]
      simp [h3, hi]
    · simp [h3]
  rw [e, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, nat64 hx, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, show (2 : Nat) ^ 3 = 8 from rfl, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h hx)]

/-- A multiple of `2 ^ b` keeps its bits under the mask of `2 ^ b`. -/
theorem neg_and {b : Nat} (c : Nat) (hb : b < 64) :
    BinOp.and.apply .W64 (UnOp.neg.apply .W64 (BitVec.ofNat 64 (2 ^ b))) (BitVec.ofNat 64 (c * 2 ^ b)) = BitVec.ofNat 64 (c * 2 ^ b) := by
  show ext .W64 (low .W64 (ext .W64 (-low .W64 _)) &&& low .W64 _) = _
  rw [ext64, low64, low64, ext64, low64]
  have e1 : BitVec.ofNat 64 (c * 2 ^ b) = BitVec.ofNat 64 c <<< b := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]
  have e2 : ∀ (b : Fin 64) (i : Fin 64), b.val ≤ i.val → (-BitVec.ofNat 64 (2 ^ b.val)).getLsbD i.val = true := by decide +kernel
  rw [e1]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft]
  by_cases h : i < b
  · simp [h]
  · rw [e2 ⟨b, hb⟩ ⟨i, hi⟩ (by simp only; omega), Bool.true_and]

/-! ## The searches -/

/-- The first block of `n` with `p` is `d`, and it is `n` where there is none. -/
@[expose] def First (p : Nat → Bool) (n d : Nat) : Prop := d ≤ n ∧ (∀ i < d, p i = false) ∧ (d < n → p d = true)

/-- The last block of `n` with `p` is the one before `e`, and `e` is `0` where there is none. -/
@[expose] def Last (p : Nat → Bool) (n e : Nat) : Prop := e ≤ n ∧ (∀ i, e ≤ i → i < n → p i = false) ∧ (0 < e → p (e - 1) = true)

theorem First.find {p : Nat → Bool} {n d : Nat} (h : First p n d) : ((List.range n).find? p).getD 0 = if d < n then d else 0 := by
  obtain ⟨h1, h2, h3⟩ := h
  by_cases hd : d < n
  · rw [ite_eq_left hd, List.find?_range_eq_some.mpr ⟨h3 hd, List.mem_range.mpr hd, fun j hj ↦ by rw [h2 j hj]; rfl⟩]
    rfl
  · rw [ite_eq_right hd, List.find?_eq_none.mpr fun i hi ↦ by rw [h2 i (by have := List.mem_range.mp hi; omega)]; exact Bool.false_ne_true]
    rfl

theorem Last.find {p : Nat → Bool} : ∀ {n e : Nat}, Last p n e → (((List.range n).reverse.find? p).map (· + 1)).getD 0 = e
  | 0, e, ⟨h1, _, _⟩ => by
    obtain rfl : e = 0 := by omega
    rfl
  | n + 1, e, ⟨h1, h2, h3⟩ => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append]
    by_cases he : e = n + 1
    · subst he
      rw [List.find?_cons_of_pos (by simpa using h3 (by omega))]
      rfl
    · rw [List.find?_cons_of_neg (by rw [h2 n (by omega) (by omega)]; exact Bool.false_ne_true)]
      exact Last.find ⟨by omega, fun i hi hn ↦ h2 i hi (by omega), h3⟩

/-- **A claim's range**, from what the searches find. -/
theorem rangeOf_eq {gamma : Array E} {n c d e : Nat} (h1 : First (fun h ↦ gamma.getD (c * n + h) 0 != 0) n d) (h2 : Last (fun h ↦ gamma.getD (c * n + h) 0 != 0) n e) :
    rangeOf gamma n c = ((if d < n then d else 0) / 8 * 8, min ((e + 7) / 8 * 8) n) := by
  unfold rangeOf
  simp only
  rw [h1.find, h2.find]

/-! ## An element that is zero -/

section
variable [Kraken.Labels] {env : Env} {r o : Nat} {a : BitVec 64} {x : E}

omit [Kraken.Labels] in
theorem esAt_one {d : DataMem} (h : EAt d a x) (hw : NoWrap a 24) : EsAt d a [x] := by
  have hl : [x].flatMap E.toBytes = x.toBytes := by simp
  refine ⟨?_, by rw [hl]; exact h⟩
  exact hw

/-- **The code's test of a limb.** -/
theorem limb_test (hb : env.base r + BitVec.ofNat 64 o = a) (hx : EsAt env.mem0 a [x]) (j : Fin 3) :
    CmpOp.eq.apply .W64 (env.load r (o + 8 * j.val) 8) (BitVec.ofNat 64 0) = decide (x.limb j = 0) := by
  rw [ProverAsm.Bus.X64.BalanceCallees.FoldHalves.load_limb_at hb hx j]
  show (low .W64 _ == low .W64 _) = _
  rw [low64, low64, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro h
    have : (x.limb j).lane = 0 := UInt64.toBitVec_inj.mp h
    exact congrArg K.ofLane this
  · intro h
    rw [h]
    rfl

omit [Kraken.Labels] in
theorem eq_zero_iff : x = 0 ↔ x.limb 0 = 0 ∧ x.limb 1 = 0 ∧ x.limb 2 = 0 := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2⟩
    refine E.ext fun i ↦ ?_
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

end

end

end ProverAsm.Whir.Open
