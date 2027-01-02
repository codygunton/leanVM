module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.ObjWalk
public import ProverX64V3Clmul.KeccakGkr.SlotSlices.Bits
import ProverAsm.Heavy

/-!
# The bits of a symbolic value, through the sums and the look-ups of `RowMaps::new` (x86-64)

`bnx n x i`: bit `i` of `x` as the exclusive or of bits of atoms, as `SlotSlices.bnf` finds it, and besides through a value's double, through bytes' sums at their lowest bits and through the look-up of a nibble's number of bits, whose lowest bit is the sum of the nibble's; `bnx_sound`.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Model.KeccakGkr.Power
open ProverX64V3Clmul.KeccakGkr.SlotSlices (Bit bitVal xval addBits xval_addBits lit_bit)

@[expose] public section

/-- The number of bits of a nibble is odd. -/
def pop4 (n : Nat) : Bool := n.testBit 0 ^^ (n.testBit 1 ^^ (n.testBit 2 ^^ n.testBit 3))

/-- **The look-up of a nibble's number of bits**, entry by entry: the nibble is one of `ns`, its bits are `ys`. -/
def popChain (f : Sym → Nat → Option (List Bit)) (ys : Nat → List Bit) : List Nat → Sym → Bool
  | ns, .ite (.cmp .eq .W64 (.bin .and .W64 y (.lit 15)) (.lit n)) (.lit v) e =>
    decide (n < 16) && v.testBit 0 == pop4 n && (List.range 4).all (fun j ↦ f y j == some (ys j)) && popChain f ys (ns.filter (· != n)) e
  | ns, .lit v => ns.all fun n ↦ v.testBit 0 == pop4 n
  | _, _ => false

/-- Bit `i` of each entry of a look-up is zero. -/
def zeroAt (i : Nat) : Sym → Bool
  | .ite _ a b => zeroAt i a && zeroAt i b
  | .lit c => !c.testBit i
  | _ => false

/-- The bits of a nibble. -/
def nibBits (f : Sym → Nat → Option (List Bit)) (x : Sym) (j : Nat) : List Bit := (f x j).getD []

/-- **One step to the bit `i`**, `f` being the bits of the parts. -/
def bnxS (f : Sym → Nat → Option (List Bit)) : Sym → Nat → Option (List Bit)
  | .lit c, i => if c.testBit i then none else some []
  | .reg r, i => some [(.reg r, i)]
  | .load r o n, i => some [(.load r o n, i)]
  | .vreg r j, i => some [(.vreg r j, i)]
  | .un (.bytes k n) _ y, i => if i < 8 * n then (if 8 * k + i < 64 then f y (8 * k + i) else some []) else some []
  | .un .trunc w y, i => if i < w.bits then f y i else some []
  | .bin .or .W64 a b, i =>
    match f a i, f b i with
    | some [], some l => some l
    | some k, some [] => some k
    | _, _ => none
  | .bin .and .W64 a (.lit c), i => if c.testBit i then f a i else some []
  | .bin .and .W64 (.lit c) b, i => if c.testBit i then f b i else some []
  | .bin .shl .W64 a (.lit c), i => if c < 64 then (if i < c then some [] else f a (i - c)) else none
  | .bin .shr .W64 a (.lit c), i => if c < 64 then (if c + i < 64 then f a (c + i) else some []) else none
  | .bin .shr .W32 a (.lit c), i => if c < 32 then (if c + i < 32 then f a (c + i) else some []) else none
  | .bin .add .W64 a b, i => if a = b then (if i = 0 then some [] else f a (i - 1)) else none
  | .bin .add .W8 a b, i => if i = 0 then (match f a 0, f b 0 with
    | some k, some l => some (addBits k l)
    | _, _ => none) else if 8 ≤ i then some [] else if i = 1 ∧ a = b then f a 0 else none
  | .ite (.cmp .ult .W64 x (.lit 128)) t (.lit 0), i =>
    if 0 < i then (if zeroAt i t = true then some [] else none) else if i = 0 ∧ ((List.range 57).all fun j ↦ f x (7 + j) == some []) = true ∧ ((List.range 4).all fun j ↦ (f x j).isSome) = true ∧ popChain f (nibBits f x) (List.range 16) t = true then
      some (addBits (nibBits f x 0) (addBits (nibBits f x 1) (addBits (nibBits f x 2) (nibBits f x 3)))) else none
  | _, _ => none

def bnx : Nat → Sym → Nat → Option (List Bit)
  | 0, _, _ => none
  | n + 1, x, i => bnxS (bnx n) x i

end

public section

section
variable [Kraken.Labels] {env : Env}

/-- The bits that `f` gives are right. -/
@[expose] def BitsOk (env : Env) (f : Sym → Nat → Option (List Bit)) : Prop := ∀ x i l, i < 64 → f x i = some l → (x.eval env).getLsbD i = xval env l

theorem popChain_ok {f : Sym → Nat → Option (List Bit)} (hf : BitsOk env f) {ys : Nat → List Bit} {v : Nat} (hv : v < 16) (hy : ∀ j < 4, v.testBit j = xval env (ys j)) :
    ∀ (ns : List Nat) (e : Sym), popChain f ys ns e = true → v ∈ ns → (e.eval env).getLsbD 0 = pop4 v := fun ns e ↦ by
  fun_induction popChain f ys ns e with
  | case1 ns y n c e ih =>
    intro h hm
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨hn, h1⟩, h2⟩, h3⟩ := h
    have hyv : (y.eval env &&& 15#64) = BitVec.ofNat 64 v := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_and, show (15#64).getLsbD i = (15 : Nat).testBit i from lit_bit hi, lit_bit hi, show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.testBit_two_pow_sub_one]
      by_cases h4 : i < 4
      · rw [hf y i _ hi (beq_iff_eq.1 (List.all_eq_true.1 h2 i (List.mem_range.2 h4))), ← hy i h4]; simp [h4]
      · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (Nat.succ_pos 1) (show 4 ≤ i by omega)))]; simp [h4]
    have hc : (SBool.cmp .eq .W64 (.bin .and .W64 y (.lit 15)) (.lit n)).eval env = decide (v = n) := by
      simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64]
      rw [show BitVec.ofNat 64 15 = 15#64 from rfl, hyv]
      by_cases h : v = n
      · simp [h]
      · rw [decide_eq_false h, beq_eq_false_iff_ne]
        intro e
        have := congrArg BitVec.toNat e
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
        omega
    rw [Sym.eval, hc]
    by_cases h : v = n
    · subst h
      simp only [decide_true, ite_true]
      rw [Sym.eval, lit_bit (by decide), h1]
    · rw [decide_eq_false h, ite_eq_right (by decide)]
      exact ih h3 (List.mem_filter.2 ⟨hm, by simp [h]⟩)
  | case2 ns c =>
    intro h hm
    rw [Sym.eval, lit_bit (by decide)]
    exact beq_iff_eq.1 (List.all_eq_true.1 h v hm)
  | case3 => exact fun h ↦ by cases h

omit [Kraken.Labels] in
theorem double_eq (z : BitVec 64) : z + z = z <<< 1 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

omit [Kraken.Labels] in
theorem add8_bit8 (x y : BitVec 64) {i : Nat} (h : 8 ≤ i) : (BinOp.apply .add .W8 x y).getLsbD i = false := by
  simp only [BinOp.apply, NativeRustcX64.Sym.ext, low, Width.bits]
  simp [h]

theorem zeroAt_ok {i : Nat} (hi : i < 64) : ∀ x : Sym, zeroAt i x = true → (x.eval env).getLsbD i = false := fun x ↦ by
  fun_induction zeroAt i x with
  | case1 c a b iha ihb =>
    intro h
    rw [Bool.and_eq_true] at h
    rw [Sym.eval]
    split
    · exact iha h.1
    · exact ihb h.2
  | case2 c => intro h; rw [Sym.eval, lit_bit hi]; simpa using h
  | case3 => exact fun h ↦ by cases h

omit [Kraken.Labels] in
theorem low_bit {w : Width} (x : BitVec 64) {i : Nat} (hi : i < 64) : (NativeRustcX64.Sym.ext w (low w x)).getLsbD i = (decide (i < w.bits) && x.getLsbD i) := by
  cases w <;> simp [NativeRustcX64.Sym.ext, low, Width.bits, hi]

omit [Kraken.Labels] in
theorem add8_bit0 (x y : BitVec 64) : (BinOp.apply .add .W8 x y).getLsbD 0 = (x.getLsbD 0 ^^ y.getLsbD 0) := by
  have h : ((BinOp.apply .add .W8 x y).toNat) = (x.toNat + y.toNat) % 2 ^ 8 := by
    simp only [BinOp.apply, NativeRustcX64.Sym.ext, low, Width.bits]
    simp
    omega
  rw [BitVec.getLsbD, h, Nat.testBit_mod_two_pow, BitVec.getLsbD, BitVec.getLsbD, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one x.toNat with h1 | h1 <;> rcases Nat.mod_two_eq_zero_or_one y.toNat with h2 | h2 <;> simp [Nat.add_mod, h1, h2]

omit [Kraken.Labels] in
theorem add8_bit1 (x : BitVec 64) : (BinOp.apply .add .W8 x x).getLsbD 1 = x.getLsbD 0 := by
  have h : ((BinOp.apply .add .W8 x x).toNat) = 2 ^ 1 * x.toNat % 2 ^ 8 := by
    simp only [BinOp.apply, NativeRustcX64.Sym.ext, low, Width.bits]
    simp
    omega
  rw [BitVec.getLsbD, h, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_mul, BitVec.getLsbD]
  rfl

theorem bnxS_ok {f : Sym → Nat → Option (List Bit)} (hf : BitsOk env f) : BitsOk env (bnxS f) := fun x i l hi h ↦ by
  unfold bnxS at h
  split at h
  · rename_i c
    split at h
    · cases h
    · rename_i hc
      cases h
      rw [Sym.eval, lit_bit hi]
      simpa [xval] using hc
  · cases h; simp [xval, bitVal]
  · cases h; simp [xval, bitVal]
  · cases h; simp [xval, bitVal]
  · rename_i k n w y
    simp only [Sym.eval, UnOp.apply, Sym.bytesOf]
    rw [lit_bit hi, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, BitVec.testBit_toNat]
    split at h
    · rename_i h1
      split at h
      · rename_i h2
        rw [← hf _ _ _ h2 h]
        simp [h1, Nat.add_comm]
      · cases h
        rw [BitVec.getLsbD_of_ge _ _ (by omega)]
        simp [xval]
    · rename_i h1
      cases h
      simp [xval, h1]
  · rename_i w y
    simp only [Sym.eval, UnOp.apply]
    rw [low_bit _ hi]
    split at h
    · rename_i h1
      rw [hf _ _ _ hi h]; simp [h1]
    · rename_i h1
      cases h; simp [h1, xval]
  · rename_i a b
    have e : ((Sym.bin .or .W64 a b).eval env).getLsbD i = ((a.eval env).getLsbD i || (b.eval env).getLsbD i) := by simp [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [e]
    split at h
    · rename_i h1 h2
      cases h
      rw [hf _ _ _ hi h1, hf _ _ _ hi h2]; simp [xval]
    · rename_i h1 h2
      cases h
      rw [hf _ _ _ hi h1, hf _ _ _ hi h2]; simp [xval]
    · cases h
  · rename_i a c
    have e : ((Sym.bin .and .W64 a (.lit c)).eval env).getLsbD i = ((a.eval env).getLsbD i && c.testBit i) := by simp [Sym.eval, BinOp.apply, low_W64, ext_W64, lit_bit hi]
    rw [e]
    split at h
    · rename_i h1
      rw [hf _ _ _ hi h, h1, Bool.and_true]
    · rename_i h1
      cases h; simp [h1, xval]
  · rename_i c b _
    have e : ((Sym.bin .and .W64 (.lit c) b).eval env).getLsbD i = (c.testBit i && (b.eval env).getLsbD i) := by simp [Sym.eval, BinOp.apply, low_W64, ext_W64, lit_bit hi]
    rw [e]
    split at h
    · rename_i h1
      rw [hf _ _ _ hi h, h1, Bool.true_and]
    · rename_i h1
      cases h; simp [h1, xval]
  · rename_i a c
    split at h
    · rename_i hc
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [shiftCount_lit .W64 c hc]
      split at h
      · rename_i h1
        cases h; simp [h1, xval]
      · rename_i h1
        rw [← hf _ _ _ (by omega) h]
        simp [h1, hi, -BitVec.getLsbD_eq_getElem]
    · cases h
  · rename_i a c
    split at h
    · rename_i hc
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [shiftCount_lit .W64 c hc]
      split at h
      · rename_i h1
        rw [← hf _ _ _ h1 h]; simp
      · rename_i h1
        cases h; simp [xval, BitVec.getLsbD_of_ge _ _ (show 64 ≤ c + i by omega)]
    · cases h
  · rename_i a c
    split at h
    · rename_i hc
      simp only [Sym.eval, BinOp.apply, NativeRustcX64.Sym.ext, low, Width.bits]
      rw [shiftCount_lit .W32 c hc]
      split at h
      · rename_i h1
        rw [← hf _ _ _ (by omega) h]
        simp [h1, hi]
        exact fun _ ↦ by omega
      · rename_i h1
        cases h; simp [xval, h1]
    · cases h
  · rename_i a b
    split at h
    · rename_i h0
      subst h0
      have e : (Sym.bin .add .W64 a a).eval env = a.eval env <<< 1 := by
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        exact double_eq _
      rw [e]
      split at h
      · rename_i h1
        subst h1
        cases h
        simp [xval]
      · rename_i h1
        rw [← hf _ _ _ (by omega) h, BitVec.getLsbD_shiftLeft]
        simp [hi, show ¬i < 1 by omega]
    · cases h
  · rename_i a b
    split at h
    · rename_i h0
      subst h0
      rw [Sym.eval, add8_bit0]
      split at h
      · rename_i h1 h2
        cases h
        rw [xval_addBits, hf _ _ _ hi h1, hf _ _ _ hi h2]
      · cases h
    · split at h
      · rename_i h1
        cases h
        rw [Sym.eval, add8_bit8 _ _ h1]; rfl
      split at h
      · rename_i h1
        obtain ⟨rfl, rfl⟩ := h1
        rw [Sym.eval, add8_bit1, hf _ _ _ (by decide) h]
      · cases h
  · rename_i x t
    split at h
    · split at h
      · rename_i h1
        cases h
        rw [Sym.eval]
        split
        · rw [zeroAt_ok hi t h1]; rfl
        · rw [Sym.eval, lit_bit hi, Nat.zero_testBit]; rfl
      · cases h
    split at h
    · rename_i hc
      obtain ⟨rfl, h7, h4, hp⟩ := hc
      cases h
      have g : ∀ j < 4, (x.eval env).getLsbD j = xval env (nibBits f x j) := fun j hj ↦ by
        obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 h4 j (List.mem_range.2 hj))
        rw [hf _ _ _ (by omega) hl, nibBits, hl]; rfl
      have hlt : (x.eval env).toNat < 2 ^ 7 := Nat.lt_pow_two_of_testBit _ fun j hj ↦ by
        by_cases h : j < 64
        · have := hf _ _ _ (by omega) (beq_iff_eq.1 (List.all_eq_true.1 h7 (j - 7) (List.mem_range.2 (by omega))))
          rw [show 7 + (j - 7) = j by omega] at this
          exact this
        · rw [BitVec.testBit_toNat, BitVec.getLsbD_of_ge _ _ (by omega)]
      have hcmp : (SBool.cmp .ult .W64 x (.lit 128)).eval env = true := by
        simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64]
        rw [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat]
        omega
      have hm : ∀ j < 4, ((x.eval env).toNat % 16).testBit j = (x.eval env).getLsbD j := fun j hj ↦ by
        rw [show 16 = 2 ^ 4 from rfl, Nat.testBit_mod_two_pow, BitVec.testBit_toNat]; simp [hj]
      have hy : ∀ j < 4, ((x.eval env).toNat % 16).testBit j = xval env (nibBits f x j) := fun j hj ↦ (hm j hj).trans (g j hj)
      rw [Sym.eval, hcmp, ite_eq_left rfl, popChain_ok hf (Nat.mod_lt _ (by decide)) hy _ t hp (List.mem_range.2 (Nat.mod_lt _ (by decide))), pop4, hy 0 (by decide), hy 1 (by decide), hy 2 (by decide), hy 3 (by decide),
        xval_addBits, xval_addBits, xval_addBits]
    · cases h
  · cases h

theorem bnx_sound : ∀ n, BitsOk env (bnx n)
  | 0 => fun _ _ _ _ h ↦ by cases h
  | n + 1 => bnxS_ok (bnx_sound n)

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound
