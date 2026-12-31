module

public import ProverAsm.Runtime.X64.Topology.Str.Kit
public import ProverAsm.Runtime.X64.Topology.Str.Utf8

/-!
# What the two copies of `trim_matches` share

The conditions that the walks test on a character's bytes and on its value, and what they say: `hi_val` to `first_val`
of the bytes, by which the wrong widths are excluded; `nine_val` to `low_val` of the value, by which no ink is dropped
(`white_ink`). `no_rest`: the loops end only at the string's end.
-/

namespace ProverAsm.Runtime.Topo.Trim

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

@[expose] public section

/-- The character in `r` is one of the five from the tab on. -/
def cNine (r : Reg64) : SBool :=
  .cmp .ult .W32 (.un .trunc .W32 (.bin .add .W64 (.reg r) (.lit 18446744073709551607))) (.lit 5)

/-- It is the space. -/
def cSpace (r : Reg64) : SBool := .cmp .eq .W32 (.reg r) (.lit 32)

/-- It is below `U+0085`: no other is white. -/
def cLow (r : Reg64) : SBool := .cmp .ult .W32 (.reg r) (.lit 133)

/-- A leaf that drops the character in `r`: one of the ASCII tests holds, or the character is not ASCII. -/
def white (r : Reg64) (cs : List (SBool × Bool)) : Bool :=
  cs.contains (cNine r, true) || cs.contains (cSpace r, true) || cs.contains (cLow r, false)

/-! ## The walks' conditions on a character's bytes -/

/-- The byte `j` of the character, zero extended. -/
abbrev zb (j : Nat) : Sym := .un (.zext .W8) .W32 (.load 2 j 1)

/-- Sign extended. -/
abbrev sb (j : Nat) : Sym := .un (.sext .W8) .W32 (.load 2 j 1)

/-- The byte `j` is not ASCII, as the first loop tests it. -/
abbrev cHi (j : Nat) : SBool := .msb .W8 (.bin .and .W8 (zb j) (zb j))

/-- The byte `j` is at most `0xdf`. -/
abbrev cTwo (j : Nat) : SBool :=
  .or (.cmp .ult .W8 (zb j) (.lit 18446744073709551583)) (.cmp .eq .W8 (zb j) (.lit 18446744073709551583))

/-- The byte `j` is below `0xf0`. -/
abbrev cThree (j : Nat) : SBool := .cmp .ult .W8 (zb j) (.lit 18446744073709551600)

/-- The byte `j` is not ASCII, as the last loop tests it. -/
abbrev cNeg (j : Nat) : SBool := .msb .W32 (.bin .and .W32 (sb j) (sb j))

/-- The byte `j` is no continuation byte. -/
abbrev cFirst (j : Nat) : SBool :=
  .beq (.msb .W8 (.bin .sub .W8 (zb j) (.lit 18446744073709551552)))
    (.cmp .subV .W8 (zb j) (.lit 18446744073709551552))

end

public section

section
variable [Kraken.Labels] {env : Env} {j : Nat} {b : UInt8}

theorem hi_val (h : env.load 2 j 1 = BitVec.ofNat 64 b.toNat) : (cHi j).eval env = decide (128 ≤ b.toNat) := by
  have t : ∀ n < 256, (low .W8 (BinOp.apply .and .W8 (UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 n))
      (UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 n)))).msb = decide (128 ≤ n) := by decide +kernel
  have e : (cHi j).eval env = (low .W8 (BinOp.apply .and .W8 (UnOp.apply (.zext .W8) .W32 (env.load 2 j 1))
      (UnOp.apply (.zext .W8) .W32 (env.load 2 j 1)))).msb := rfl
  rw [e, h]
  exact t _ b.toNat_lt

theorem two_val (h : env.load 2 j 1 = BitVec.ofNat 64 b.toNat) : (cTwo j).eval env = decide (b.toNat < 224) := by
  have t : ∀ n < 256, (CmpOp.apply .ult .W8 (UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 n))
      (BitVec.ofNat 64 18446744073709551583) || CmpOp.apply .eq .W8 (UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 n))
      (BitVec.ofNat 64 18446744073709551583)) = decide (n < 224) := by decide +kernel
  have e : (cTwo j).eval env = (CmpOp.apply .ult .W8 (UnOp.apply (.zext .W8) .W32 (env.load 2 j 1))
      (BitVec.ofNat 64 18446744073709551583) || CmpOp.apply .eq .W8 (UnOp.apply (.zext .W8) .W32 (env.load 2 j 1))
      (BitVec.ofNat 64 18446744073709551583)) := rfl
  rw [e, h]
  exact t _ b.toNat_lt

theorem three_val (h : env.load 2 j 1 = BitVec.ofNat 64 b.toNat) :
    (cThree j).eval env = decide (b.toNat < 240) := by
  have t : ∀ n < 256, CmpOp.apply .ult .W8 (UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 n))
      (BitVec.ofNat 64 18446744073709551600) = decide (n < 240) := by decide +kernel
  have e : (cThree j).eval env = CmpOp.apply .ult .W8 (UnOp.apply (.zext .W8) .W32 (env.load 2 j 1))
      (BitVec.ofNat 64 18446744073709551600) := rfl
  rw [e, h]
  exact t _ b.toNat_lt

theorem neg_val (h : env.load 2 j 1 = BitVec.ofNat 64 b.toNat) : (cNeg j).eval env = decide (128 ≤ b.toNat) := by
  have t : ∀ n < 256, (low .W32 (BinOp.apply .and .W32 (UnOp.apply (.sext .W8) .W32 (BitVec.ofNat 64 n))
      (UnOp.apply (.sext .W8) .W32 (BitVec.ofNat 64 n)))).msb = decide (128 ≤ n) := by decide +kernel
  have e : (cNeg j).eval env = (low .W32 (BinOp.apply .and .W32 (UnOp.apply (.sext .W8) .W32 (env.load 2 j 1))
      (UnOp.apply (.sext .W8) .W32 (env.load 2 j 1)))).msb := rfl
  rw [e, h]
  exact t _ b.toNat_lt

theorem first_val (h : env.load 2 j 1 = BitVec.ofNat 64 b.toNat) :
    (cFirst j).eval env = decide (b.toNat < 128 ∨ 192 ≤ b.toNat) := by
  have t : ∀ n < 256, ((low .W8 (BinOp.apply .sub .W8 (UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 n))
      (BitVec.ofNat 64 18446744073709551552))).msb == CmpOp.apply .subV .W8
      (UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 n)) (BitVec.ofNat 64 18446744073709551552)) =
      decide (n < 128 ∨ 192 ≤ n) := by decide +kernel
  have e : (cFirst j).eval env = ((low .W8 (BinOp.apply .sub .W8 (UnOp.apply (.zext .W8) .W32 (env.load 2 j 1))
      (BitVec.ofNat 64 18446744073709551552))).msb == CmpOp.apply .subV .W8
      (UnOp.apply (.zext .W8) .W32 (env.load 2 j 1)) (BitVec.ofNat 64 18446744073709551552)) := rfl
  rw [e, h]
  exact t _ b.toNat_lt

end

/-- The ASCII tests of the character in `r`. -/
theorem nine_val [Kraken.Labels] {env : Env} {r : Reg64} {b : UInt8} (h : env.regs r = BitVec.ofNat 64 b.toNat) :
    (cNine r).eval env = decide (9 ≤ b.toNat ∧ b.toNat ≤ 13) := by
  have t : ∀ n < 256, CmpOp.apply .ult .W32 (UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (BitVec.ofNat 64 n)
      (BitVec.ofNat 64 18446744073709551607))) (BitVec.ofNat 64 5) = decide (9 ≤ n ∧ n ≤ 13) := by decide +kernel
  have e : (cNine r).eval env = CmpOp.apply .ult .W32 (UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (env.regs r)
      (BitVec.ofNat 64 18446744073709551607))) (BitVec.ofNat 64 5) := rfl
  rw [e, h]
  exact t _ b.toNat_lt

@[inherit_doc nine_val]
theorem space_val [Kraken.Labels] {env : Env} {r : Reg64} {b : UInt8} (h : env.regs r = BitVec.ofNat 64 b.toNat) :
    (cSpace r).eval env = decide (b.toNat = 32) := by
  have t : ∀ n < 256, CmpOp.apply .eq .W32 (BitVec.ofNat 64 n) (BitVec.ofNat 64 32) = decide (n = 32) := by
    decide +kernel
  have e : (cSpace r).eval env = CmpOp.apply .eq .W32 (env.regs r) (BitVec.ofNat 64 32) := rfl
  rw [e, h]
  exact t _ b.toNat_lt

@[inherit_doc nine_val]
theorem low_val [Kraken.Labels] {env : Env} {r : Reg64} {b : UInt8} (h : env.regs r = BitVec.ofNat 64 b.toNat) :
    (cLow r).eval env = decide (b.toNat < 133) := by
  have t : ∀ n < 256, CmpOp.apply .ult .W32 (BitVec.ofNat 64 n) (BitVec.ofNat 64 133) = decide (n < 133) := by
    decide +kernel
  have e : (cLow r).eval env = CmpOp.apply .ult .W32 (env.regs r) (BitVec.ofNat 64 133) := rfl
  rw [e, h]
  exact t _ b.toNat_lt

/-- **What a leaf drops is not ink.** -/
theorem white_ink [Kraken.Labels] {env : Env} {r : Reg64} {c : Char}
    (h : ∀ b, String.utf8EncodeChar c = [b] → env.regs r = BitVec.ofNat 64 b.toNat) {cs : List (SBool × Bool)}
    (hc : CondsOk env cs) (hw : white r cs = true) : ¬ InkC c := fun ⟨b, hb, h1, h2, h3⟩ ↦ by
  have hv := h b hb
  simp only [white, Bool.or_eq_true, List.contains_iff_mem] at hw
  rcases hw with (hw | hw) | hw
  · exact h3 (of_decide_eq_true ((nine_val hv).symm.trans (cond_of hc hw)))
  · exact h2 (of_decide_eq_true ((space_val hv).symm.trans (cond_of hc hw)))
  · exact of_decide_eq_false ((low_val hv).symm.trans (cond_of hc hw)) (by omega)

/-- The five from the tab on, as the last loop tests them before `166`. -/
theorem nine_byte [Kraken.Labels] {env : Env} {b : UInt8} (h : env.load 2 0 1 = BitVec.ofNat 64 b.toNat)
    (hb : b.toNat < 128) : (sb 0).eval env = BitVec.ofNat 64 b.toNat ∧
      (SBool.cmp .ult .W32 (.un .trunc .W32 (.bin .add .W64 (sb 0) (.lit 18446744073709551607))) (.lit 5)).eval env =
        decide (9 ≤ b.toNat ∧ b.toNat ≤ 13) := by
  have t : ∀ n < 128, UnOp.apply (.sext .W8) .W32 (BitVec.ofNat 64 n) = BitVec.ofNat 64 n ∧
      CmpOp.apply .ult .W32 (UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (UnOp.apply (.sext .W8) .W32
        (BitVec.ofNat 64 n)) (BitVec.ofNat 64 18446744073709551607))) (BitVec.ofNat 64 5) =
        decide (9 ≤ n ∧ n ≤ 13) := by decide +kernel
  have e1 : (sb 0).eval env = UnOp.apply (.sext .W8) .W32 (env.load 2 0 1) := rfl
  have e2 : (SBool.cmp .ult .W32 (.un .trunc .W32 (.bin .add .W64 (sb 0) (.lit 18446744073709551607)))
      (.lit 5)).eval env = CmpOp.apply .ult .W32 (UnOp.apply .trunc .W32 (BinOp.apply .add .W64
        (UnOp.apply (.sext .W8) .W32 (env.load 2 0 1)) (BitVec.ofNat 64 18446744073709551607)))
        (BitVec.ofNat 64 5) := rfl
  rw [e1, e2, h]
  exact t _ hb

theorem zext_byte [Kraken.Labels] {env : Env} {b : UInt8} (h : env.load 2 0 1 = BitVec.ofNat 64 b.toNat) :
    (zb 0).eval env = BitVec.ofNat 64 b.toNat := by
  have t : ∀ n < 256, UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by decide +kernel
  have e : (zb 0).eval env = UnOp.apply (.zext .W8) .W32 (env.load 2 0 1) := rfl
  rw [e, h]
  exact t _ b.toNat_lt

/-! ## The parts -/

theorem _root_.ProverAsm.Runtime.Topo.Trimmed.cons {A N Z : List Char} {c : Char} (h : Trimmed A N Z)
    (hc : ¬ InkC c) : Trimmed A N ([c] ++ Z) :=
  ⟨h.1, fun x hx ↦ (List.mem_append.mp hx).elim (fun h ↦ List.mem_singleton.mp h ▸ hc) (h.2.1 x), h.2.2⟩

/-- A kept character ends the part. -/
theorem _root_.ProverAsm.Runtime.Topo.Trimmed.keep {A M N Z : List Char} {c : Char} (h : Trimmed A M Z)
    (hc : ¬ LfC c) : Trimmed A (N ++ [c]) Z :=
  ⟨h.1, h.2.1, fun N' x hx ↦ by
    obtain ⟨-, h2⟩ := List.append_inj' hx rfl
    obtain ⟨rfl, -⟩ := List.cons.inj h2
    exact hc⟩

/-- Two places at the same address are the same. -/
theorem no_rest {p : BitVec 64} {X R : List Char} (hl : len (X ++ R) < 2 ^ 64)
    (h : p + BitVec.ofNat 64 (len X) = p + BitVec.ofNat 64 (len (X ++ R))) : R = [] := by
  cases R with
  | nil => rfl
  | cons c T =>
    exfalso
    have h1 := len_single_pos c
    have h2 : len (X ++ c :: T) = len X + (len [c] + len T) := by
      rw [len_append, show c :: T = [c] ++ T from rfl, len_append [c] T]
    have h' : BitVec.ofNat 64 (len X) = BitVec.ofNat 64 (len (X ++ c :: T)) := by
      generalize BitVec.ofNat 64 (len X) = y at h ⊢
      generalize BitVec.ofNat 64 (len (X ++ c :: T)) = z at h ⊢
      bv_omega
    have h3 := congrArg BitVec.toNat h'
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt (by omega)] at h3
    omega

/-- A condition that the bytes refute. -/
theorem no {c : Bool} {P Q : Prop} [Decidable P] (h : c = decide P) (hP : ¬ P) (hc : c = true) : Q :=
  absurd (of_decide_eq_true (h.symm.trans hc)) hP

theorem no' {c : Bool} {P Q : Prop} [Decidable P] (h : c = decide P) (hP : P) (hc : c = false) : Q :=
  absurd hP (of_decide_eq_false (h.symm.trans hc))

end

end ProverAsm.Runtime.Topo.Trim
