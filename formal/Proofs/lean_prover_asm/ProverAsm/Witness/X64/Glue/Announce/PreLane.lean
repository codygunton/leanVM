module

public import Elf.X64.Sym.Smart

/-!
# The vector loops' lanes, read back

The vector loops of `committed_size`'s sum (`ProverAsm.Witness.X64.Glue.Announce.PreCuts`) gather the placements'
tag and `variables` words with `vpblendd`, `vpermd` and `vpshufd`, which the symbolic executor writes as dword
packings: `trunc`, `or`, and shifts by `32` of the loaded words. `nz` undoes them by rewrites each of which keeps the
value (`eval_nz`), so that each lane of a leaf reads back as `laneS o`: the placement at offset `o`'s
`2 ^ (variables % 64)` if its tag is set, else `0` (`laneS_eval`). `addL` reads a sum back as its terms
(`eval_addL`), in any order (`sumB_perm`).
-/

namespace ProverAsm.Witness.X64.Glue.Announce

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- The binary operations whose value at 32 bits reads only the low bits of its operands. -/
def lowOp : BinOp → Bool
  | .add | .sub | .and | .or | .xor | .shl | .shr | .sar => true
  | _ => false

/-- The low dword of `a ||| (b << 32)` is `a`'s. -/
def r1 : Sym → Option Sym
  | .un .trunc .W32 (.bin .or .W64 a (.bin .shl .W64 _ (.lit 32))) => some (.un .trunc .W32 a)
  | _ => none

/-- `trunc` twice is once. -/
def r2 : Sym → Option Sym
  | .un .trunc .W32 (.un .trunc .W32 a) => some (.un .trunc .W32 a)
  | _ => none

/-- A 32-bit operation's value is its own low dword. -/
def r3 : Sym → Option Sym
  | .un .trunc .W32 (.bin op .W32 a b) => if lowOp op then some (.bin op .W32 a b) else none
  | _ => none

/-- The high dword of `a ||| (b << 32)`, `a` a dword, is `b`'s low one. -/
def r4 : Sym → Option Sym
  | .bin .shr .W64 (.bin .or .W64 a (.bin .shl .W64 b (.lit 32))) (.lit 32) =>
    if a.clean32 then some (.un .trunc .W32 b) else none
  | _ => none

/-- A 32-bit operation reads its first operand's low dword. -/
def r5 : Sym → Option Sym
  | .bin op .W32 (.un .trunc .W32 a) b => if lowOp op then some (.bin op .W32 a b) else none
  | _ => none

/-- A 32-bit operation reads its second operand's low dword. -/
def r6 : Sym → Option Sym
  | .bin op .W32 a (.un .trunc .W32 b) => if lowOp op then some (.bin op .W32 a b) else none
  | _ => none

/-- `movslq` reads its operand's low dword. -/
def r7 : Sym → Option Sym
  | .un (.sext .W32) .W64 (.un .trunc .W32 a) => some (.un (.sext .W32) .W64 a)
  | _ => none

/-- A value masked by `63` is below `64`. -/
def r8 : Sym → Option Sym
  | .ite (.cmp .ult .W64 (.bin .and .W64 _ (.lit 63)) (.lit 64)) a _ => some a
  | _ => none

/-- A word's low dword and its high dword back in place are the word. -/
def r9 : Sym → Option Sym
  | .bin .or .W64 (.un .trunc .W32 x) (.bin .shl .W64 (.bin .shr .W64 y (.lit 32)) (.lit 32)) =>
    if x == y then some x else none
  | _ => none

/-- The rewrites. -/
def rules : List (Sym → Option Sym) := [r1, r2, r3, r4, r5, r6, r7, r8, r9]

/-- One rewrite at the top: the first that applies. -/
def nzRule (s : Sym) : Option Sym := rules.findSome? (· s)

/-- The rewrites at the top, `f` at most. -/
def nzTop : Nat → Sym → Sym
  | 0, s => s
  | f + 1, s => match nzRule s with
    | some s' => nzTop f s'
    | none => s

/-- The rewrites, bottom up, to depth `d`. -/
def nz : Nat → Sym → Sym
  | 0, s => s
  | d + 1, .bin op w a b => nzTop 8 (.bin op w (nz d a) (nz d b))
  | d + 1, .un op w a => nzTop 8 (.un op w (nz d a))
  | d + 1, .ite c a b => nzTop 8 (.ite c (nz d a) (nz d b))
  | _ + 1, s => s

/-- A placement's lane: its tag's low bit spread over the word, and `1 << (variables & 63)`, the tag at offset `o`
of region 6 and `variables` 8 bytes on. -/
def laneS (o : Nat) : Sym :=
  .bin .and .W64 (.un (.sext .W32) .W64 (.bin .sar .W32 (.bin .shl .W32 (.load 6 o 8) (.lit 31)) (.lit 31)))
    (.bin .shl .W64 (.lit 1) (.bin .and .W64 (.load 6 (o + 8) 8) (.lit 63)))

/-- The scalar loop's term: `0` for a clear tag's byte, else `1 << variables`' low byte. -/
def scalS : Sym :=
  .ite (.cmp .eq .W8 (.load 6 0 1) (.lit 0)) (.lit 0) (.bin .shl .W64 (.lit 1) (.un (.zext .W8) .W32 (.load 6 8 1)))

/-- A sum's terms, to depth `d`. -/
def addL : Nat → Sym → List Sym
  | 0, s => [s]
  | d + 1, s => match s with
    | .bin .add .W64 a b => addL d a ++ addL d b
    | s => [s]

/-- A sum of words. -/
def sumB (l : List (BitVec 64)) : BitVec 64 := l.foldr (· + ·) 0

/-! ## Soundness -/


theorem shiftCount_32 : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := rfl

theorem low_trunc (w : Width) (x : BitVec 64) : low w (ext w (low w x)) = low w x := low_ext w _

theorem lowOp_low1 {op : BinOp} (h : lowOp op = true) (x y : BitVec 64) :
    op.apply .W32 (ext .W32 (low .W32 x)) y = op.apply .W32 x y := by
  cases op <;> simp_all [lowOp, BinOp.apply]

theorem low8_trunc (y : BitVec 64) : low .W8 (ext .W32 (low .W32 y)) = low .W8 y := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_low, toNat_low, toNat_ext, toNat_low]
  show y.toNat % 2 ^ 32 % 2 ^ 8 = y.toNat % 2 ^ 8
  omega

theorem lowOp_low2 {op : BinOp} (h : lowOp op = true) (x y : BitVec 64) :
    op.apply .W32 x (ext .W32 (low .W32 y)) = op.apply .W32 x y := by
  cases op <;> simp_all [lowOp, BinOp.apply, shiftCount, low8_trunc]

theorem lowOp_clean {op : BinOp} (h : lowOp op = true) (a b : Sym) : (Sym.bin op .W32 a b).clean32 = true := by
  cases op <;> first | rfl | exact absurd h (by decide)

theorem and_le63 (a : BitVec 64) : (BinOp.apply .and .W64 a (BitVec.ofNat 64 63)).toNat ≤ 63 := by
  simp only [BinOp.apply]
  rw [toNat_ext, BitVec.toNat_and]
  exact Nat.le_trans Nat.and_le_right (by decide)

theorem ult63 (a : BitVec 64) :
    CmpOp.apply .ult .W64 (BinOp.apply .and .W64 a (BitVec.ofNat 64 63)) (BitVec.ofNat 64 64) = true := by
  show ((low .W64 (BinOp.apply .and .W64 a (BitVec.ofNat 64 63))).ult (low .W64 (BitVec.ofNat 64 64))) = true
  rw [BitVec.ult, decide_eq_true_iff, toNat_low, toNat_low]
  have := and_le63 a
  have h : (BitVec.ofNat 64 64).toNat % 2 ^ Width.W64.bits = 64 := rfl
  rw [h]
  have hb : Width.W64.bits = 64 := rfl
  simp only [hb]
  omega

section
variable [Kraken.Labels] (env : Env)

theorem eval_r1 {s s' : Sym} (h : r1 s = some s') : s'.eval env = s.eval env := by
  unfold r1 at h
  split at h
  · cases h
    simp only [Sym.eval, UnOp.apply, BinOp.apply, shiftCount_32]
    congr 1
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hi' : i < 32 := hi
    simp [low, ext, hi']
  · cases h

theorem eval_r2 {s s' : Sym} (h : r2 s = some s') : s'.eval env = s.eval env := by
  unfold r2 at h
  split at h
  · cases h
    simp only [Sym.eval, UnOp.apply, low_trunc]
  · cases h

theorem eval_r3 {s s' : Sym} (h : r3 s = some s') : s'.eval env = s.eval env := by
  unfold r3 at h
  split at h
  · rename_i op a b
    split at h
    · cases h
      rename_i hop
      show _ = ext .W32 (low .W32 ((Sym.bin op .W32 a b).eval env))
      exact (ext_low_W32 (clean32_lt env (lowOp_clean hop a b))).symm
    · cases h
  · cases h

theorem eval_r4 {s s' : Sym} (h : r4 s = some s') : s'.eval env = s.eval env := by
  unfold r4 at h
  split at h
  · rename_i a b
    split at h
    · cases h
      rename_i hc
      have ha := clean32_lt env hc
      simp only [Sym.eval, UnOp.apply, BinOp.apply, shiftCount_32]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hai : (a.eval env).getLsbD (32 + i) = false := by
        rw [BitVec.getLsbD]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
      have hai' : ∀ h : 32 + i < 64, (a.eval env)[32 + i] = false := fun h ↦ by
        rw [← BitVec.getLsbD_eq_getElem]; exact hai
      by_cases h32 : i < 32
      · simp [low, ext, h32, hai', hi, BitVec.getLsbD_eq_getElem,
          show 32 + i < 64 by omega, show ¬ 32 + i < 32 by omega]
      · simp [low, ext, BitVec.getLsbD_ushiftRight, h32, hai]
        omega
    · cases h
  · cases h

theorem eval_r5 {s s' : Sym} (h : r5 s = some s') : s'.eval env = s.eval env := by
  unfold r5 at h
  split at h
  · split at h
    · cases h
      rename_i hop
      simp only [Sym.eval, UnOp.apply, lowOp_low1 hop]
    · cases h
  · cases h

theorem eval_r6 {s s' : Sym} (h : r6 s = some s') : s'.eval env = s.eval env := by
  unfold r6 at h
  split at h
  · split at h
    · cases h
      rename_i hop
      simp only [Sym.eval, UnOp.apply, lowOp_low2 hop]
    · cases h
  · cases h

theorem eval_r7 {s s' : Sym} (h : r7 s = some s') : s'.eval env = s.eval env := by
  unfold r7 at h
  split at h
  · cases h
    simp only [Sym.eval, UnOp.apply, low_trunc]
  · cases h


theorem eval_r8 {s s' : Sym} (h : r8 s = some s') : s'.eval env = s.eval env := by
  unfold r8 at h
  split at h
  · cases h
    simp [Sym.eval, SBool.eval, ult63]
  · cases h

theorem eval_r9 {s s' : Sym} (h : r9 s = some s') : s'.eval env = s.eval env := by
  unfold r9 at h
  split at h
  · split at h
    · cases h
      rename_i hxy
      have hxy := beq_iff_eq.mp hxy
      subst hxy
      simp only [Sym.eval, UnOp.apply, BinOp.apply, shiftCount_32]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      by_cases h32 : i < 32
      · simp [low, ext, h32, hi]
      · have : 32 + (i - 32) = i := by omega
        simp [low, ext, BitVec.getLsbD_setWidth, h32, hi, this]
    · cases h
  · cases h

theorem eval_nzRule {s s' : Sym} (h : nzRule s = some s') : s'.eval env = s.eval env := by
  obtain ⟨f, hf, hs⟩ := List.exists_of_findSome?_eq_some h
  simp only [rules, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact eval_r1 env hs
  · exact eval_r2 env hs
  · exact eval_r3 env hs
  · exact eval_r4 env hs
  · exact eval_r5 env hs
  · exact eval_r6 env hs
  · exact eval_r7 env hs
  · exact eval_r8 env hs
  · exact eval_r9 env hs

theorem eval_nzTop (f : Nat) (s : Sym) : (nzTop f s).eval env = s.eval env := by
  induction f generalizing s with
  | zero => rfl
  | succ f ih =>
    unfold nzTop
    split
    · rename_i s' hs
      rw [ih, eval_nzRule env hs]
    · rfl

theorem eval_nz (d : Nat) (s : Sym) : (nz d s).eval env = s.eval env := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih =>
    cases s with
    | bin op w a b => simp only [nz, eval_nzTop, Sym.eval, ih]
    | un op w a => simp only [nz, eval_nzTop, Sym.eval, ih]
    | ite c a b => simp only [nz, eval_nzTop, Sym.eval, ih]
    | _ => rfl

omit [Kraken.Labels] in
theorem sumB_append (l1 l2 : List (BitVec 64)) : sumB (l1 ++ l2) = sumB l1 + sumB l2 := by
  induction l1 with
  | nil => simp [sumB]
  | cons a l ih => simp only [sumB, List.cons_append, List.foldr_cons] at ih ⊢; rw [ih, BitVec.add_assoc]

theorem eval_addL (d : Nat) (s : Sym) : s.eval env = sumB ((addL d s).map (·.eval env)) := by
  induction d generalizing s with
  | zero => simp [addL, sumB]
  | succ d ih =>
    unfold addL
    split
    · rename_i a b
      rw [List.map_append, sumB_append, ← ih a, ← ih b]
      simp [Sym.eval, BinOp.apply, low, ext]
    · simp [sumB]

omit [Kraken.Labels] in
theorem sumB_perm {l1 l2 : List (BitVec 64)} (h : l1.Perm l2) : sumB l1 = sumB l2 := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [sumB, List.foldr_cons] at ih ⊢; rw [ih]
  | swap a b l =>
    simp only [sumB, List.foldr_cons]
    rw [← BitVec.add_assoc, BitVec.add_comm b a, BitVec.add_assoc]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

omit [Kraken.Labels] in
/-- `1 << y`, the count `y`'s low six bits. -/
theorem shl1 (y : BitVec 64) : BinOp.apply .shl .W64 (BitVec.ofNat 64 1) y = BitVec.ofNat 64 (2 ^ (y.toNat % 256 % 64)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, toNat_ext, BitVec.toNat_shiftLeft, shiftCount, toNat_low, BitVec.toNat_ofNat]
  have h63 : shiftMask .W64 = 2 ^ 6 - 1 := rfl
  rw [h63, Nat.and_two_pow_sub_one_eq_mod]
  have hb : Width.W64.bits = 64 := rfl
  have hb8 : Width.W8.bits = 8 := rfl
  rw [hb, hb8, Nat.one_shiftLeft]

omit [Kraken.Labels] in
theorem and63 (v : Nat) (hv : v < 2 ^ 64) :
    (BinOp.apply .and .W64 (BitVec.ofNat 64 v) (BitVec.ofNat 64 63)).toNat % 256 % 64 = v % 64 := by
  simp only [BinOp.apply, toNat_ext, BitVec.toNat_and, toNat_low, BitVec.toNat_ofNat]
  have hb : Width.W64.bits = 64 := rfl
  rw [hb, Nat.mod_eq_of_lt hv, show (63 : Nat) % 2 ^ 64 % 2 ^ 64 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

omit [Kraken.Labels] in
theorem and_allOnes (y : BitVec 64) : BinOp.apply .and .W64 (BitVec.allOnes 64) y = y := by
  apply BitVec.eq_of_toNat_eq
  show (ext .W64 (low .W64 (BitVec.allOnes 64) &&& low .W64 y)).toNat = y.toNat
  rw [toNat_ext, BitVec.toNat_and, toNat_low, toNat_low, BitVec.toNat_allOnes]
  show (2 ^ 64 - 1) % 2 ^ 64 &&& y.toNat % 2 ^ 64 = y.toNat
  rw [Nat.mod_eq_of_lt (by decide : 2 ^ 64 - 1 < 2 ^ 64), Nat.mod_eq_of_lt y.isLt, Nat.and_comm,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt y.isLt]

/-- **A placement's lane**: `2 ^ (variables % 64)` if its tag is set, else `0`. -/
theorem laneS_eval {o : Nat} {c : Bool} {v : Nat} (hT : env.load 6 o 8 = BitVec.ofNat 64 (if c then 1 else 0))
    (hV : c = true → env.load 6 (o + 8) 8 = BitVec.ofNat 64 v) (hv : v < 2 ^ 64) :
    (laneS o).eval env = BitVec.ofNat 64 (if c then 2 ^ (v % 64) else 0) := by
  simp only [laneS, Sym.eval, hT]
  cases c
  · have h0 : UnOp.apply (.sext .W32) .W64 (BinOp.apply .sar .W32 (BinOp.apply .shl .W32 (BitVec.ofNat 64 0)
        (BitVec.ofNat 64 31)) (BitVec.ofNat 64 31)) = 0#64 := by decide
    simp only [Bool.false_eq_true, ite_false, h0]
    simp [BinOp.apply, low, ext]
  · have h1 : UnOp.apply (.sext .W32) .W64 (BinOp.apply .sar .W32 (BinOp.apply .shl .W32 (BitVec.ofNat 64 1)
        (BitVec.ofNat 64 31)) (BitVec.ofNat 64 31)) = BitVec.allOnes 64 := by decide
    simp only [ite_true, h1, hV rfl]
    rw [shl1, and63 v hv, and_allOnes]

end

end

end ProverAsm.Witness.X64.Glue.Announce
