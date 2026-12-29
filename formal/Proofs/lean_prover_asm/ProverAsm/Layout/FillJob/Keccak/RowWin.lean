module

public import ProverAsm.Layout.FillJob.Keccak.RowFacts

/-!
# `KECCAK`'s rows: a word of windows

`winsOk sl ws e`: the expression `e` is the exclusive or of the pieces of the windows `ws` (the last first), each a
run
of bits of its slot's expression `sl`, as `witness::keccak`'s `word` computes it (`shrx`, `bzhi` or a mask, `shlx`).
`winsOk_eval`: then its value is `wordOf`'s.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym
open LeanVM.Protocol.Verifier (Window)

@[expose] public section

/-- A window's piece: `(slot >> from, len bits) << to`. -/
def pieceOk (sl : Nat → Sym) (w : Window) (e : Sym) : Bool :=
  decide (w.fromBit < 64) && decide (w.len ≤ 64) && decide (w.toBit < 64) && match e with
  | .bin .shl .W64 (.bin .bzhi .W64 a b) c =>
    a == .bin .shr .W64 (sl w.slot) (.lit w.fromBit) && b == .lit w.len && c == .lit w.toBit
  | .bin .shl .W64 (.bin .and .W64 b a) c =>
    a == .bin .shr .W64 (sl w.slot) (.lit w.fromBit) && b == .lit (2 ^ w.len - 1) && c == .lit w.toBit
  | _ => false

/-- **A word of windows as the code computes it**, the last window first. -/
def winsOk (sl : Nat → Sym) : List Window → Sym → Bool
  | [w], e => pieceOk sl w e
  | w :: ws, .bin .xor .W64 a b => pieceOk sl w b && winsOk sl ws a
  | _, _ => false

/-- A window's piece of the slots' words. -/
def pieceV (slots : Nat → UInt64) (w : Window) : UInt64 :=
  (if w.len < 64 then (slots w.slot >>> w.fromBit.toUInt64) &&& (((1 : UInt64) <<< w.len.toUInt64) - 1)
    else slots w.slot >>> w.fromBit.toUInt64) <<< w.toBit.toUInt64

end

public section

theorem shiftCount_64 {n : Nat} (h : n < 64) : shiftCount .W64 (BitVec.ofNat 64 n) = n := by
  have : ∀ n < 64, shiftCount .W64 (BitVec.ofNat 64 n) = n := by decide +kernel
  exact this n h

theorem low8_64 {n : Nat} (h : n ≤ 64) : (low .W8 (BitVec.ofNat 64 n)).toNat = n := by
  have : ∀ n < 65, (low .W8 (BitVec.ofNat 64 n)).toNat = n := by decide +kernel
  exact this n (by omega)

/-- The mask of `n < 64` bits. -/
theorem mask_toNat {n : Nat} (h : n < 64) : (((1 : UInt64) <<< n.toUInt64) - 1).toNat = 2 ^ n - 1 := by
  have : ∀ n < 64, (((1 : UInt64) <<< n.toUInt64) - 1).toNat = 2 ^ n - 1 := by decide +kernel
  exact this n h

theorem pieceV_toNat (slots : Nat → UInt64) {w : Window} (hf : w.fromBit < 64) (hl : w.len ≤ 64) (ht : w.toBit < 64) :
    (pieceV slots w).toNat = ((slots w.slot).toNat / 2 ^ w.fromBit % 2 ^ w.len) * 2 ^ w.toBit % 2 ^ 64 := by
  have e : ∀ {n : Nat}, n < 64 → n.toUInt64.toNat % 64 = n := fun {n} h => by
    have : n.toUInt64.toNat = n % 2 ^ 64 := rfl
    rw [this]
    omega
  have hs : (slots w.slot).toNat / 2 ^ w.fromBit < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (slots w.slot).toBitVec.isLt
  unfold pieceV
  rw [UInt64.toNat_shiftLeft, e ht, Nat.shiftLeft_eq]
  congr 2
  split
  · rename_i hlt
    rw [UInt64.toNat_and, mask_toNat hlt, Nat.and_two_pow_sub_one_eq_mod, UInt64.toNat_shiftRight, e hf,
      Nat.shiftRight_eq_div_pow]
  · have h64 : w.len = 64 := by omega
    rw [h64, Nat.mod_eq_of_lt hs, UInt64.toNat_shiftRight, e hf, Nat.shiftRight_eq_div_pow]

theorem foldl_wordOf (slots : Nat → UInt64) (ws : List Window) :
    LeanVM.Protocol.Verifier.wordOf ws slots = ws.foldl (fun acc w => acc ^^^ pieceV slots w) 0 := rfl

section
variable [Kraken.Labels] {env : Env} {sl : Nat → Sym} {slots : Nat → UInt64}

theorem pieceOk_eval {w : Window} {e : Sym} (h : pieceOk sl w e = true)
    (hs : (sl w.slot).eval env = (slots w.slot).toBitVec) : e.eval env = (pieceV slots w).toBitVec := by
  simp only [pieceOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hf, hl⟩, ht⟩, h⟩ := h
  apply BitVec.eq_of_toNat_eq
  rw [show (pieceV slots w).toBitVec.toNat = (pieceV slots w).toNat from rfl, pieceV_toNat slots hf hl ht]
  have hshr : (Sym.bin .shr .W64 (sl w.slot) (.lit w.fromBit)).eval env =
      (slots w.slot).toBitVec >>> w.fromBit := by
    show BinOp.apply .shr .W64 ((sl w.slot).eval env) (BitVec.ofNat 64 w.fromBit) = _
    simp only [BinOp.apply, low_W64, ext_W64, shiftCount_64 hf, hs]
    rfl
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    show (BinOp.apply .shl .W64 (BinOp.apply .bzhi .W64 ((Sym.bin .shr .W64 (sl w.slot) (.lit w.fromBit)).eval env)
      (BitVec.ofNat 64 w.len)) (BitVec.ofNat 64 w.toBit)).toNat = _
    rw [hshr]
    simp only [BinOp.apply, low_W64, ext_W64, shiftCount_64 ht]
    have hle : (2 : Nat) ^ w.len ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hl
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, low8_64 hl]
    rw [Nat.mod_eq_of_lt (a := _ % 2 ^ w.len) (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) hle)]
    rfl
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    show (BinOp.apply .shl .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 (2 ^ w.len - 1))
      ((Sym.bin .shr .W64 (sl w.slot) (.lit w.fromBit)).eval env)) (BitVec.ofNat 64 w.toBit)).toNat = _
    rw [hshr]
    simp only [BinOp.apply, low_W64, ext_W64, shiftCount_64 ht]
    have hle : (2 : Nat) ^ w.len ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hl
    have hpos := Nat.two_pow_pos w.len
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (a := 2 ^ w.len - 1) (by omega), Nat.and_comm,
      Nat.and_two_pow_sub_one_eq_mod]
    rfl
  · cases h

/-- **A word of windows, evaluated.** -/
theorem winsOk_eval : ∀ {ws : List Window} {e : Sym}, winsOk sl ws e = true →
    (∀ w ∈ ws, (sl w.slot).eval env = (slots w.slot).toBitVec) →
    e.eval env = (LeanVM.Protocol.Verifier.wordOf ws.reverse slots).toBitVec
  | [], e, h, _ => by unfold winsOk at h; cases h
  | [w], e, h, hs => by
    have h : pieceOk sl w e = true := by simpa only [winsOk] using h
    rw [pieceOk_eval h (hs w (List.mem_singleton_self w)), foldl_wordOf]
    simp
  | w :: w' :: ws, e, h, hs => by
    unfold winsOk at h
    split at h
    · rename_i heq; cases heq
    · rename_i heq
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      simp only [Bool.and_eq_true] at h
      have h1 := pieceOk_eval h.1 (hs _ List.mem_cons_self)
      have h2 := winsOk_eval h.2 fun x hx => hs x (List.mem_cons_of_mem _ hx)
      show BinOp.apply .xor .W64 _ _ = _
      rw [h1, h2, foldl_wordOf, foldl_wordOf]
      simp only [BinOp.apply, low_W64, ext_W64, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rfl
    · cases h

end

end

end ProverAsm.Layout.FillJob.Keccak
