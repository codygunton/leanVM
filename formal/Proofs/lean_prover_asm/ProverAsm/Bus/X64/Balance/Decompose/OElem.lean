module

public import ProverAsm.Bus.X64.Balance.Decompose.WalkBlocks
public import ProverAsm.Bus.X64.Balance.Decompose.Keep
public import ProverAsm.Model.Bus.Balance.Model
public import ProverX64V3Clmul.Mle.MleEval.Pre
import ProverAsm.Bus.X64.LayoutTables.Kit
import ProverAsm.Bus.X64.Balance.Decompose.BkNext

/-!
# `decompose_prove`'s owned blocks: elements of `E` by their words, and the selector's bits

- `bytes_of_lw`, `lw_of_bytes`: an element's 24 bytes are its three limbs' words.
- `esAt_snoc`: one more element at the end of a buffer.
- `lw_bit`: a bit as an element of `E`: its word, and two zero words. `bitLo_eval`, `bitHi_eval`, `bit1_eval`: the bits that the code takes from the selector.
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance
open ProverAsm.Model.Bus.Balance LeanVM.Parameters
open ProverAsm.Bus.X64.LayoutTables (esAt_of_limbs esAt_limb flatMap_one usizeAt_of_bytes bytes_of_usizeAt E_toBytes_length)

@[expose] public section

theorem lw_limb (x : E) (j : Fin 3) : lw x j.val = (x.limb j).lane.toBitVec := by
  match j with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl

/-- **An element from its limbs' words.** -/
theorem bytes_of_lw {d : DataMem} {p : BitVec 64} {x : E} (hnw : NoWrap p 24) (h : ∀ l < 3, ∀ i < 8, d.get? (p + BitVec.ofNat 64 (8 * l + i)) = some (byteOf (lw x l) i)) : BytesAt d p x.toBytes := by
  have := (esAt_of_limbs (x := x) hnw fun j => by
    have h1 := usizeAt_of_bytes (d := d) (a := p + BitVec.ofNat 64 (8 * j.val)) (x := lw x j.val) fun i hi => by rw [off_off]; exact h j.val j.isLt i hi
    rw [lw_limb] at h1
    exact h1).2
  rwa [flatMap_one] at this

/-- **An element's words.** -/
theorem lw_of_bytes {d : DataMem} {p : BitVec 64} {x : E} (hnw : NoWrap p 24) (h : BytesAt d p x.toBytes) {l : Nat} (hl : l < 3) : UsizeAt d (off p (8 * l)) (lw x l).toNat := by
  have := esAt_limb (d := d) (a := p) (x := x) ⟨by simpa using hnw, by rw [flatMap_one]; exact h⟩ ⟨l, hl⟩
  rw [show lw x l = (x.limb ⟨l, hl⟩).lane.toBitVec from lw_limb x ⟨l, hl⟩]
  exact this

/-- **One more element at the end.** -/
theorem esAt_snoc {d : DataMem} {p : BitVec 64} {xs : List E} {x : E} (h : EsAt d p xs) (hnw : NoWrap p (24 * (xs.length + 1))) (hx : BytesAt d (off p (24 * xs.length)) x.toBytes) : EsAt d p (xs ++ [x]) := by
  refine ⟨by rw [List.length_append]; exact hnw, ?_⟩
  rw [List.flatMap_append, flatMap_one]
  refine ProverAsm.Transcript.X64Tier.BytesAt.append h.2 ?_
  rw [length_flatMap_toBytes]
  exact hx

/-! ## Bits -/

/-- **A bit as an element of `E`.** -/
theorem lw_bit {v : Nat} : ∀ l < 3, lw (ofK (K.ofBits v)) l = if l = 0 then BitVec.ofNat 64 v else 0#64 := fun l hl => by
  have hl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  rcases hl with rfl | rfl | rfl
  · show (UInt64.ofNat v).toBitVec = _
    exact BitVec.eq_of_toNat_eq (by simp)
  · rfl
  · rfl

/-- The lowest bit, by a 32-bit `and`. -/
theorem and32_one (y : BitVec 64) : BinOp.apply .and .W32 y (BitVec.ofNat 64 1) = BitVec.ofNat 64 (y.toNat &&& 1) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.ofNat 64 (y.toNat &&& 1)).toNat = y.toNat % 2 := by rw [Nat.and_one_is_mod, BitVec.toNat_ofNat]; omega
  rw [h1]
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show 1 % 2 ^ 64 % 2 ^ 32 = 1 by decide, Nat.and_one_is_mod]
  omega

/-- The shift counts that the code makes of the bit's index. -/
theorem count_lo : ∀ i : Fin 64, i.val % 2 = 0 → shiftCount .W64 (BinOp.apply .merge .W8 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 i.val)) (BinOp.apply .and .W8 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 i.val)) (BitVec.ofNat 64 62))) = i.val := by
  decide +kernel
theorem count_hi : ∀ i : Fin 63, shiftCount .W64 (UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 i.val)) (BitVec.ofNat 64 1))) = i.val + 1 := by
  decide +kernel
theorem count_id : ∀ i : Fin 64, shiftCount .W64 (BitVec.ofNat 64 i.val) = i.val := by
  decide +kernel

theorem shr_count (x y : BitVec 64) : BinOp.apply .shr .W64 x y = x >>> shiftCount .W64 y := by
  simp [BinOp.apply, low, ext]

section
variable [Kraken.Labels] {env : Env} {i : Nat}

/-- The selector's bit `i`, as the code computes it at an even index. -/
theorem bitLo_eval (h : env.vars 104 = BitVec.ofNat 64 i) (hi : i < 64) (h2 : i % 2 = 0) : bitLo.eval env = BitVec.ofNat 64 (((env.vars 101).toNat >>> i) &&& 1) := by
  show BinOp.apply .and .W32 (BinOp.apply .shr .W64 (env.vars 101) _) (BitVec.ofNat 64 1) = _
  rw [and32_one, shr_count, show shiftCount .W64 _ = i from (by simp only [Sym.eval, h]; exact count_lo ⟨i, hi⟩ h2), BitVec.toNat_ushiftRight]

/-- Its bit `i + 1`. -/
theorem bitHi_eval (h : env.vars 104 = BitVec.ofNat 64 i) (hi : i < 63) : bitHi.eval env = BitVec.ofNat 64 (((env.vars 101).toNat >>> (i + 1)) &&& 1) := by
  show BinOp.apply .and .W32 (BinOp.apply .shr .W64 (env.vars 101) _) (BitVec.ofNat 64 1) = _
  rw [and32_one, shr_count, show shiftCount .W64 _ = i + 1 from (by simp only [Sym.eval, h]; exact count_hi ⟨i, hi⟩), BitVec.toNat_ushiftRight]

/-- Its bit `i`, a last one. -/
theorem bit1_eval (h : env.vars 104 = BitVec.ofNat 64 i) (hi : i < 64) :
    (Sym.bin .and .W32 (.bin .shr .W64 (.var 101) (.var 104)) (.lit 1)).eval env = BitVec.ofNat 64 (((env.vars 101).toNat >>> i) &&& 1) := by
  show BinOp.apply .and .W32 (BinOp.apply .shr .W64 (env.vars 101) (env.vars 104)) (BitVec.ofNat 64 1) = _
  rw [and32_one, shr_count, h, count_id ⟨i, hi⟩, BitVec.toNat_ushiftRight]

end

/-- The selector's bits, one more. -/
theorem selBits_take_succ {sel n i : Nat} (hi : i < n) : (selBits sel n).take (i + 1) = (selBits sel n).take i ++ [ofK (K.ofBits ((sel >>> i) &&& 1))] := by
  have hl : i < (selBits sel n).length := by simpa [selBits] using hi
  rw [List.take_add_one, List.getElem?_eq_getElem hl, Option.toList_some]
  simp [selBits]

/-- **One more bit in the buffer**: its three words. -/
theorem bits_snoc {d : DataMem} {p : BitVec 64} {sel n i : Nat} (h : EsAt d p ((selBits sel n).take i)) (hi : i < n) (hnw : NoWrap p (24 * n))
    (hw : ∀ l < 3, ∀ t < 8, d.get? (off p (24 * i) + BitVec.ofNat 64 (8 * l + t)) = some (byteOf (if l = 0 then BitVec.ofNat 64 ((sel >>> i) &&& 1) else 0#64) t)) : EsAt d p ((selBits sel n).take (i + 1)) := by
  have hl : ((selBits sel n).take i).length = i := by rw [List.length_take]; simp [selBits]; omega
  unfold NoWrap at hnw
  rw [selBits_take_succ hi]
  refine esAt_snoc h (by rw [hl]; unfold NoWrap; omega) ?_
  rw [hl]
  refine bytes_of_lw (by unfold NoWrap; rw [toNat_off (by omega)]; omega) fun l hl t ht => ?_
  rw [hw l hl t ht, lw_bit l hl]

end

end ProverAsm.Bus.X64.Balance.Decompose
