module

public import ProverX64V3Clmul.Execute.ExecOnce.StrRehash.Model
public import ProverX64V3Clmul.Execute.CapFn.Values
public import ProverAsm.Runtime.X64.Topology.HashSet.Kit
import ProverAsm.Heavy

/-!
# `Fold`'s hash of a name, as the code computes it

The code keeps `Fold`'s multiplier in R10. `fS x`: a product's halves xored (`mulx` and `xor`), `foldStep`'s value (`fS_eval`). `part s c`:
the state after the first `c` bytes of `s`. The loop takes two bytes a turn (`pair_eval`), then the last byte of an odd length
(`one_eval`), then `0xff` (`end_eval`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.StrRehash

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime (WordAt)
open ProverX64V3Clmul.Execute.CapFn (mulhi_nat)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob (strFoldHash foldStep)

@[expose] public section

/-- `Fold`'s multiplier. -/
abbrev foldK : BitVec 64 := 0x9e3779b97f4a7c15#64

/-- The product of `x` by R10, its halves xored. -/
def fS (x : Sym) : Sym := .bin .xor .W64 (.bin .mulhi .W64 (.reg .r10) x) (.bin .mul .W64 (.reg .r10) x)

/-- Byte `o` of the walk's region 1. -/
def byteS (o : Nat) : Sym := .un (.zext .W8) .W32 (.load 1 o 1)

/-- A byte xored into the state. -/
def inS (o : Nat) (x : Sym) : Sym := .bin .xor .W64 (byteS o) x

/-- The second byte xored into the state after the first, as the loop computes it. -/
def in2S : Sym :=
  .bin .xor .W64 (.bin .xor .W64 (byteS 1) (.bin .mul .W64 (.reg .r10) (inS 0 (.reg .rdx))))
    (.bin .mulhi .W64 (.reg .r10) (inS 0 (.reg .rdx)))

/-- The hash from the state `x`. -/
def endS (x : Sym) : Sym := fS (.bin .xor .W64 x (.lit 255))

/-- **`Fold`'s state after the first `c` bytes of `s`.** -/
def part (s : String) (c : Nat) : Nat := (s.toUTF8.toList.take c).foldl (fun h b ↦ foldStep h b.toNat) 0

end

public section

variable [Kraken.Labels] {env : Env} {x : Sym} {h c : Nat} {s : String}

omit [Kraken.Labels] in
theorem xor64 (x y : BitVec 64) : BinOp.apply .xor .W64 x y = x ^^^ y := by simp only [BinOp.apply, low_W64, ext_W64]

/-- **`Fold`'s step.** -/
theorem fS_eval (hk : env.regs .r10 = foldK) {y : Nat} (hx : (x.eval env).toNat = h ^^^ y) :
    ((fS x).eval env).toNat = foldStep h y := by
  have hlt : h ^^^ y < 2 ^ 64 := hx ▸ BitVec.isLt _
  have e1 : (BinOp.apply .mulhi .W64 (env.regs .r10) (x.eval env)).toNat =
      (h ^^^ y) % 2 ^ 64 * 0x9e3779b97f4a7c15 / 2 ^ 64 := by
    rw [mulhi_nat, hk, hx, Nat.mod_eq_of_lt hlt, Nat.mul_comm]
    rfl
  have e2 : (BinOp.apply .mul .W64 (env.regs .r10) (x.eval env)).toNat =
      (h ^^^ y) % 2 ^ 64 * 0x9e3779b97f4a7c15 % 2 ^ 64 := by
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.toNat_mul, hk, hx, Nat.mod_eq_of_lt hlt, Nat.mul_comm]
    rfl
  show (BinOp.apply .xor .W64 _ _).toNat = _
  rw [xor64, BitVec.toNat_xor, Nat.xor_comm]
  exact congrArg₂ _ e2 e1

theorem byte_eval {o : Nat} {a : BitVec 64} {n : Nat} {b : UInt8} (hr : env.regions[1]? = some (a, n))
    (hb : env.mem0.get? (a + BitVec.ofNat 64 o) = some b) : ((byteS o).eval env).toNat = b.toNat := by
  have hl : env.load 1 o 1 = BitVec.ofNat 64 b.toNat := by
    have hlt := b.toNat_lt
    have hx : (BitVec.ofNat 64 b.toNat).toNat = b.toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide))]
    have hw : WordAt env.mem0 (a + BitVec.ofNat 64 o) 1 (BitVec.ofNat 64 b.toNat).toNat :=
      ProverAsm.Runtime.Hrk.wordAt_of_bytes (by rw [hx]; exact hlt) fun i hi ↦ by
        obtain rfl : i = 0 := by omega
        rw [show a + BitVec.ofNat 64 o + BitVec.ofNat 64 0 = a + BitVec.ofNat 64 o from BitVec.add_zero _, hb, byteOf, hx, Nat.mul_zero,
          Nat.pow_zero, Nat.div_one, UInt8.ofNat_toNat]
    rw [hx] at hw
    exact ProverAsm.Runtime.Hrk.load_word (by rw [Env.base_eq hr]) hw
  show (UnOp.apply (.zext .W8) .W32 (env.load 1 o 1)).toNat = _
  rw [hl]
  have key : ∀ y : BitVec 8, (UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 y.toNat)).toNat = y.toNat := by decide
  exact key b.toBitVec

theorem inS_eval {o : Nat} {a : BitVec 64} {n : Nat} {b : UInt8} (hr : env.regions[1]? = some (a, n))
    (hb : env.mem0.get? (a + BitVec.ofNat 64 o) = some b) (hx : (x.eval env).toNat = h) :
    ((inS o x).eval env).toNat = h ^^^ b.toNat := by
  show (BinOp.apply .xor .W64 _ _).toNat = _
  rw [xor64, BitVec.toNat_xor, byte_eval hr hb, hx, Nat.xor_comm]

omit [Kraken.Labels] in
/-- One more byte. -/
theorem part_succ {b : UInt8} (hb : s.toUTF8.toList[c]? = some b) : part s (c + 1) = foldStep (part s c) b.toNat := by
  unfold part
  rw [List.take_add_one, hb, List.foldl_append]
  rfl

/-- **The last byte of an odd length.** -/
theorem one_eval {a : BitVec 64} {n : Nat} {b : UInt8} (hk : env.regs .r10 = foldK) (hr : env.regions[1]? = some (a, n))
    (hb : env.mem0.get? (a + BitVec.ofNat 64 0) = some b) (hs : s.toUTF8.toList[c]? = some b)
    (hx : (env.regs .rdx).toNat = part s c) : ((fS (inS 0 (.reg .rdx))).eval env).toNat = part s (c + 1) := by
  rw [part_succ hs]
  exact fS_eval hk (inS_eval hr hb hx)

/-- **Two bytes.** -/
theorem pair_eval {a : BitVec 64} {n : Nat} {b0 b1 : UInt8} (hk : env.regs .r10 = foldK) (hr : env.regions[1]? = some (a, n))
    (h0 : env.mem0.get? (a + BitVec.ofNat 64 0) = some b0) (h1 : env.mem0.get? (a + BitVec.ofNat 64 1) = some b1)
    (hs0 : s.toUTF8.toList[c]? = some b0) (hs1 : s.toUTF8.toList[c + 1]? = some b1)
    (hx : (env.regs .rdx).toNat = part s c) : ((fS in2S).eval env).toNat = part s (c + 2) := by
  have h2 := one_eval hk hr h0 hs0 hx
  rw [part_succ (c := c + 1) hs1]
  refine fS_eval hk ?_
  have e : in2S.eval env = (byteS 1).eval env ^^^ (fS (inS 0 (.reg .rdx))).eval env := by
    show BinOp.apply .xor .W64 (BinOp.apply .xor .W64 _ _) _ = _ ^^^ BinOp.apply .xor .W64 _ _
    rw [xor64, xor64, xor64, BitVec.xor_assoc]
    congr 1
    exact BitVec.xor_comm _ _
  rw [e, BitVec.toNat_xor, byte_eval hr h1, h2, Nat.xor_comm]

/-- **The end**: `0xff`, for the whole name. -/
theorem end_eval (hk : env.regs .r10 = foldK) (hx : (x.eval env).toNat = part s s.utf8ByteSize) :
    ((endS x).eval env).toNat = strFoldHash s := by
  have h1 : part s s.utf8ByteSize = s.toUTF8.toList.foldl (fun h b ↦ foldStep h b.toNat) 0 := by
    unfold part
    rw [List.take_of_length_le (Nat.le_of_eq (name_len s))]
  unfold strFoldHash
  rw [← h1]
  refine fS_eval hk ?_
  show (BinOp.apply .xor .W64 (x.eval env) (BitVec.ofNat 64 255)).toNat = _
  rw [xor64, BitVec.toNat_xor, hx]
  rfl

end

end ProverX64V3Clmul.Execute.ExecOnce.StrRehash
