module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells.Shunt
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Model
public import Elf.X64.Sym.ReplaceLow
public import ProverX64V3Clmul.Execute.SegWalk.CellsKit.Arith

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the placed write's cells: words and values

- `pw_bytes`, `wordAt_of_bytes`, `frame_word`: a word a leaf's state holds, in memory;
- `place_bitK`, `placed_byte`: the flags' place bit at `1080` and `2c` at `1320`;
- `bit0_evalK`, `nS_eval`, `cap_cond`: the walks' values and tests.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open LeanVM.Semantics
open ProverX64V3Clmul.Execute.SegWalk.CellsKit (wordOf_add)

public section

/-! ## Words in memory -/

/-- **A word of a leaf's state at a call** (`wordOk [] []` against the cut it leaves): its bytes in
memory at the call. -/
theorem pw_bytes [Kraken.Labels] {A : Cut2} {g : Nat → BitVec 64} {d : MachineData}
    {ret : BitVec 64} {S : SState} {d1 : MachineData} (hm : Match (A.env g d ret) S d1)
    {w : Write} (h : wordOk [] [] A.toCut A.toCut S w = true) :
    ∀ i < w.n, d1.dmem.get? ((A.env g d ret).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (Sym.byteOf (w.v.eval (A.env g d ret)) i) := by
  obtain ⟨r', b, nA, -, -, -, hb, hby⟩ := wordOk_bytes (σ := []) (ex := []) (A := A.toCut)
    (B := A.toCut) (g := g) (g' := g) (d := d) (d' := d) (ret := ret) (ret' := ret)
    (fun _ _ ↦ rfl) hm h
  intro i hi
  rw [hb]
  exact hby i hi

/-- **Bytes of a value at `a`** are its word. -/
theorem wordAt_of_bytes {d : DataMem} {a x : BitVec 64} {n : Nat} (hx : x.toNat < 256 ^ n)
    (h : ∀ i < n, d.get? (a + BitVec.ofNat 64 i) = some (Sym.byteOf x i)) :
    WordAt d a n x.toNat :=
  wordAt_of_digits hx fun i hi ↦ by rw [h i hi, LibcWitness.byteOf_eq]

/-- A frame address of region `0` (from `R - 8`). -/
theorem fr_addr (R : BitVec 64) (o i : Nat) :
    R - 8#64 + BitVec.ofNat 64 (o + 8 + i) = R + BitVec.ofNat 64 o + BitVec.ofNat 64 i := by
  rw [FrameAddress.sub8_add _ _ (by omega), show o + 8 + i - 8 = o + i by omega,
    BitVec.ofNat_add, BitVec.add_assoc]

/-- **A frame word of region `0`** (`off = o + 8`) in memory: the word at `R + o`. -/
theorem frame_word {E : Env} {R : BitVec 64} (hb0 : E.base 0 = R - 8#64) {d : DataMem} {o n : Nat}
    {x : BitVec 64} (hx : x.toNat < 256 ^ n)
    (h : ∀ i < n, d.get? (E.base 0 + BitVec.ofNat 64 (o + 8 + i)) = some (Sym.byteOf x i)) :
    WordAt d (R + BitVec.ofNat 64 o) n x.toNat :=
  wordAt_of_bytes hx fun i hi ↦ by rw [← fr_addr, ← hb0]; exact h i hi

/-! ## The flags -/

/-- A byte's word is below `256`. -/
theorem byte_ltK (d : DataMem) (a : BitVec 64) : wordOf d a 1 < 256 := by
  simp only [wordOf, List.range_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.pow_zero, Nat.mul_one, Nat.add_zero]
  exact UInt8.toNat_lt _

/-- **Bit `16` of a word** of at least three bytes: bit `0` of its byte `2`. -/
theorem word_byte2K (d : DataMem) (a : BitVec 64) (n : Nat) :
    wordOf d a (2 + (1 + n)) / 2 ^ 16 % 2 = wordOf d (a + 2#64) 1 % 2 := by
  rw [wordOf_add d a 2, wordOf_add d (a + BitVec.ofNat 64 2) 1]
  have h0 : wordOf d a 2 < 256 ^ 2 := by
    rw [show 2 = 1 + 1 from rfl, wordOf_add d a 1]
    have := byte_ltK d a; have := byte_ltK d (a + BitVec.ofNat 64 1); omega
  rw [show (2 : Nat) ^ 16 = 256 ^ 2 from rfl, Nat.add_mul_div_left _ _ (by decide),
    Nat.div_eq_of_lt h0, Nat.zero_add]
  omega

/-- **Byte `3` of a four-byte word**: its bits from `24`. -/
theorem word_byte3K (d : DataMem) (a : BitVec 64) :
    wordOf d a 4 / 2 ^ 24 = wordOf d (a + 3#64) 1 := by
  rw [show (4 : Nat) = 3 + 1 from rfl, wordOf_add d a 3]
  have h0 : wordOf d a 3 < 256 ^ 3 := by
    rw [show 3 = 1 + (1 + 1) from rfl, wordOf_add d a 1, wordOf_add d (a + _) 1]
    have := byte_ltK d a; have := byte_ltK d (a + BitVec.ofNat 64 1)
    have := byte_ltK d (a + BitVec.ofNat 64 1 + BitVec.ofNat 64 1); omega
  rw [show (2 : Nat) ^ 24 = 256 ^ 3 from rfl, Nat.add_mul_div_left _ _ (by decide),
    Nat.div_eq_of_lt h0, Nat.zero_add]

variable {c : OpCtx} {mo : Vector Nat 4} {tail b8 cap out : Nat} {x : Vector Nat 2}
  {flags : KeccakFlags}

/-- **The placed write's tag**: bit `16` of the op's `u32` at `4` (`1080(%rsp)` bit `0`). -/
theorem place_bitK (h : KeccakAt c mo tail b8 cap out x flags) :
    opWord c 4 4 / 2 ^ 16 % 2 = flags.place.isSome.toNat := by
  have hb : wordOf c.m0.dmem (c.q + 1#64 + 5#64) 1 = flags.place.isSome.toNat :=
    h.1.2.2.2.2.2.1.2
  unfold opWord
  rw [show (4 : Nat) = 2 + (1 + 1) from rfl, word_byte2K,
    show c.q + BitVec.ofNat 64 4 + 2#64 = c.q + 1#64 + 5#64 by
      rw [BitVec.add_assoc, BitVec.add_assoc]; rfl, hb]
  cases flags.place.isSome <;> rfl

/-- **The placed byte `2c`**: the op's `u32` at `4` shifted by `24` (`1320(%rsp)`). -/
theorem placed_byte (h : KeccakAt c mo tail b8 cap out x flags) {cc : Fin 8}
    (hp : flags.place = some cc) : opWord c 4 4 / 2 ^ 24 = 2 * cc.val := by
  have hb : WordAt c.m0.dmem (c.q + 1#64 + 6#64) 1 (2 * cc.val) := h.1.2.2.2.2.2.2 cc hp
  unfold opWord
  rw [word_byte3K, show c.q + BitVec.ofNat 64 4 + 3#64 = c.q + 1#64 + 6#64 by
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl, hb.2]

/-! ## The walks' values -/

variable [Kraken.Labels] {env : Env}

/-- **The test of bit `0` of the flags' word's low byte** (`testb $1, 1080(%rsp)`). -/
theorem bit0_evalK {w : Nat} (hw : w < 2 ^ 64) (h : env.vars 42 = BitVec.ofNat 64 w) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.un (.bytes 0 1) .W64 (.var 42)) (.lit 1)) (.lit 0)).eval
      env = decide (w % 2 = 0) := by
  have hb : Sym.bytesOf (BitVec.ofNat 64 w) 0 1 = BitVec.ofNat 64 (w % 256) := by
    simp only [Sym.bytesOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, Nat.mul_zero, Nat.pow_zero,
      Nat.div_one, Nat.mul_one]
  simp only [SBool.eval, Sym.eval, h, UnOp.apply, hb, CmpOp.apply, BinOp.apply, low, ext,
    Width.bits]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  have h1 : w % 256 % 2 ^ 64 % 2 ^ 8 = w % 256 := by
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt w (by decide)) (by decide : 256 ≤ 2 ^ 64))]
    exact Nat.mod_eq_of_lt (Nat.mod_lt w (by decide : 256 > 0))
  rw [h1, show (1 : Nat) % 2 ^ 64 % 2 ^ 8 = 1 from rfl, Nat.and_one_is_mod,
    show (0 : Nat) % 2 ^ 64 % 2 ^ 8 = 0 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide : 2 > 0)) (by decide : 2 ≤ 2 ^ 64)),
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide : 2 > 0)) (by decide : 2 ≤ 2 ^ 8)),
    Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 256)]

/-- **The first `next`'s `end`**: `(2c + 35) >> 4` in 32 bits. -/
theorem nS_eval {pb : Nat} (h : env.vars 41 = BitVec.ofNat 64 pb) (hpb : pb < 256) :
    nS.eval env = BitVec.ofNat 64 ((pb + 35) / 16) := by
  apply BitVec.eq_of_toNat_eq
  show (BinOp.apply .shr .W32 (BinOp.apply .add .W32 (BitVec.ofNat 64 35) (env.vars 41))
    (BitVec.ofNat 64 4)).toNat = _
  have hs : shiftCount .W32 (BitVec.ofNat 64 4) = 4 := rfl
  have hu : ∀ (x : BitVec 32) (n : Nat), (x.ushiftRight n).toNat = x.toNat / 2 ^ n :=
    fun x n ↦ by rw [← Nat.shiftRight_eq_div_pow]; rfl
  rw [h]
  simp only [BinOp.apply, hs, hu, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  omega

/-- **The prior words' size test** (`16 n` against `isize::MAX`, `n` against `2^60 - 1`) with `n`
`2` or `3`: neither past, whatever RAX held. -/
theorem cap_cond (e : Sym) :
    (SBool.cmp .eq .W8 (.bin .or .W8 (.lit 9223372036854775552) (.bin .merge .W8 e (.lit 0)))
      (.lit 0)).eval env = true := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext, Width.bits,
    setWidth_replaceLow]
  rfl

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells
