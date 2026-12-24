module

public import ProverX64V3Clmul.Execute.WalkMem.ErrCopy

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): a copy through byte merges

The modes' error exit copies the `ExecError` at `144(%rsp)` (region `0`'s `152`) to the result
with overlapping moves, and two of the written values are not plain loads: the byte `8` is
`trunc (zext (load 0 160 1))`, and the move to `65` is a byte-merge chain
`bytes 0 1 x + ((bytes 1 1 x + (… << 8)) << 8)` of `x = load 0 217 8` (its top byte from
`load 0 224 8`).

- `byteSrc`: the frame byte (region `0`'s offset) that a written value's byte holds, through
  loads, `trunc` (each byte within its width), `zext` at byte `0`, `bytes j 1` and the merge
  `b + (y << 8)` of a byte `b`, and the 32-bit `a | (y << k)` of `a` zero-extended from `k` bits.
- `copiesAt'`: `copiesAt` with `byteSrc` for each written byte (also `WalkMem.exitLeafOk`'s copy
  through a second frame buffer, `AllocDyn`'s slot `752`, whose result word `8` is a 32-bit store
  of a 64-bit load).
- `Match.copy_bytes'`: its soundness, as `Match.copy_bytes`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- A value of one byte: `bytes j 1` of something. -/
def isByte : Sym → Bool
  | .un (.bytes _ 1) _ _ => true
  | _ => false

/-- A load's byte `t`: region `0`'s `o + t`, for `t < n ≤ 8`. -/
def srcLoad (o n t : Nat) : Option Nat := if t < n ∧ n ≤ 8 then some (o + t) else none

/-- `op x`'s byte `t` (`op` at width `w`): of `trunc`, byte `t` within `w` is `x`'s (a 32-bit
store of a 64-bit load); of `zext`, byte `0` is `x`'s; of `bytes j 1` (`j < 8`), byte `0` is
`x`'s byte `j`. -/
def srcUn (rec : Sym → Nat → Option Nat) (op : UnOp) (w : Width) (x : Sym) (t : Nat) :
    Option Nat :=
  match op with
  | .trunc => if 8 * t + 8 ≤ w.bits then rec x t else none
  | .zext _ => if t = 0 then rec x 0 else none
  | .bytes j n => if t = 0 ∧ n = 1 ∧ j < 8 then rec x j else none
  | _ => none

/-- The merge `b + (y << 8)`, `b` a byte: its byte `0` is `b`'s, its byte `t + 1 < 8` `y`'s
byte `t`. -/
def srcMerge (rec : Sym → Nat → Option Nat) (b y : Sym) : Nat → Option Nat
  | 0 => if isByte b then rec b 0 else none
  | t + 1 => if isByte b ∧ t < 7 then rec y t else none

/-- `b + (y << k)`, `k` the literal `8`. -/
def srcShl (rec : Sym → Nat → Option Nat) (b y : Sym) : Sym → Nat → Option Nat
  | .lit n, t => if n = 8 then srcMerge rec b y t else none
  | _, _ => none

/-- `a | (y << k)` at 32 bits, `a` zero-extended from `k` bits (`k` the literal `8` or `16`): its
bytes below `k` are `a`'s operand's, those above `y`'s (`EDX | ESI << 16`, then `CL | EDX << 8`, as
an error's bytes `8` to `11` are staged). -/
def srcOr (rec : Sym → Nat → Option Nat) : Sym → Sym → Nat → Option Nat
  | .un (.zext .W8) .W32 x, .bin .shl .W32 y (.lit 8), t =>
    if t = 0 then rec x 0 else if t < 4 then rec y (t - 1) else none
  | .un (.zext .W16) .W32 x, .bin .shl .W32 y (.lit 16), t =>
    if t < 2 then rec x t else if t < 4 then rec y (t - 2) else none
  | _, _, _ => none

/-- `b + z` at 64 bits, `z` a shift left at 64 bits. -/
def srcAdd (rec : Sym → Nat → Option Nat) (b : Sym) : Sym → Nat → Option Nat
  | .bin op w y k, t => if op = .shl ∧ w = .W64 then srcShl rec b y k t else none
  | _, _ => none

/-- One step of `byteSrc`, `rec` for the operands. -/
def byteStep (rec : Sym → Nat → Option Nat) : Sym → Nat → Option Nat
  | .load r o n, t => if r = 0 then srcLoad o n t else none
  | .un op w x, t => srcUn rec op w x t
  | .bin op w b z, t =>
    if op = .add ∧ w = .W64 then srcAdd rec b z t
    else if op = .or ∧ w = .W32 then srcOr rec b z t else none
  | _, _ => none

/-- **The frame byte a written value's byte `t` holds**, region `0`'s offset, within `fuel`
steps of `byteStep`. -/
def byteSrc : Nat → Sym → Nat → Option Nat
  | 0, _, _ => none
  | f + 1, v, t => byteStep (byteSrc f) v t

/-- **A walk copied `n` bytes** of region `0` from `o` to region `r` from `d`, each written byte
followed by `byteSrc`. -/
def copiesAt' (mem : List Write) (r d n o : Nat) : Bool :=
  (List.range n).all fun i ↦ match findWrite r (d + i) mem with
    | some (v, t) => byteSrc 32 v t == some (o + i)
    | none => false

/-! ## Soundness -/

/-- Two bytes of values are equal when their bits are. -/
theorem byteOf_eq_of_getLsbD {x y : BitVec 64} {t u : Nat}
    (h : ∀ j < 8, x.getLsbD (8 * t + j) = y.getLsbD (8 * u + j)) : Sym.byteOf x t = Sym.byteOf y u := by
  unfold Sym.byteOf
  apply UInt8.toNat.inj
  simp only [UInt8.toNat_ofNat']
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
  by_cases hj : j < 8
  · simp only [hj, decide_true, Bool.true_and]
    have := h j hj
    rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat] at this
    rwa [Nat.add_comm j, Nat.add_comm j]
  · simp [hj]


/-- A byte of a value from its `toNat`. -/
theorem byteOf_eq {x y : BitVec 64} {t u : Nat}
    (h : x.toNat / 2 ^ (8 * t) % 256 = y.toNat / 2 ^ (8 * u) % 256) :
    Sym.byteOf x t = Sym.byteOf y u := by
  unfold Sym.byteOf
  apply UInt8.toNat.inj
  simpa only [UInt8.toNat_ofNat'] using h

/-- The low byte survives a reduction modulo `2^k`, `k ≥ 8`. -/
theorem mod_pow_256 (a : Nat) {k : Nat} (hk : 8 ≤ k) : a % 2 ^ k % 256 = a % 256 :=
  Nat.mod_mod_of_dvd _ (by
    rw [show (256 : Nat) = 2 ^ 8 by norm_num]; exact Nat.pow_dvd_pow 2 hk)

theorem width_bits_ge (w : Width) : 8 ≤ w.bits := by cases w <;> decide

/-- Byte `t` survives reductions modulo `2^b` and `2^c` past it. -/
theorem mod_mod_byte (a : Nat) {b c t : Nat} (hb : 8 * t + 8 ≤ b) (hc : 8 * t + 8 ≤ c) :
    a % 2 ^ b % 2 ^ c / 2 ^ (8 * t) % 256 = a / 2 ^ (8 * t) % 256 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show (256 : Nat) = 2 ^ 8 by norm_num]
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hi : i < 8
  · have h1 : i + 8 * t < b := by omega
    have h2 : i + 8 * t < c := by omega
    simp [hi, h1, h2]
  · simp [hi]

/-- The merge's bytes past `0`: `(b + 2^8 y) mod 2^64`'s byte `t + 1` is `y`'s byte `t`. -/
theorem merge_byte {B Y t : Nat} (hB : B < 256) (ht : t < 7) :
    (B + Y * 2 ^ 8 % 2 ^ 64) % 2 ^ 64 / 2 ^ (8 * (t + 1)) % 256 = Y / 2 ^ (8 * t) % 256 := by
  have hZ : Y * 2 ^ 8 % 2 ^ 64 = 256 * (Y % 2 ^ 56) := by
    rw [Nat.mul_comm, show (2 : Nat) ^ 64 = 2 ^ 8 * 2 ^ 56 by norm_num, Nat.mul_mod_mul_left]
    norm_num
  have hW : Y % 2 ^ 56 < 2 ^ 56 := Nat.mod_lt _ (by positivity)
  have hd : (B + 256 * (Y % 2 ^ 56)) / 256 = Y % 2 ^ 56 := by omega
  have hlt : B + 256 * (Y % 2 ^ 56) < 2 ^ 64 := by omega
  rw [hZ, Nat.mod_eq_of_lt hlt, show 8 * (t + 1) = 8 + 8 * t by ring, Nat.pow_add,
    ← Nat.div_div_eq_div_mul, show (2 : Nat) ^ 8 = 256 by norm_num, hd]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show (256 : Nat) = 2 ^ 8 by norm_num]
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hi : i < 8
  · simp only [hi, decide_true, Bool.true_and]
    have h56 : i + 8 * t < 56 := by omega
    simp [h56]
  · simp [hi]

/-- The shift by `8` at 64 bits: `y · 2^8 mod 2^64`. -/
theorem shl8_toNat (y : BitVec 64) :
    (BinOp.apply .shl .W64 y (BitVec.ofNat 64 8)).toNat = y.toNat * 2 ^ 8 % 2 ^ 64 := by
  have e8 : shiftCount .W64 (BitVec.ofNat 64 8) = 8 := by decide
  simp only [BinOp.apply, e8, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq]

/-- The merge's value: `(b + (y << 8)) mod 2^64`. -/
theorem merge_toNat (b y : BitVec 64) :
    (BinOp.apply .add .W64 b (BinOp.apply .shl .W64 y (BitVec.ofNat 64 8))).toNat =
      (b.toNat + y.toNat * 2 ^ 8 % 2 ^ 64) % 2 ^ 64 := by
  rw [← shl8_toNat]
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_add]

section
variable [Kraken.Labels] {env : Env}

/-- `v`'s byte `t` is region `0`'s byte `q` (as `Env.load` reads it). -/
def Src (env : Env) (v : Sym) (t q : Nat) : Prop :=
  Sym.byteOf (v.eval env) t = (env.mem0.get? (env.base 0 + BitVec.ofNat 64 q)).getD 0

/-- A byte's value is below `256`. -/
theorem isByte_lt {b : Sym} (h : isByte b = true) : (b.eval env).toNat < 256 := by
  match b, h with
  | .un (.bytes j 1) w x, _ =>
    show (Sym.bytesOf (x.eval env) j 1).toNat < 256
    unfold Sym.bytesOf
    rw [BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mod_lt _ (by decide))

/-- The sources' contract: `rec` sound. -/
abbrev RecOk (env : Env) (rec : Sym → Nat → Option Nat) : Prop :=
  ∀ v t q, rec v t = some q → Src env v t q

theorem src_load {o n t q : Nat} (h : srcLoad o n t = some q) : Src env (.load 0 o n) t q := by
  unfold srcLoad at h
  split at h
  · rename_i hc
    cases h
    exact Sym.byteOf_load hc.1 hc.2
  · cases h

theorem src_un {rec : Sym → Nat → Option Nat} (hrec : RecOk env rec) {op : UnOp} {w : Width}
    {x : Sym} {t q : Nat} (h : srcUn rec op w x t = some q) : Src env (.un op w x) t q := by
  unfold Src
  match op, h with
  | .trunc, h' =>
    simp only [srcUn] at h'
    split at h'
    · rename_i ht
      rw [← hrec x t q h']
      apply byteOf_eq
      show (UnOp.apply .trunc w (x.eval env)).toNat / _ % 256 = _
      simp only [UnOp.apply, low, ext, BitVec.toNat_setWidth]
      have h64 : w.bits ≤ 64 := by cases w <;> decide
      exact mod_mod_byte _ ht (by omega)
    · cases h'
  | .zext w', h' =>
    simp only [srcUn] at h'
    split at h'
    · rename_i ht
      subst ht
      rw [← hrec x 0 q h']
      apply byteOf_eq
      show (UnOp.apply (.zext w') w (x.eval env)).toNat / _ % 256 = _
      simp only [UnOp.apply, low, ext, BitVec.toNat_setWidth, Nat.mul_zero, Nat.pow_zero,
        Nat.div_one, mod_pow_256 _ (show 8 ≤ 64 by decide), mod_pow_256 _ (width_bits_ge w),
        mod_pow_256 _ (width_bits_ge w')]
    · cases h'
  | .bytes j n, h' =>
    simp only [srcUn] at h'
    split at h'
    · rename_i hc
      obtain ⟨rfl, rfl, -⟩ := hc
      rw [← hrec x j q h']
      apply byteOf_eq
      show (Sym.bytesOf (x.eval env) j 1).toNat / _ % 256 = _
      unfold Sym.bytesOf
      rw [BitVec.toNat_ofNat]
      simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mul_one,
        mod_pow_256 _ (show 8 ≤ 64 by decide)]
      exact Nat.mod_mod_of_dvd _ (by norm_num)
    · cases h'
  | .not, h | .neg, h | .bswap, h | .sext _, h | .popcnt, h | .clz, h | .ctz, h | .bsr, h =>
    simp [srcUn] at h

theorem src_merge {rec : Sym → Nat → Option Nat} (hrec : RecOk env rec) {b y : Sym} {t q : Nat}
    (h : srcMerge rec b y t = some q) :
    Src env (.bin .add .W64 b (.bin .shl .W64 y (.lit 8))) t q := by
  unfold Src
  show Sym.byteOf (BinOp.apply .add .W64 (b.eval env)
    (BinOp.apply .shl .W64 (y.eval env) (BitVec.ofNat 64 8))) t = _
  cases t with
  | zero =>
    simp only [srcMerge] at h
    split at h
    · rename_i hb
      rw [← hrec b 0 q h]
      apply byteOf_eq
      have hlt := isByte_lt (env := env) hb
      rw [merge_toNat]
      simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.reducePow]
      omega
    · cases h
  | succ t =>
    simp only [srcMerge] at h
    split at h
    · rename_i hb
      rw [← hrec y t q h]
      apply byteOf_eq
      rw [merge_toNat]
      exact merge_byte (isByte_lt (env := env) hb.1) hb.2
    · cases h

theorem src_add {rec : Sym → Nat → Option Nat} (hrec : RecOk env rec) {b z : Sym} {t q : Nat}
    (h : srcAdd rec b z t = some q) : Src env (.bin .add .W64 b z) t q := by
  match z, h with
  | .bin op w y k, h =>
    simp only [srcAdd] at h
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl⟩ := hc
      match k, h with
      | .lit n, h =>
        simp only [srcShl] at h
        split at h
        · rename_i hn
          subst hn
          exact src_merge hrec h
        · cases h
      | .reg _, h | .var _, h | .ptr _ _, h | .label _, h | .load _ _ _, h | .loadx _ _ _ _, h
      | .retAddr, h | .vreg _ _, h | .bin _ _ _ _, h | .un _ _ _, h | .tern _ _ _ _ _, h
      | .ite _ _ _, h => simp [srcShl] at h
    · cases h
  | .lit _, h | .reg _, h | .var _, h | .ptr _ _, h | .label _, h | .load _ _ _, h
  | .loadx _ _ _ _, h | .retAddr, h | .vreg _ _, h | .un _ _ _, h | .tern _ _ _ _ _, h
  | .ite _ _ _, h => simp [srcAdd] at h

theorem src_or {rec : Sym → Nat → Option Nat} (hrec : RecOk env rec) {a z : Sym} {t q : Nat}
    (h : srcOr rec a z t = some q) : Src env (.bin .or .W32 a z) t q := by
  unfold Src
  unfold srcOr at h
  split at h
  · -- `zext8 x | (y << 8)`.
    rename_i x y
    split at h
    · rename_i ht
      subst ht
      rw [← hrec x 0 q h]
      apply byteOf_eq_of_getLsbD
      intro j hj
      simp only [Sym.eval, BinOp.apply, UnOp.apply, low, ext, Width.bits, shiftCount, shiftMask]
      interval_cases j <;> simp
    · split at h
      · rename_i ht0 ht
        rw [← hrec y (t - 1) q h]
        apply byteOf_eq_of_getLsbD
        intro j hj
        simp only [Sym.eval, BinOp.apply, UnOp.apply, low, ext, Width.bits, shiftCount, shiftMask]
        obtain rfl | rfl | rfl : t = 1 ∨ t = 2 ∨ t = 3 := by omega
        all_goals interval_cases j <;> simp
      · cases h
  · -- `zext16 x | (y << 16)`.
    rename_i x y
    split at h
    · rename_i ht
      rw [← hrec x t q h]
      apply byteOf_eq_of_getLsbD
      intro j hj
      simp only [Sym.eval, BinOp.apply, UnOp.apply, low, ext, Width.bits, shiftCount, shiftMask]
      obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
      all_goals interval_cases j <;> simp
    · split at h
      · rename_i ht0 ht
        rw [← hrec y (t - 2) q h]
        apply byteOf_eq_of_getLsbD
        intro j hj
        simp only [Sym.eval, BinOp.apply, UnOp.apply, low, ext, Width.bits, shiftCount, shiftMask]
        obtain rfl | rfl : t = 2 ∨ t = 3 := by omega
        all_goals interval_cases j <;> simp
      · cases h
  · cases h

/-- **One step is sound** when `rec` is. -/
theorem byteStep_spec {rec : Sym → Nat → Option Nat} (hrec : RecOk env rec) :
    RecOk env (byteStep rec) := by
  intro v t q h
  match v, h with
  | .load r o n, h =>
    simp only [byteStep] at h
    split at h
    · rename_i hr
      subst hr
      exact src_load h
    · cases h
  | .un op w x, h => exact src_un hrec h
  | .bin op w b z, h =>
    simp only [byteStep] at h
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl⟩ := hc
      exact src_add hrec h
    · split at h
      · rename_i hc
        obtain ⟨rfl, rfl⟩ := hc
        exact src_or hrec h
      · cases h
  | .lit _, h | .reg _, h | .var _, h | .ptr _ _, h | .label _, h | .loadx _ _ _ _, h
  | .retAddr, h | .vreg _ _, h | .tern _ _ _ _ _, h | .ite _ _ _, h => simp [byteStep] at h

/-- **`byteSrc` is sound**: the byte `t` of `v`'s value is region `0`'s byte at `byteSrc`. -/
theorem byteSrc_spec : ∀ (f : Nat) (v : Sym) (t q : Nat), byteSrc f v t = some q → Src env v t q
  | 0, _, _, _, h => absurd h (by simp [byteSrc])
  | f + 1, v, t, q, h => byteStep_spec (byteSrc_spec f) v t q (by rw [byteSrc] at h; exact h)

/-- **The copied bytes**: a leaf that `copiesAt'` region `r` from `d` holds there region `0`'s
bytes from `o` as they were (mapped). -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.Match.copy_bytes' {S : SState} {m' : MachineData}
    (hm : Match env S m') {r d n o : Nat} (hok : copiesAt' S.mem r d n o = true) {b : BitVec 64}
    {sz : Nat} (hb : env.regions[r]? = some (b, sz)) (hn : d + n ≤ sz)
    (hmap : ∀ i < n, (env.mem0.get? (env.base 0 + BitVec.ofNat 64 (o + i))).isSome) :
    ∀ i < n, m'.dmem.get? (b + BitVec.ofNat 64 (d + i)) =
      env.mem0.get? (env.base 0 + BitVec.ofNat 64 (o + i)) := by
  intro i hi
  have hi' := List.all_eq_true.mp hok i (List.mem_range.mpr hi)
  rw [hm.mem r b sz hb (d + i) (by omega)]
  unfold memByte
  split at hi'
  · rename_i v t hf
    rw [hf]
    show some (Sym.byteOf (v.eval env) t) = _
    have hs := byteSrc_spec (env := env) 32 v t (o + i) (by simpa using hi')
    unfold Src at hs
    rw [hs]
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hmap i hi)
    rw [hx]; rfl
  · cases hi'

end

end

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes
