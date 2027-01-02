module

public import ProverAsm.Whir.Rec.Kit.Frame
public meta import ProverAsm.Whir.Rec.Kit.Frame
import ProverAsm.Heavy

/-!
# Values of a walk

`eqW`, `ultW`, ...: the operations of a walk on 64-bit values, in plain form.

A copy by vector registers whose loads and stores do not meet at the same offsets leaves values put together from parts of two words. `dig` finds the source of a byte of such a value, and `digWord` checks that
eight bytes of a region are those of one value: `leaf_dig`. `leaf_byte` is one byte of a region at a leaf.
-/

namespace ProverAsm.Whir.Open

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit

@[expose] public section

/-- Whether the value is below `2 ^ k` by its form. -/
def small (k : Nat) : Sym → Bool
  | .un (.bytes _ n) _ _ => Nat.ble (8 * n) k
  | .load _ _ n => Nat.ble (8 * n) k
  | _ => false

/-- The source of byte `i` of a value. -/
def dig : Sym → Nat → Sym × Nat
  | .bin .add .W64 a (.bin .shl .W64 b (.lit k)), i =>
    if small k a && Nat.beq (k % 8) 0 && Nat.blt k 64 && Nat.blt i 8 then (if Nat.blt (8 * i) k then dig a i else dig b (i - k / 8)) else (.bin .add .W64 a (.bin .shl .W64 b (.lit k)), i)
  | .un (.bytes t n) w x, i => if Nat.blt i n && Nat.ble n 8 then dig x (t + i) else (.un (.bytes t n) w x, i)
  | v, i => (v, i)

/-- Whether the leaf's state has the value `v` at offset `o` of region `r`, looking through copies. -/
def digWord (A : Cut2) (S : SState) (r o : Nat) (v : Sym) : Bool :=
  Nat.ble (o + 8) (sizeAt A.toCut r) && (List.range 8).all fun i ↦ (findWrite r (o + i) (S.mem ++ S.known)).map (fun p ↦ dig p.1 p.2) == some (v, i)

end

public section

/-! ## The operations of a walk -/

theorem low64' (x : BitVec 64) : NativeRustcX64.Sym.low .W64 x = x := BitVec.setWidth_eq x
theorem ext64' (x : BitVec 64) : NativeRustcX64.Sym.ext .W64 x = x := BitVec.setWidth_eq x

theorem eqW (x y : BitVec 64) : CmpOp.eq.apply .W64 x y = decide (x = y) := by
  show (NativeRustcX64.Sym.low .W64 _ == NativeRustcX64.Sym.low .W64 _) = _
  rw [low64', low64', Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]

theorem ultW (x y : BitVec 64) : CmpOp.ult.apply .W64 x y = decide (x.toNat < y.toNat) := by
  show (NativeRustcX64.Sym.low .W64 _).ult (NativeRustcX64.Sym.low .W64 _) = _
  rw [low64', low64']; rfl

theorem addW (x y : BitVec 64) : BinOp.add.apply .W64 x y = x + y := by show NativeRustcX64.Sym.ext .W64 (NativeRustcX64.Sym.low .W64 _ + NativeRustcX64.Sym.low .W64 _) = _; rw [ext64', low64', low64']
theorem subW (x y : BitVec 64) : BinOp.sub.apply .W64 x y = x - y := by show NativeRustcX64.Sym.ext .W64 (NativeRustcX64.Sym.low .W64 _ - NativeRustcX64.Sym.low .W64 _) = _; rw [ext64', low64', low64']
theorem mulW (x y : BitVec 64) : BinOp.mul.apply .W64 x y = x * y := by show NativeRustcX64.Sym.ext .W64 (NativeRustcX64.Sym.low .W64 _ * NativeRustcX64.Sym.low .W64 _) = _; rw [ext64', low64', low64']
theorem andW (x : BitVec 64) : BinOp.and.apply .W64 x x = x := by show NativeRustcX64.Sym.ext .W64 (NativeRustcX64.Sym.low .W64 _ &&& NativeRustcX64.Sym.low .W64 _) = _; rw [ext64', low64', BitVec.and_self]
theorem shlW (x : BitVec 64) : ∀ {n : Nat}, n < 64 → BinOp.shl.apply .W64 x (BitVec.ofNat 64 n) = x <<< n := fun {n} hn ↦ by
  show NativeRustcX64.Sym.ext .W64 (NativeRustcX64.Sym.low .W64 x <<< Sym.shiftCount .W64 (BitVec.ofNat 64 n)) = _
  rw [ext64', low64', show Sym.shiftCount .W64 (BitVec.ofNat 64 n) = n from (show ∀ n : Fin 64, Sym.shiftCount .W64 (BitVec.ofNat 64 n.val) = n.val by decide) ⟨n, hn⟩]
theorem shrW (x : BitVec 64) : ∀ {n : Nat}, n < 64 → BinOp.shr.apply .W64 x (BitVec.ofNat 64 n) = x >>> n := fun {n} hn ↦ by
  show NativeRustcX64.Sym.ext .W64 (NativeRustcX64.Sym.low .W64 x >>> Sym.shiftCount .W64 (BitVec.ofNat 64 n)) = _
  rw [ext64', low64', show Sym.shiftCount .W64 (BitVec.ofNat 64 n) = n from (show ∀ n : Fin 64, Sym.shiftCount .W64 (BitVec.ofNat 64 n.val) = n.val by decide) ⟨n, hn⟩]

theorem natW {x : Nat} (h : x < 2 ^ 64) : (BitVec.ofNat 64 x).toNat = x := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
theorem ofW (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
theorem int0 (x : BitVec 64) : x + BitVec.ofInt 64 0 = x := BitVec.add_zero x

/-! ## Copies -/

theorem byte_add_shl {a b : BitVec 64} {k i : Nat} (ha : a.toNat < 2 ^ k) (h8 : k % 8 = 0) (hk : k < 64) (hi : i < 8) :
    Sym.byteOf (a + b <<< k) i = if 8 * i < k then Sym.byteOf a i else Sym.byteOf b (i - k / 8) := by
  have key : ∀ j < 8, ((a + b <<< k).toNat).testBit (8 * i + j) = if 8 * i < k then a.toNat.testBit (8 * i + j) else b.toNat.testBit (8 * (i - k / 8) + j) := fun j hj ↦ by
    have hb : (b <<< k).toNat = 2 ^ k * (b.toNat % 2 ^ (64 - k)) := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm, show 2 ^ 64 = 2 ^ k * 2 ^ (64 - k) by rw [← Nat.pow_add]; congr 1; omega, Nat.mul_mod_mul_left]
    rw [BitVec.toNat_add, hb, Nat.testBit_mod_two_pow, Nat.add_comm a.toNat, Nat.testBit_two_pow_mul_add _ ha, decide_eq_true (show 8 * i + j < 64 by omega), Bool.true_and]
    by_cases h : 8 * i < k
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega), Nat.testBit_mod_two_pow, decide_eq_true (by omega), Bool.true_and]
      congr 1
      omega
  have get : ∀ (x : BitVec 64) (i : Nat), Sym.byteOf x i = UInt8.ofNat (x.toNat / 2 ^ (8 * i) % 2 ^ 8) := fun x i ↦ by
    unfold Sym.byteOf
    apply UInt8.toNat_inj.mp
    simp
  have bits : ∀ {x y : BitVec 64} {i i' : Nat}, (∀ j < 8, x.toNat.testBit (8 * i + j) = y.toNat.testBit (8 * i' + j)) → Sym.byteOf x i = Sym.byteOf y i' := fun {x y i i'} h ↦ by
    rw [get, get]
    congr 1
    refine Nat.eq_of_testBit_eq fun j ↦ ?_
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
    by_cases hj : j < 8
    · rw [Nat.add_comm j, Nat.add_comm j, h j hj]
    · simp [hj]
  split
  · rename_i h
    exact bits fun j hj ↦ by rw [key j hj, ite_eq_left h]
  · rename_i h
    exact bits fun j hj ↦ by rw [key j hj, ite_eq_right h]

theorem byte_bytes (x : BitVec 64) {t n i : Nat} (hi : i < n) (hn : n ≤ 8) : Sym.byteOf (Sym.bytesOf x t n) i = Sym.byteOf x (t + i) := by
  have h8 : 2 ^ (8 * n) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  have hlt : x.toNat / 2 ^ (8 * t) % 2 ^ (8 * n) < 2 ^ 64 := Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) h8
  unfold Sym.byteOf Sym.bytesOf
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_ofNat']
  refine Nat.eq_of_testBit_eq fun j ↦ ?_
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
  by_cases hj : j < 8
  · rw [decide_eq_true hj, decide_eq_true (show j + 8 * i < 8 * n by omega), Bool.true_and, Bool.true_and, Bool.true_and, show j + 8 * i + 8 * t = j + 8 * (t + i) by omega]
  · simp [hj]

variable [Kraken.Labels]

theorem small_lt {env : Env} {k : Nat} : ∀ {v : Sym}, small k v = true → (v.eval env).toNat < 2 ^ k
  | .un (.bytes t n) w x, h => by
    have h : 8 * n ≤ k := Nat.ble_eq.mp h
    refine Nat.lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide) h)
    show (Sym.bytesOf _ t n).toNat < _
    unfold Sym.bytesOf
    rw [BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mod_lt _ (Nat.two_pow_pos _))
  | .load r off n, h => by
    have h : 8 * n ≤ k := Nat.ble_eq.mp h
    have h0 := Int.ofBytes_ge_zero ((List.range n).map fun i ↦ (env.mem0.get? (env.base r + BitVec.ofNat 64 (off + i))).getD 0)
    have h1 := Int.ofBytes_lt ((List.range n).map fun i ↦ (env.mem0.get? (env.base r + BitVec.ofNat 64 (off + i))).getD 0)
    rw [List.length_map, List.length_range] at h1
    refine Nat.lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide) h)
    show (BitVec.ofInt 64 _).toNat < _
    rw [BitVec.toNat_ofInt, Nat.pow_mul]
    have h2 : (256 : Int) ^ n = (((2 ^ 8) ^ n : Nat) : Int) := by push_cast; rfl
    rw [h2] at h1
    omega
  | .lit _, h | .reg _, h | .var _, h | .ptr _ _, h | .label _, h | .loadx _ _ _ _, h | .retAddr, h | .vreg _ _, h | .bin _ _ _ _, h | .tern _ _ _ _ _, h | .ite _ _ _, h => by cases h
  | .un .trunc _ _, h | .un .not _ _, h | .un .neg _ _, h | .un .bswap _ _, h | .un (.zext _) _ _, h | .un (.sext _) _ _, h | .un .popcnt _ _, h | .un .clz _ _, h | .un .ctz _ _, h | .un .bsr _ _, h => by cases h

theorem dig_ok (env : Env) (v : Sym) (i : Nat) : Sym.byteOf (v.eval env) i = Sym.byteOf ((dig v i).1.eval env) (dig v i).2 := by
  fun_induction dig v i with
  | case1 a b k i h hi ih =>
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h hi
    have e : (Sym.bin .add .W64 a (.bin .shl .W64 b (.lit k))).eval env = a.eval env + b.eval env <<< k := by
      show BinOp.add.apply .W64 (a.eval env) (BinOp.shl.apply .W64 (b.eval env) (BitVec.ofNat 64 k)) = _
      rw [addW, shlW _ h.1.2]
    rw [e, byte_add_shl (small_lt h.1.1.1) h.1.1.2 h.1.2 h.2, ite_eq_left hi, ih]
  | case2 a b k i h hi ih =>
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h hi
    have e : (Sym.bin .add .W64 a (.bin .shl .W64 b (.lit k))).eval env = a.eval env + b.eval env <<< k := by
      show BinOp.add.apply .W64 (a.eval env) (BinOp.shl.apply .W64 (b.eval env) (BitVec.ofNat 64 k)) = _
      rw [addW, shlW _ h.1.2]
    rw [e, byte_add_shl (small_lt h.1.1.1) h.1.1.2 h.1.2 h.2, ite_eq_right hi, ih]
  | case3 => rfl
  | case4 t n w x i h ih =>
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
    rw [← ih]
    exact byte_bytes _ h.1 h.2
  | case5 => rfl
  | case6 => rfl

variable {A : Cut2} {g : Nat → BitVec 64} {d d1 : MachineData} {ret : BitVec 64} {S : SState}

/-- **One byte of a region** at a leaf. -/
theorem leaf_byte (hm : Match (A.env g d ret) S d1) {r o i n : Nat} {v : Sym} {b : BitVec 64} (hb : (A.regions g)[r]? = some (b, n)) (ho : o < n) (h : findWrite r o (S.mem ++ S.known) = some (v, i)) :
    d1.dmem.get? (b + BitVec.ofNat 64 o) = some (Sym.byteOf (v.eval (A.env g d ret)) i) := by
  rw [hm.withKnownMemory.mem r b n hb o ho]
  unfold memByte
  rw [h]

/-- **A word of a region** at a leaf, looked up through copies. -/
theorem leaf_dig (hm : Match (A.env g d ret) S d1) {r o n : Nat} {v : Sym} (h : digWord A S r o v = true) {b : BitVec 64} (hb : (A.regions g)[r]? = some (b, n)) :
    WordAt d1.dmem (b + BitVec.ofNat 64 o) 8 (v.eval (A.env g d ret)).toNat := by
  simp only [digWord, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨hs, hw⟩ := h
  rw [sizeAt_of hb] at hs
  refine wordAt_of_digits (BitVec.isLt _) fun i hi ↦ ?_
  obtain ⟨⟨v', i'⟩, h1, h2⟩ := Option.map_eq_some_iff.mp (hw i hi)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, leaf_byte hm hb (by omega) h1, dig_ok, h2]
  show some (Sym.byteOf _ i) = _
  unfold Sym.byteOf
  rw [Nat.pow_mul]

end

#guard_axioms leaf_dig

end ProverAsm.Whir.Open
