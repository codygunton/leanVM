module

public import ProverX64V3Clmul.Hash.Cuts
public import ProverAsm.Runtime.Bytes

/-!
# The cache's `reserve_rehash`, x86v3clmul: the copy

`RawTable<(u64, u32)>::reserve_rehash` (`ProverX64V3Clmul.Execute.ExecuteFoldClosure03`) as a `Copy`:
16-byte entries, the key's 8 bytes, then the 8 bytes the copy moves whole (the exponent and its
padding); R12 the old `bucket_mask`, R15 `items`, the pool `.LCPI278_0`.
-/

namespace ProverX64V3Clmul.Hash

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.HashTable

@[expose] public section

/-- A `u64`'s 8 bytes (`Execute.SegWalk.u64Bytes`). -/
def bytes8 (k : UInt64) : List UInt8 := (List.range 8).map fun i ↦ UInt8.ofNat (k.toNat / 256 ^ i)

/-- `Fold`'s hash of a `u64` (`Execute.SegWalk.foldHash64`). -/
def hash64 (k : UInt64) : Nat :=
  let p := k.toNat * 0x9e3779b97f4a7c15
  (p % 2 ^ 64) ^^^ (p / 2 ^ 64)

/-- An entry's 16 bytes. -/
def enc16 (k : UInt64) (x : Vector UInt8 8) : List UInt8 := bytes8 k ++ x.toList

/-- `Fold`'s hash of the `u64` key at region 5. -/
abbrev hash8 : Sym := .bin .xor .W64 (.bin .mulhi .W64 (.load 5 0 8) foldK) (.bin .mul .W64 (.load 5 0 8) foldK)

/-- The registers of the resize: a cycle of the links'. -/
def cacheS : Reg64 → Reg64
  | .rbp => .r11
  | .r11 => .r10
  | .r10 => .r9
  | .r9 => .rdx
  | .rdx => .r13
  | .r13 => .rbp
  | r => r

/-- The registers of the in-place loop: a cycle of the links'. -/
def cacheI : Reg64 → Reg64
  | .rsi => .rdx
  | .rdx => .r8
  | .r8 => .rdi
  | .rdi => .rsi
  | r => r

/-- **The cache's copy.** -/
def cache : Copy where
  K := UInt64
  V := Vector UInt8 8
  dec := inferInstance
  k0 := 0
  v0 := Vector.replicate 8 0
  enc := enc16
  hash := hash64
  esz := 16
  mulS x := .bin .shl .W64 x (.lit 4)
  keyA x y := .bin .sub .W64 (v 21) (.bin .shl .W64 (.bin .add .W64 x (.un .ctz .W32 y)) (.lit 4))
  offS := .bin .and .W64 (.bin .add .W64 (.lit 31) (.bin .shl .W64 (v 22) (.lit 4))) (.lit 18446744073709551600)
  endS x := .bin .sub .W64 (v 21) (.bin .shl .W64 x (.lit 4))
  rMask := .r12
  rItems := .r15
  pool := ".LCPI278_0"
  ixs := [(73, 72), (77, 76), (83, 82), (90, 89), (103, 102), (131, 130), (150, 148), (161, 159), (173, 171),
    (178, 176), (188, 186), (264, 261), (193, 191), (199, 196), (239, 236), (204, 201), (210, 207), (254, 251),
    (259, 256), (228, 225), (280, 277), (284, 281), (302, 298)]
  ksz := 8
  hashS := hash8
  rS := cacheS
  rI := cacheI
  rE := .rdi

/-- The cache's copy's jump table (`jumpTable code`), literal. -/
def cacheJt : List (Nat × Nat) :=
  [(11, 298), (26, 116), (36, 289), (41, 130), (52, 61), (60, 54), (75, 99), (81, 111), (97, 50), (98, 130),
    (109, 76), (110, 102), (115, 82), (118, 149), (127, 152), (129, 171), (138, 289), (145, 289), (148, 287),
    (151, 284), (168, 159), (170, 176), (189, 261), (200, 233), (206, 245), (215, 251), (227, 273), (232, 191),
    (243, 201), (244, 236), (249, 207), (260, 281), (263, 257), (272, 191), (280, 257)]

end

public section

theorem hash64_lt (k : UInt64) : hash64 k < 2 ^ 64 := by
  have hp : k.toNat * 0x9e3779b97f4a7c15 < 2 ^ 64 * 2 ^ 64 :=
    Nat.mul_lt_mul'' k.toNat_lt (by decide)
  exact Nat.xor_lt_two_pow (Nat.mod_lt _ (by decide)) (Nat.div_lt_of_lt_mul hp)

/-- **A `u64` key's word**: the first 8 bytes of an entry. -/
theorem wordOf_u64 {d : DataMem} {b : BitVec 64} {k : UInt64} {rest : List UInt8}
    (h : BytesAt d b (bytes8 k ++ rest)) : wordOf d b 8 = k.toNat :=
  (wordAt_of_digits (n := 8) k.toNat_lt fun i hi ↦ by
    rw [h i (by simp [bytes8]; omega), List.getElem_append_left (by simp [bytes8]; omega)]
    simp [bytes8]).2

end

end ProverX64V3Clmul.Hash
