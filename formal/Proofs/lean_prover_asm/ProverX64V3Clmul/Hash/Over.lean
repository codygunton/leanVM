module

public import ProverX64V3Clmul.Hash.Cuts

/-!
# The overlay's `reserve_rehash`, x86v3clmul: the copy

`RawTable<(u32, Over)>::reserve_rehash` (`ProverX64V3Clmul.Execute.SegmentsOverClosure0`) as a
`Copy`: 48-byte entries, R15 the old `bucket_mask`, R12 `items`, the pool `.LCPI277_0`.
-/

namespace ProverX64V3Clmul.Hash

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime.HashTable

@[expose] public section

/-- `48 x` as the code computes it: `lea (x, x, 2)`, `shl $4`. -/
def mul48 (x : Sym) : Sym :=
  .bin .shl .W64 (.bin .add .W64 x (.bin .mul .W64 x (.lit 2))) (.lit 4)

/-- **The overlay's copy**: 48-byte entries, the key's 4 bytes, then the 44 bytes moved whole. -/
def over : Copy where
  K := Nat
  V := Vector UInt8 44
  dec := inferInstance
  k0 := 0
  v0 := Vector.replicate 44 0
  enc k x := u32Bytes (UInt32.ofNat k) ++ x.toList
  hash := ProverAsm.Model.Segments.foldHash
  esz := 48
  mulS := mul48
  keyA x y := .bin .add .W64 (v 21) (mul48 (.un .neg .W64 (.bin .add .W64 x (.un .ctz .W32 y))))
  offS := .bin .and .W64 (.bin .add .W64 (.lit 63) (mul48 (v 22))) (.lit 18446744073709551600)
  endS x := .bin .add .W64 (v 21) (mul48 (.un .neg .W64 x))
  rMask := .r15
  rItems := .r12
  pool := ".LCPI277_0"
  ixs := [(103, 107), (131, 135), (150, 154), (161, 165), (173, 177), (178, 182), (188, 192),
    (264, 277), (193, 197), (199, 203), (239, 252), (204, 208), (210, 214), (254, 267), (259, 272),
    (228, 233), (280, 295), (284, 301), (302, 319)]

/-- The overlay's copy's jump table (`jumpTable code`), literal. -/
def overJt : List (Nat × Nat) :=
  [(11, 319), (26, 121), (36, 309), (41, 135), (52, 61), (60, 54), (76, 104), (82, 116), (102, 50),
    (103, 135), (114, 77), (115, 107), (120, 83), (123, 155), (132, 158), (134, 177), (143, 309),
    (150, 309), (154, 307), (157, 304), (174, 165), (176, 182), (195, 277), (207, 249), (213, 261),
    (222, 267), (235, 291), (248, 197), (259, 208), (260, 252), (265, 214), (276, 301), (279, 273),
    (290, 197), (300, 273)]

end

end ProverX64V3Clmul.Hash
