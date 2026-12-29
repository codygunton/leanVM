module

public import ProverX64V3Clmul.Hash.CutsDef

/-!
# The links' `reserve_rehash`, x86v3clmul: the copy

`RawTable<(u32, Vec<u32>)>::reserve_rehash` (`ProverX64V3Clmul.Execute.ExecuteFoldClosure02`) as a
`Copy`: 32-byte entries, R12 the old `bucket_mask`, R15 `items`, the pool `.LCPI275_0`.
-/

namespace ProverX64V3Clmul.Hash

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime.HashTable

@[expose] public section

/-- **The links' copy** (`Mem`'s and `Segment`'s links): 32-byte entries. -/
def links : Copy where
  K := UInt32
  V := Vector UInt8 28
  dec := inferInstance
  k0 := 0
  v0 := Vector.replicate 28 0
  enc := enc32
  hash := foldHash32
  esz := 32
  mulS x := .bin .shl .W64 x (.lit 5)
  keyA x y := .bin .sub .W64 (v 21) (.bin .shl .W64 (.bin .add .W64 x (.un .ctz .W32 y)) (.lit 5))
  offS := .bin .and .W64 (.bin .add .W64 (.lit 47) (.bin .shl .W64 (v 22) (.lit 5))) (.lit 18446744073709551584)
  endS x := .bin .sub .W64 (v 21) (.bin .shl .W64 x (.lit 5))
  rMask := .r12
  rItems := .r15
  pool := linksPoolLabel
  ixs := []

/-- The links' copy's jump table (`jumpTable code`), literal. -/
def linksJt : List (Nat × Nat) :=
  [(11, 302), (26, 117), (36, 292), (41, 131), (52, 61), (60, 54), (76, 100), (82, 112), (98, 50),
    (99, 131), (110, 77), (111, 103), (116, 83), (119, 151), (128, 154), (130, 173), (139, 292),
    (146, 292), (150, 290), (153, 287), (170, 161), (172, 178), (191, 264), (203, 236), (209, 248),
    (218, 254), (230, 276), (235, 193), (246, 204), (247, 239), (252, 210), (263, 284), (266, 260),
    (275, 193), (283, 260)]

end

end ProverX64V3Clmul.Hash
