module

public import ProverX64V3Clmul.Hash.Cuts
public meta import ProverX64V3Clmul.Hash.Cuts
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.Cfg.EdgeFast
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# The links' `reserve_rehash`, x86v3clmul: the walks (the entry and the resize)

Each cut's walk to the next cuts, checked by the kernel (`sym_walk`), over the literal jump table `jt`.
-/

namespace ProverX64V3Clmul.Hash

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.ExecuteFoldClosure02 (code)

set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code jt cuts entry.i entry.S
sym_walk w33 := run code jt cuts c33.i c33.S
sym_walk w42 := run code jt cuts c42.i c42.S
sym_walk w54 := run code jt cuts c54.i c54.S
sym_walk w61 := run code jt cuts c61.i c61.S
sym_walk w73 := run code jt cuts c73.i c73.S
sym_walk w103 := run code jt cuts c103.i c103.S
sym_walk w77 := run code jt cuts c77.i c77.S
sym_walk w83 := run code jt cuts c83.i c83.S
sym_walk w90 := run code jt cuts c90.i c90.S
sym_walk w131 := run code jt cuts c131.i c131.S
sym_walk w150 := run code jt cuts c150.i c150.S

/-- The panic's call (`.LBB275_42`): RSP 8 into the 8 bytes below it. -/
def stopS : SState := init [8] [(.rsp, .ptr 0 8)]

sym_walk wStop302 := run code jt [] 302 stopS

/-! ## The leaves' writes -/

theorem w54_mem : w54.S0.mem = [] := by heavy_decide
theorem w33_mem0 : w33.S0.mem = [] := by heavy_decide
theorem w42_mem0 : w42.S0.mem = [] := by heavy_decide
theorem w61_mem0 : w61.S0.mem = [] := by heavy_decide
theorem w73_mem1 : w73.S1.mem = [] := by heavy_decide
theorem w77_mem0 : w77.S0.mem = [] := by heavy_decide
theorem w77_mem1 : w77.S1.mem = [] := by heavy_decide
theorem w150_mem0 : w150.S0.mem = [] := by heavy_decide

/-! ## The edges' checks

Each leaf at a cut: its ghosts' substitution `σ` and the check of the edge (`edgeOkF`, its writes'
ranges `limOk`). -/

/-! ### From the entry -/

-- leaf 0: at 302 S0
-- leaf 1: ret S1 lim := [(1, (16, 24)), (0, (64, 112))]
/-- 0 → 161 (leaf 2). -/
def σ0_2 : List (Nat × Sym) :=
  [(22, (.load 1 8 8)), (23, (.load 1 24 8)), (21, (.load 1 0 8)), (42, (.bin .sub .W64 (.bin .and .W64 (.bin .add .W64 (.load 1 8 8) (.lit 1)) (.lit 18446744073709551608)) (.bin .shr .W64 (.bin .add .W64 (.load 1 8 8) (.lit 1)) (.lit 3)))), (43, (.bin .add .W64 (.load 1 8 8) (.lit 1))), (44, (.bin .sub .W64 (.bin .sub .W64 (.bin .shr .W64 (.bin .add .W64 (.load 1 8 8) (.lit 1)) (.lit 4)) (.lit 18446744073709551615)) (.ite (.cmp   (.ult)   (Width.W64)   (.bin     (.and)     (Width.W32)     (.un       (.trunc)       (Width.W32)       (.bin         (.add)         (Width.W64)         (.load 1 8 8)         (.lit 1)))     (.lit 15))   (.lit 1)) (.lit 1) (.lit 0)))), (45, (.lit 0)), (46, (.bin .and .W64 (.lit 2305843009213693950) (.bin .sub .W64 (.bin .sub .W64 (.bin .shr .W64 (.bin .add .W64 (.load 1 8 8) (.lit 1)) (.lit 4)) (.lit 18446744073709551615)) (.ite (.cmp   (.ult)   (Width.W64)   (.bin     (.and)     (Width.W32)     (.un       (.trunc)       (Width.W32)       (.bin         (.add)         (Width.W64)         (.load 1 8 8)         (.lit 1)))     (.lit 15))   (.lit 1)) (.lit 1) (.lit 0))))), (31, (.bin .add .W64 (.load 1 0 8) (.lit 0)))]

theorem ok0_2 : (edgeOkF 21 σ0_2 entry c161 5 wEntry.S2 [(0, (64, 112))] &&
    limOk entry [(0, (64, 112))]) = true := by
  heavy_decide

/-- 0 → 173 (leaf 3). -/
def σ0_3 : List (Nat × Sym) :=
  [(22, (.load 1 8 8)), (23, (.load 1 24 8)), (21, (.load 1 0 8)), (42, (.bin .sub .W64 (.bin .and .W64 (.bin .add .W64 (.load 1 8 8) (.lit 1)) (.lit 18446744073709551608)) (.bin .shr .W64 (.bin .add .W64 (.load 1 8 8) (.lit 1)) (.lit 3)))), (43, (.bin .add .W64 (.load 1 8 8) (.lit 1))), (45, (.lit 0)), (31, (.bin .add .W64 (.load 1 0 8) (.lit 0)))]

theorem ok0_3 : (edgeOkF 21 σ0_3 entry c173 5 wEntry.S3 [(0, (64, 112))] &&
    limOk entry [(0, (64, 112))]) = true := by
  heavy_decide

-- leaf 4: call _RINvMsa_NtCs3BTM885 ->33 S4 lim := [(0, (0, 112))]

/-! ### From `c33` -/

-- leaf 0: ret S0 lim := []
/-- 33 → 131 (leaf 1). -/
def σ33_1 : List (Nat × Sym) :=
  []

theorem ok33_1 : (edgeOkF 21 σ33_1 c33 c131 5 w33.S1 [(0, (24, 32))] &&
    limOk c33 [(0, (24, 32))]) = true := by
  heavy_decide

/-- 33 → 42 (leaf 2). -/
def σ33_2 : List (Nat × Sym) :=
  [(21, (v 21))]

theorem ok33_2 : (edgeOkF 21 σ33_2 c33 c42 5 w33.S1 [(0, (24, 32))] &&
    limOk c33 [(0, (24, 32))]) = true := by
  heavy_decide

/-! ### From `c42` -/

/-- 42 → 61 (leaf 0). -/
def σ42_0 : List (Nat × Sym) :=
  [(27, (.lit 0)), (30, (v 21)), (29, (v 23)), (28, (.un (.not) .W32 (msk 5))), (31, (.bin .add .W64 (.bin .sub .W64 (v 21) (.bin .shl .W64 (.bin .add .W64 (.lit 0) (.un (.ctz) .W32 (.un (.not) .W32 (msk 5)))) (.lit 5))) (.lit 18446744073709551584)))]

theorem ok42_0 : (edgeOkF 21 σ42_0 c42 c61 5 w42.S0 [] &&
    limOk c42 []) = true := by
  heavy_decide

/-- 42 → 54 (leaf 1). -/
def σ42_1 : List (Nat × Sym) :=
  [(27, (.lit 0)), (30, (v 21)), (29, (v 23)), (31, (.bin .add .W64 (v 21) (.lit 16)))]

theorem ok42_1 : (edgeOkF 21 σ42_1 c42 c54 5 w42.S0 [] &&
    limOk c42 []) = true := by
  heavy_decide

/-! ### From `c54` -/

/-- 54 → 54 (leaf 0). -/
def σ54_0 : List (Nat × Sym) :=
  [(27, (.bin .add .W64 (.lit 16) (v 27))), (30, (.bin .add .W64 (.lit 16) (v 30))), (31, (.bin .add .W64 (.bin .add .W64 (.lit 16) (v 30)) (.lit 16)))]

theorem ok54_0 : (edgeOkF 21 σ54_0 c54 c54 5 w54.S0 [] &&
    limOk c54 []) = true := by
  heavy_decide

/-- 54 → 61 (leaf 1). -/
def σ54_1 : List (Nat × Sym) :=
  [(27, (.bin .add .W64 (.lit 16) (v 27))), (30, (.bin .add .W64 (.lit 16) (v 30))), (28, (.bin .merge .W16 (msk 5) (.bin .xor .W16 (msk 5) (.lit 18446744073709551615)))), (31, (.bin .add .W64 (.bin .sub .W64 (v 21) (.bin .shl .W64 (.bin .add .W64 (.bin .add .W64 (.lit 16) (v 27)) (.un (.ctz) .W32 (.bin .merge .W16 (msk 5) (.bin .xor .W16 (msk 5) (.lit 18446744073709551615))))) (.lit 5))) (.lit 18446744073709551584)))]

theorem ok54_1 : (edgeOkF 21 σ54_1 c54 c61 5 w54.S0 [] &&
    limOk c54 []) = true := by
  heavy_decide

/-! ### From `c61` -/

/-- 61 → 73 (leaf 0). -/
def σ61_0 : List (Nat × Sym) :=
  [(39, (.bin .add .W64 (v 27) (.un (.ctz) .W32 (v 28)))), (36, (.bin .xor .W64 (.bin .mulhi .W64 (.lit 11400714819323198485) (.load 5 0 4)) (.bin .mul .W64 (.lit 11400714819323198485) (.load 5 0 4)))), (34, (.bin .and .W64 (v 25) (.bin .xor .W64 (.bin .mulhi .W64 (.lit 11400714819323198485) (.load 5 0 4)) (.bin .mul .W64 (.lit 11400714819323198485) (.load 5 0 4))))), (31, (.bin .add .W64 (v 24) (.bin .and .W64 (v 25) (.bin .xor .W64 (.bin .mulhi .W64 (.lit 11400714819323198485) (.load 5 0 4)) (.bin .mul .W64 (.lit 11400714819323198485) (.load 5 0 4))))))]

theorem ok61_0 : (edgeOkF 21 σ61_0 c61 c73 5 w61.S0 [] &&
    limOk c61 []) = true := by
  heavy_decide

/-! ### From `c73` -/

/-- 73 → 103 (leaf 0). -/
def σ73_0 : List (Nat × Sym) :=
  [(35, (.lit 16)), (31, (.bin .add .W64 (v 24) (.bin .and .W64 (.bin .add .W64 (.lit 16) (v 34)) (v 25))))]

theorem ok73_0 : (edgeOkF 21 σ73_0 c73 c103 5 w73.S0 [(0, (16, 24))] &&
    limOk c73 [(0, (16, 24))]) = true := by
  heavy_decide

/-- 73 → 77 (leaf 1). -/
def σ73_1 : List (Nat × Sym) :=
  [(37, (msk 5)), (31, (.bin .add .W64 (v 24) (.bin .and .W64 (.bin .add .W64 (v 34) (.un (.ctz) .W32 (msk 5))) (v 25)))), (24, (v 24))]

theorem ok73_1 : (edgeOkF 21 σ73_1 c73 c77 5 w73.S1 [] &&
    limOk c73 []) = true := by
  heavy_decide

/-! ### From `c103` -/

/-- 103 → 77 (leaf 0). -/
def σ103_0 : List (Nat × Sym) :=
  [(34, (.bin .and .W64 (.bin .add .W64 (v 35) (v 34)) (v 25))), (37, (msk 5)), (31, (.bin .add .W64 (v 24) (.bin .and .W64 (.bin .add .W64 (.bin .and .W64 (.bin .add .W64 (v 35) (v 34)) (v 25)) (.un (.ctz) .W32 (msk 5))) (v 25)))), (24, (v 24))]

theorem ok103_0 : (edgeOkF 21 σ103_0 c103 c77 5 w103.S0 [(0, (16, 24))] &&
    limOk c103 [(0, (16, 24))]) = true := by
  heavy_decide

/-- 103 → 103 (leaf 1). -/
def σ103_1 : List (Nat × Sym) :=
  [(34, (.bin .and .W64 (.bin .add .W64 (v 35) (v 34)) (v 25))), (35, (.bin .add .W64 (.lit 16) (v 35))), (31, (.bin .add .W64 (v 24) (.bin .and .W64 (.bin .add .W64 (.bin .add .W64 (.lit 16) (v 35)) (.bin .and .W64 (.bin .add .W64 (v 35) (v 34)) (v 25))) (v 25))))]

theorem ok103_1 : (edgeOkF 21 σ103_1 c103 c103 5 w103.S0 [(0, (16, 24))] &&
    limOk c103 [(0, (16, 24))]) = true := by
  heavy_decide

/-! ### From `c77` -/

/-- 77 → 83 (leaf 0). -/
def σ77_0 : List (Nat × Sym) :=
  [(38, (.un (.ctz) .W32 (msk 6))), (31, (.bin .add .W64 (v 24) (.un (.ctz) .W32 (msk 6))))]

theorem ok77_0 : (edgeOkF 21 σ77_0 c77 c83 5 w77.S0 [] &&
    limOk c77 []) = true := by
  heavy_decide

/-- 77 → 83 (leaf 1). -/
def σ77_1 : List (Nat × Sym) :=
  [(38, (.bin .and .W64 (.bin .add .W64 (v 34) (.un (.ctz) .W32 (v 37))) (v 25))), (31, slotAddr)]

theorem ok77_1 : (edgeOkF 21 σ77_1 c77 c83 5 w77.S1 [] &&
    limOk c77 []) = true := by
  heavy_decide

/-! ### From `c83` -/

/-- 83 → 90 (leaf 0). -/
def σ83_0 : List (Nat × Sym) :=
  [(29, (.bin .sub .W64 (v 29) (.lit 1))), (28, (.bin .and .W32 (v 28) (.bin .sub .W32 (v 28) (.lit 1)))), (41, (.bin .shr .W64 (v 36) (.lit 57))), (40, (.bin .and .W64 (.bin .add .W64 (v 38) (.lit 18446744073709551600)) (v 25))), (31, (.bin .add .W64 (.bin .add .W64 (v 24) (.bin .and .W64 (.bin .add .W64 (v 38) (.lit 18446744073709551600)) (v 25))) (.lit 16))), (32, (.bin .add .W64 (v 24) (.bin .shl .W64 (.un (.not) .W64 (v 38)) (.lit 5)))), (33, (.bin .add .W64 (v 21) (.bin .shl .W64 (.un (.not) .W64 (v 39)) (.lit 5))))]

theorem ok83_0 : (edgeOkF 21 σ83_0 c83 c90 5 w83.S0 [(5, (0, 1))] &&
    limOk c83 [(5, (0, 1))]) = true := by
  heavy_decide

/-! ### From `c90` -/

/-- 90 → 61 (leaf 0). -/
def σ90_0 : List (Nat × Sym) :=
  [(31, (.bin .add .W64 keyAddr (.lit 18446744073709551584)))]

theorem ok90_0 : (edgeOkF 21 σ90_0 c90 c61 5 w90.S0 [(6, (0, 32)), (5, (0, 1))] &&
    limOk c90 [(6, (0, 32)), (5, (0, 1))]) = true := by
  heavy_decide

/-- 90 → 54 (leaf 1). -/
def σ90_1 : List (Nat × Sym) :=
  [(31, (.bin .add .W64 (v 30) (.lit 16)))]

theorem ok90_1 : (edgeOkF 21 σ90_1 c90 c54 5 w90.S0 [(6, (0, 32)), (5, (0, 1))] &&
    limOk c90 [(6, (0, 32)), (5, (0, 1))]) = true := by
  heavy_decide

/-- 90 → 131 (leaf 2). -/
def σ90_2 : List (Nat × Sym) :=
  []

theorem ok90_2 : (edgeOkF 21 σ90_2 c90 c131 5 w90.S1 [(6, (0, 32)), (5, (0, 1))] &&
    limOk c90 [(6, (0, 32)), (5, (0, 1))]) = true := by
  heavy_decide

/-! ### From `c131` -/

-- leaf 0: ret S0 lim := [(1, (0, 24))]
-- leaf 1: ret S1 lim := [(1, (0, 24))]
-- leaf 2: call free ->150 S2 lim := [(0, (0, 8)), (1, (0, 24))]

/-! ### From `c150` -/

-- leaf 0: ret S0 lim := []

end

end ProverX64V3Clmul.Hash
