module

public import ProverX64V3Clmul.Hash.Cuts
public meta import ProverX64V3Clmul.Hash.Cuts
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.Cfg.EdgeFast
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# The links' `reserve_rehash`, x86v3clmul: the walks (the in-place rehash)

Each cut's walk to the next cuts, checked by the kernel (`sym_walk`), over the literal jump table `jt`.
-/

namespace ProverX64V3Clmul.Hash

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.ExecuteFoldClosure02 (code)

set_option Elab.async false

@[expose] public section

sym_walk w178 := run code jt cuts c178.i c178.S
sym_walk w161 := run code jt cuts c161.i c161.S
sym_walk w173 := run code jt cuts c173.i c173.S
sym_walk w188 := run code jt cuts c188.i c188.S
sym_walk w264 := run code jt cuts c264.i c264.S
sym_walk w193 := run code jt cuts c193.i c193.S
sym_walk w199 := run code jt cuts c199.i c199.S
sym_walk w239 := run code jt cuts c239.i c239.S
sym_walk w204 := run code jt cuts c204.i c204.S
sym_walk w210 := run code jt cuts c210.i c210.S
sym_walk w254 := run code jt cuts c254.i c254.S
sym_walk w259 := run code jt cuts c259.i c259.S
sym_walk w228 := run code jt cuts c228.i c228.S
sym_walk w280 := run code jt cuts c280.i c280.S
sym_walk w284 := run code jt cuts c284.i c284.S

/-! ## The leaves' writes -/

theorem w188_mem0 : w188.S0.mem = [] := by heavy_decide
theorem w264_mem0 : w264.S0.mem = [] := by heavy_decide
theorem w264_mem1 : w264.S1.mem = [] := by heavy_decide
theorem w193_mem0 : w193.S0.mem = [] := by heavy_decide
theorem w199_mem0 : w199.S0.mem = [] := by heavy_decide
theorem w199_mem1 : w199.S1.mem = [] := by heavy_decide
theorem w239_mem0 : w239.S0.mem = [] := by heavy_decide
theorem w204_mem0 : w204.S0.mem = [] := by heavy_decide
theorem w204_mem1 : w204.S1.mem = [] := by heavy_decide
theorem w210_mem0 : w210.S0.mem = [] := by heavy_decide

/-! ## The edges' checks

Each leaf at a cut: its ghosts' substitution `σ` and the check of the edge (`edgeOkF`, its writes'
ranges `limOk`). -/

/-! ### From `c161` -/

/-- 161 → 161 (leaf 0). -/
def σ161_0 : List (Nat × Sym) :=
  [(45, (.bin .add .W64 (.lit 32) (v 45))), (46, (.bin .add .W64 (.lit 18446744073709551614) (v 46))), (31, (.bin .add .W64 (v 21) (.bin .add .W64 (.lit 32) (v 45))))]

theorem ok161_0 : (edgeOkF 21 σ161_0 c161 c161 5 w161.S0 [(5, (0, 32))] &&
    limOk c161 [(5, (0, 32))]) = true := by
  heavy_decide

/-- 161 → 178 (leaf 1). -/
def σ161_1 : List (Nat × Sym) :=
  []

theorem ok161_1 : (edgeOkF 21 σ161_1 c161 c178 5 w161.S1 [(5, (0, 32))] &&
    limOk c161 [(5, (0, 32))]) = true := by
  heavy_decide

/-- 161 → 173 (leaf 2). -/
def σ161_2 : List (Nat × Sym) :=
  [(45, (.bin .add .W64 (.lit 32) (v 45))), (31, (.bin .add .W64 (v 21) (.bin .add .W64 (.lit 32) (v 45))))]

theorem ok161_2 : (edgeOkF 21 σ161_2 c161 c173 5 w161.S1 [(5, (0, 32))] &&
    limOk c161 [(5, (0, 32))]) = true := by
  heavy_decide

/-! ### From `c173` -/

/-- 173 → 178 (leaf 0). -/
def σ173_0 : List (Nat × Sym) :=
  []

theorem ok173_0 : (edgeOkF 21 σ173_0 c173 c178 5 w173.S0 [(5, (0, 16))] &&
    limOk c173 [(5, (0, 16))]) = true := by
  heavy_decide

/-! ### From `c178` -/

-- leaf 0: call memmove ->188 S0 lim := [(0, (0, 8))]

/-! ### From `c188` -/

/-- 188 → 264 (leaf 0). -/
def σ188_0 : List (Nat × Sym) :=
  [(47, (.lit 0)), (31, (.bin .add .W64 (v 21) (.lit 0)))]

theorem ok188_0 : (edgeOkF 21 σ188_0 c188 c264 5 w188.S0 [] &&
    limOk c188 []) = true := by
  heavy_decide

/-! ### From `c264` -/

/-- 264 → 284 (leaf 0). -/
def σ264_0 : List (Nat × Sym) :=
  []

theorem ok264_0 : (edgeOkF 21 σ264_0 c264 c284 5 w264.S0 [] &&
    limOk c264 []) = true := by
  heavy_decide

/-- 264 → 264 (leaf 1). -/
def σ264_1 : List (Nat × Sym) :=
  [(47, (.bin .add .W64 (v 47) (.lit 1))), (31, (.bin .add .W64 (v 21) (.bin .add .W64 (v 47) (.lit 1))))]

theorem ok264_1 : (edgeOkF 21 σ264_1 c264 c264 5 w264.S0 [] &&
    limOk c264 []) = true := by
  heavy_decide

/-- 264 → 193 (leaf 2). -/
def σ264_2 : List (Nat × Sym) :=
  [(48, (.bin .add .W64 (v 21) (.bin .shl .W64 (.un (.not) .W64 (v 47)) (.lit 5)))), (49, (.bin .sub .W64 (v 21) (.bin .shl .W64 (v 47) (.lit 5)))), (31, (.bin .add .W64 (.bin .sub .W64 (v 21) (.bin .shl .W64 (v 47) (.lit 5))) (.lit 18446744073709551584)))]

theorem ok264_2 : (edgeOkF 21 σ264_2 c264 c193 5 w264.S1 [] &&
    limOk c264 []) = true := by
  heavy_decide

/-! ### From `c193` -/

/-- 193 → 199 (leaf 0). -/
def σ193_0 : List (Nat × Sym) :=
  [(50, (.bin .xor .W64 (.bin .mulhi .W64 (.lit 11400714819323198485) (.load 5 0 4)) (.bin .mul .W64 (.lit 11400714819323198485) (.load 5 0 4)))), (51, (.bin .and .W64 (v 22) (.bin .xor .W64 (.bin .mulhi .W64 (.lit 11400714819323198485) (.load 5 0 4)) (.bin .mul .W64 (.lit 11400714819323198485) (.load 5 0 4))))), (31, (.bin .add .W64 (v 21) (.bin .and .W64 (v 22) (.bin .xor .W64 (.bin .mulhi .W64 (.lit 11400714819323198485) (.load 5 0 4)) (.bin .mul .W64 (.lit 11400714819323198485) (.load 5 0 4))))))]

theorem ok193_0 : (edgeOkF 21 σ193_0 c193 c199 5 w193.S0 [] &&
    limOk c193 []) = true := by
  heavy_decide

/-! ### From `c199` -/

/-- 199 → 239 (leaf 0). -/
def σ199_0 : List (Nat × Sym) :=
  [(52, (.lit 16)), (53, (v 51)), (31, (.bin .add .W64 (v 21) (.bin .and .W64 (.bin .add .W64 (.lit 16) (v 51)) (v 22))))]

theorem ok199_0 : (edgeOkF 21 σ199_0 c199 c239 5 w199.S0 [] &&
    limOk c199 []) = true := by
  heavy_decide

/-- 199 → 204 (leaf 1). -/
def σ199_1 : List (Nat × Sym) :=
  [(54, (msk 5)), (53, (v 51)), (31, (.bin .add .W64 (v 21) (.bin .and .W64 (.bin .add .W64 (v 51) (.un (.ctz) .W32 (msk 5))) (v 22)))), (21, (v 21))]

theorem ok199_1 : (edgeOkF 21 σ199_1 c199 c204 5 w199.S1 [] &&
    limOk c199 []) = true := by
  heavy_decide

/-! ### From `c239` -/

/-- 239 → 204 (leaf 0). -/
def σ239_0 : List (Nat × Sym) :=
  [(54, (msk 5)), (53, (.bin .and .W64 (.bin .add .W64 (v 52) (v 53)) (v 22))), (31, (.bin .add .W64 (v 21) (.bin .and .W64 (.bin .add .W64 (.bin .and .W64 (.bin .add .W64 (v 52) (v 53)) (v 22)) (.un (.ctz) .W32 (msk 5))) (v 22)))), (21, (v 21))]

theorem ok239_0 : (edgeOkF 21 σ239_0 c239 c204 5 w239.S0 [] &&
    limOk c239 []) = true := by
  heavy_decide

/-- 239 → 239 (leaf 1). -/
def σ239_1 : List (Nat × Sym) :=
  [(52, (.bin .add .W64 (.lit 16) (v 52))), (53, (.bin .and .W64 (.bin .add .W64 (v 52) (v 53)) (v 22))), (31, (.bin .add .W64 (v 21) (.bin .and .W64 (.bin .add .W64 (.bin .add .W64 (.lit 16) (v 52)) (.bin .and .W64 (.bin .add .W64 (v 52) (v 53)) (v 22))) (v 22))))]

theorem ok239_1 : (edgeOkF 21 σ239_1 c239 c239 5 w239.S0 [] &&
    limOk c239 []) = true := by
  heavy_decide

/-! ### From `c204` -/

/-- 204 → 210 (leaf 0). -/
def σ204_0 : List (Nat × Sym) :=
  [(55, (.un (.ctz) .W32 (msk 6))), (31, (.bin .add .W64 (v 21) (.un (.ctz) .W32 (msk 6))))]

theorem ok204_0 : (edgeOkF 21 σ204_0 c204 c210 5 w204.S0 [] &&
    limOk c204 []) = true := by
  heavy_decide

/-- 204 → 210 (leaf 1). -/
def σ204_1 : List (Nat × Sym) :=
  [(55, (.bin .and .W64 (.bin .add .W64 (v 53) (.un (.ctz) .W32 (v 54))) (v 22))), (31, (.bin .add .W64 (v 21) (.bin .and .W64 (.bin .add .W64 (v 53) (.un (.ctz) .W32 (v 54))) (v 22))))]

theorem ok204_1 : (edgeOkF 21 σ204_1 c204 c210 5 w204.S1 [] &&
    limOk c204 []) = true := by
  heavy_decide

/-! ### From `c210` -/

/-- 210 → 254 (leaf 0). -/
def σ210_0 : List (Nat × Sym) :=
  [(31, (.bin .add .W64 (v 21) (v 47)))]

theorem ok210_0 : (edgeOkF 21 σ210_0 c210 c254 5 w210.S0 [] &&
    limOk c210 []) = true := by
  heavy_decide

/-- 210 → 228 (leaf 1). -/
def σ210_1 : List (Nat × Sym) :=
  [(58, (.bin .add .W64 (v 21) (.bin .shl .W64 (.un (.not) .W64 (v 55)) (.lit 5)))), (56, (.bin .and .W64 (.bin .add .W64 (v 55) (.lit 18446744073709551600)) (v 22))), (41, (.bin .shr .W64 (v 50) (.lit 57))), (57, (.un (.zext (Width.W8)) .W32 (.load 5 0 1))), (31, (.bin .add .W64 (.bin .add .W64 (v 21) (.bin .and .W64 (.bin .add .W64 (v 55) (.lit 18446744073709551600)) (v 22))) (.lit 16))), (48, (v 48)), (58, (.bin .add .W64 (v 21) (.bin .shl .W64 (.un (.not) .W64 (v 55)) (.lit 5)))), (60, (.bin .add .W64 (v 21) (v 47)))]

theorem ok210_1 : (edgeOkF 21 σ210_1 c210 c228 5 w210.S1 [(5, (0, 1))] &&
    limOk c210 [(5, (0, 1))]) = true := by
  heavy_decide

/-! ### From `c254` -/

/-- 254 → 259 (leaf 0). -/
def σ254_0 : List (Nat × Sym) :=
  [(56, (.bin .and .W64 (.bin .add .W64 (v 47) (.lit 18446744073709551600)) (v 22))), (41, (.bin .shr .W64 (v 50) (.lit 57))), (31, (.bin .add .W64 (.bin .add .W64 (v 21) (.bin .and .W64 (.bin .add .W64 (v 47) (.lit 18446744073709551600)) (v 22))) (.lit 16)))]

theorem ok254_0 : (edgeOkF 21 σ254_0 c254 c259 5 w254.S0 [(5, (0, 1))] &&
    limOk c254 [(5, (0, 1))]) = true := by
  heavy_decide

/-! ### From `c259` -/

/-- 259 → 284 (leaf 0). -/
def σ259_0 : List (Nat × Sym) :=
  []

theorem ok259_0 : (edgeOkF 21 σ259_0 c259 c284 5 w259.S0 [(5, (0, 1))] &&
    limOk c259 [(5, (0, 1))]) = true := by
  heavy_decide

/-- 259 → 264 (leaf 1). -/
def σ259_1 : List (Nat × Sym) :=
  [(47, (.bin .add .W64 (v 47) (.lit 1))), (31, (.bin .add .W64 (v 21) (.bin .add .W64 (v 47) (.lit 1))))]

theorem ok259_1 : (edgeOkF 21 σ259_1 c259 c264 5 w259.S0 [(5, (0, 1))] &&
    limOk c259 [(5, (0, 1))]) = true := by
  heavy_decide

/-! ### From `c228` -/

/-- 228 → 280 (leaf 0). -/
def σ228_0 : List (Nat × Sym) :=
  [(59, (.bin .and .W64 (.bin .add .W64 (v 47) (.lit 18446744073709551600)) (v 22))), (31, (.bin .add .W64 (.bin .add .W64 (v 21) (.bin .and .W64 (.bin .add .W64 (v 47) (.lit 18446744073709551600)) (v 22))) (.lit 16))), (48, (v 48)), (58, (v 58))]

theorem ok228_0 : (edgeOkF 21 σ228_0 c228 c280 5 w228.S0 [(8, (0, 1)), (5, (0, 1))] &&
    limOk c228 [(8, (0, 1)), (5, (0, 1))]) = true := by
  heavy_decide

/-- 228 → 193 (leaf 1). -/
def σ228_1 : List (Nat × Sym) :=
  [(31, (.bin .add .W64 (v 49) (.lit 18446744073709551584)))]

theorem ok228_1 : (edgeOkF 21 σ228_1 c228 c193 5 w228.S1 [(7, (0, 32)), (6, (0, 32)), (5, (0, 1))] &&
    limOk c228 [(7, (0, 32)), (6, (0, 32)), (5, (0, 1))]) = true := by
  heavy_decide

/-! ### From `c280` -/

/-- 280 → 284 (leaf 0). -/
def σ280_0 : List (Nat × Sym) :=
  []

theorem ok280_0 : (edgeOkF 21 σ280_0 c280 c284 5 w280.S0 [(7, (0, 32)), (5, (0, 1))] &&
    limOk c280 [(7, (0, 32)), (5, (0, 1))]) = true := by
  heavy_decide

/-- 280 → 264 (leaf 1). -/
def σ280_1 : List (Nat × Sym) :=
  [(47, (.bin .add .W64 (v 47) (.lit 1))), (31, (.bin .add .W64 (v 21) (.bin .add .W64 (v 47) (.lit 1))))]

theorem ok280_1 : (edgeOkF 21 σ280_1 c280 c264 5 w280.S0 [(7, (0, 32)), (5, (0, 1))] &&
    limOk c280 [(7, (0, 32)), (5, (0, 1))]) = true := by
  heavy_decide

/-! ### From `c284` -/

-- leaf 0: ret S0 lim := [(1, (16, 24))]

end

end ProverX64V3Clmul.Hash
