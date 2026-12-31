module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.Kit
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearEqEval
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearFillEqDoubling
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearMleEval
public import Bridge.ProverX64V3Clmul.Code.Field.FieldPowers
public import Bridge.ProverX64V3Clmul.Code.Bus.ProductsIntoClosure0

/-!
# C1.08 and C8.03 on a record

**C1.08** (`C108FieldSites ke kd km kp`): no state. The four placements are its only premises (the `IsInfixAt` facts at the sites are
the conclusion). A row without a stop: the host decides.

**C8.03** (`C803`: `Placed ProductsIntoClosure0.code k → VerticalProductsSpec Sk`): a contract's row (`Rows/Plain.lean`, C2.05), one stop
`entry`. The operands are `a` = RSI, `b` = RDX, `c` = RCX, `d` = R8, each 192 bytes (`X8At`: eight field elements, 24 bytes each),
the result `RDI`.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64

@[expose] public section

/-- **C1.08.** The four placements. -/
def c108 : Row where
  id := "C1.08"
  thm := "Deployment.C1.Target.C108FieldSites"
  stops := []
  premises := [
    placedP "Placed Field.MultilinearEqEval.code ke" ProverX64V3Clmul.Field.MultilinearEqEval.code,
    placedP "Placed Field.MultilinearFillEqDoubling.code kd" ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code,
    placedP "Placed Field.MultilinearMleEval.code km" ProverX64V3Clmul.Field.MultilinearMleEval.code,
    placedP "Placed Field.FieldPowers.code kp" ProverX64V3Clmul.Field.FieldPowers.code]

/-- **C8.03.** `C803`. -/
def c803 : Row where
  id := "C8.03"
  thm := "Deployment.C8.Target.C803"
  stops := [entryStop ProverX64V3Clmul.Bus.ProductsIntoClosure0.code]
  premises := [
    placedP "Placed Bus.ProductsIntoClosure0.code k" ProverX64V3Clmul.Bus.ProductsIntoClosure0.code,
    model "392 ≤ Sk" "Sk is chosen (the frame's 392 bytes at least); checked as stackB at entry once fixed",
    dfAt "entry" "KPre Sk a b c d",
    model "KPre Sk a b c d: StackOk m Sk" "Sk is chosen; checked as stackB at entry once fixed",
    rspModAt "entry" "KPre Sk a b c d" 32 24,
    needs "KPre Sk a b c d: TableAt m Sk kernelTable" "tableAtB (Kinds.lean)",
    needs "KPre Sk a b c d: X8At m.dmem rsi a, X8At rdx b, X8At rcx c, X8At r8 d" "x8AtB (eight field elements)",
    mappedAt "entry" "KPre Sk a b c d" "rdi" 192,
    onStop "entry" "KPre Sk a b c d: rdi, rsi, rdx, rcx, r8 are 32-aligned" ["rdi", "rsi", "rdx", "rcx", "r8"] fun s ↦
      ["rdi", "rsi", "rdx", "rcx", "r8"].all fun r ↦ decide (regNat s r % 32 = 0),
    needs "KPre Sk a b c d: OffStack m Sk r 192 for r ∈ rdi, rsi, rdx, rcx, r8" "offStackB (Kinds.lean)",
    apartAt "entry" "KPre Sk a b c d" "rdi" 192 "rsi" 192,
    apartAt "entry" "KPre Sk a b c d" "rdi" 192 "rdx" 192,
    apartAt "entry" "KPre Sk a b c d" "rdi" 192 "rcx" 192,
    apartAt "entry" "KPre Sk a b c d" "rdi" 192 "r8" 192,
    needs "KPre Sk a b c d: Apart rdi 192 (kernelTable's address) 32" "apartTablesB (Kinds.lean)"]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
