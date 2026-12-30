module

public import ProverX64V3Clmul.KeccakGkr.Skip.CofactorExec
public import ProverAsm.Model.KeccakGkr.Clmul.SkipGroup

/-!
# `run_group`'s model on symbolic registers

`SY` is a `ymm` register of four symbolic words, `evalSY` its value in an environment. The model's
register operations (`Ymm.xor`, `Ymm.clmul`, `Ymm.high`, `Ymm.unpacklo`) have symbolic twins whose
values are the model's (`evalSY_xor`, ...), so that a symbolic copy of a model function (`cofactorSY`
of `cofactor`) has the model function's value (`evalSY_cofactorSY`). The executor's stored values are
compared with such copies (`XorEq`), and the copies' values are the model's.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Model.KeccakGkr.Clmul

@[expose] public section

/-- A `ymm` register of symbolic words. -/
abbrev SY := Fin 4 → Sym

/-- Its value. -/
def evalSY [Kraken.Labels] (env : Env) (a : SY) : Ymm := fun i ↦ (a i).eval env

namespace SY

/-- `vpxor`. -/
def xor (a b : SY) : SY := fun i ↦ .bin .xor .W64 (a i) (b i)

/-- The register whose 128-bit lanes are the products of `x` and `y`, of `x'` and `y'`. -/
def ofLanes (x y x' y' : Sym) : SY :=
  ![.bin .clmul .W64 x y, .bin .clmulhi .W64 x y, .bin .clmul .W64 x' y', .bin .clmulhi .W64 x' y']

/-- `vpclmulqdq`. -/
def clmul (imm : ℕ) (a b : SY) : SY :=
  let i : Fin 4 := if imm.testBit 0 then 1 else 0
  let j : Fin 4 := if imm.testBit 4 then 1 else 0
  ofLanes (a i) (b j) (a (2 + i)) (b (2 + j))

/-- `vpsrldq` by 8 bytes. -/
def high (a : SY) : SY := ![a 1, .lit 0, a 3, .lit 0]

/-- `vpunpcklqdq`. -/
def unpacklo (a b : SY) : SY := ![a 0, b 0, a 2, b 2]

end SY

/-- **`skip_clmul::cofactor`** on symbolic registers. -/
def cofactorSY (a : SY) (wa : ℕ → SY) (b : SY) (wb : ℕ → SY) : ℕ → SY :=
  let parts := fun k ↦
    (SY.xor (SY.clmul 0x00 a (wa k)) (SY.clmul 0x00 b (wb k)),
      SY.xor (SY.clmul 0x11 a (wa k)) (SY.clmul 0x11 b (wb k)))
  let low := fun k ↦ SY.unpacklo (parts k).1 (parts k).2
  let high := fun k ↦ SY.unpacklo (SY.high (parts k).1) (SY.high (parts k).2)
  fun n ↦ if n = 0 then low 0
    else if n = 1 then SY.xor (high 0) (low 1)
    else if n = 2 then SY.xor (high 1) (low 2)
    else high 2

end

public section

variable [Kraken.Labels] (env : Env)

theorem evalSY_xor (a b : SY) : evalSY env (SY.xor a b) = (evalSY env a).xor (evalSY env b) := rfl

theorem evalSY_clmul (imm : ℕ) (a b : SY) :
    evalSY env (SY.clmul imm a b) = Ymm.clmul imm (evalSY env a) (evalSY env b) := by
  funext i
  fin_cases i <;>
    simp [evalSY, SY.clmul, SY.ofLanes, Ymm.clmul, Ymm.ofLanes, Sym.eval, apply_clmul, apply_clmulhi]

theorem evalSY_high (a : SY) : evalSY env (SY.high a) = Ymm.high (evalSY env a) := by
  funext i
  fin_cases i <;> simp [evalSY, SY.high, Ymm.high, Sym.eval]

theorem evalSY_unpacklo (a b : SY) :
    evalSY env (SY.unpacklo a b) = Ymm.unpacklo (evalSY env a) (evalSY env b) := by
  funext i
  fin_cases i <;> simp [evalSY, SY.unpacklo, Ymm.unpacklo]

omit [Kraken.Labels] in
/-- A map that commutes with the additions commutes with the extension. -/
theorem extendAt_map {α β : Type} (f : α → β) {op : α → α → α} {op' : β → β → β}
    (hf : ∀ x y, f (op x y) = op' (f x) (f y)) (v : ℕ → α) (i : ℕ) :
    f (extendAt op v i) = extendAt op' (fun q ↦ f (v q)) i := by
  unfold extendAt wlow wv
  split_ifs <;> simp only [hf]

theorem evalSY_extendAt (v : ℕ → SY) (i : ℕ) :
    evalSY env (extendAt SY.xor v i) = extendAt Ymm.xor (fun q ↦ evalSY env (v q)) i :=
  extendAt_map (evalSY env) (evalSY_xor env) v i

theorem evalSY_cofactorSY (a : SY) (wa : ℕ → SY) (b : SY) (wb : ℕ → SY) (n : ℕ) :
    evalSY env (cofactorSY a wa b wb n) =
      cofactor (evalSY env a) (fun k ↦ evalSY env (wa k)) (evalSY env b) (fun k ↦ evalSY env (wb k)) n := by
  unfold cofactorSY cofactor
  split_ifs <;>
    simp only [evalSY_xor, evalSY_clmul, evalSY_high, evalSY_unpacklo]

end

end ProverX64V3Clmul.KeccakGkr.Skip
