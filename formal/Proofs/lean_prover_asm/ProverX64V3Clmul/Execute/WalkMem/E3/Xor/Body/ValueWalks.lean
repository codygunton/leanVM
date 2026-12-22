module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.ReadWalks
public import ProverX64V3Clmul.Field.Powers.Exec
public meta import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.ReadWalks
public meta import ProverX64V3Clmul.Field.Powers.Exec

/-!
# `walk::<Mem>`'s `Xor`/`Mul` handler (x86-64): the value's walks

From `5484` (`.LBB484_825`), R15's low byte the tag:

| walk | from | to |
|---|---|---|
| `vW`, the value | `5484` | its stores' end `5545`: `Xor`'s sum, `Mul`'s product |
| `vT`, `ac`'s cover test | `5545` | the put `5549`, or `Mem::grow` `6683` (`.LBB484_979`) |
| `vG`, `Mem::grow(ma, ac)` | `6683` | the call, back at `6688` |
| `vR`, the return | `6688` | the put `5549` |

The product's lanes are `Field.Powers`' reduction (`cT`, `c2T`) with its ghosts, the unreduced
coefficients' qwords, replaced (`symSubst`) by the operands' carry-less products (`d0L`, `d1L`,
`d2L`) in the order the code forms them: `mulT j`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Xor

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Field.Powers (cT c2T cl xr)

@[expose] public section

/-- The value's lookup `.LCPI484_0` (`G_SPILL`) in region `5`. -/
def gWords : List Write :=
  [⟨5, 0, 8, .lit Field.Powers.gSpillLo⟩, ⟨5, 8, 8, .lit Field.Powers.gSpillHi⟩]

/-- At the value (`5484`): region `5` the lookup (16-aligned, read-only); the slots `96`, `48`
and `1936` 16-aligned. -/
def sVal : SState :=
  handlerS [16] [5] [] gWords [] [(lcpi0Label, 5)]
    [alignFact 5 16, alignFactAt 0 104 16, alignFactAt 0 56 16, alignFactAt 0 1944 16]

/-! ## Ghosts replaced by values -/

mutual

/-- `t` with each ghost `.var i` replaced by `σ i`. -/
def symSubst (σ : Nat → Sym) : Sym → Sym
  | .var i => σ i
  | .loadx r o idx n => .loadx r o (symSubst σ idx) n
  | .bin op w a b => .bin op w (symSubst σ a) (symSubst σ b)
  | .un op w a => .un op w (symSubst σ a)
  | .tern op w a b c => .tern op w (symSubst σ a) (symSubst σ b) (symSubst σ c)
  | .ite c a b => .ite (boolSubst σ c) (symSubst σ a) (symSubst σ b)
  | t => t

/-- `b` with each ghost `.var i` replaced by `σ i`. -/
def boolSubst (σ : Nat → Sym) : SBool → SBool
  | .not b => .not (boolSubst σ b)
  | .and b c => .and (boolSubst σ b) (boolSubst σ c)
  | .or b c => .or (boolSubst σ b) (boolSubst σ c)
  | .beq b c => .beq (boolSubst σ b) (boolSubst σ c)
  | .ite c a b => .ite (boolSubst σ c) (boolSubst σ a) (boolSubst σ b)
  | .cmp op w a b => .cmp op w (symSubst σ a) (symSubst σ b)
  | .msb w a => .msb w (symSubst σ a)
  | b => b

end

/-! ## The value's lanes -/

/-- The first operand's lanes (`aa`'s word): `96(%rsp)`, `104(%rsp)`, RBP. -/
def opA : Fin 3 → Sym
  | 0 => .load 0 104 8
  | 1 => .load 0 112 8
  | 2 => .reg .rbp

/-- The second operand's lanes (`ab`'s word): `48(%rsp)`, `56(%rsp)`, RBX. -/
def opB : Fin 3 → Sym
  | 0 => .load 0 56 8
  | 1 => .load 0 64 8
  | 2 => .reg .rbx

/-- `Xor`'s lanes: the operands' `xor`. -/
def xorT (j : Fin 3) : Sym := .bin .xor .W64 (opB j) (opA j)

/-- The product's coefficient of `y^0` (qword `op`), as the code `xor`s its carry-less products. -/
def d0L (op : BinOp) : Sym :=
  xr (cl op (opA 2) (opB 2)) (xr (cl op (opA 1) (opB 1))
    (xr (cl op (xr (opA 2) (opA 1)) (xr (opB 2) (opB 1))) (cl op (opA 0) (opB 0))))

/-- The coefficient of `y^1`. -/
def d1L (op : BinOp) : Sym :=
  xr (cl op (xr (opA 1) (opA 0)) (xr (opB 1) (opB 0)))
    (xr (cl op (xr (opA 2) (opA 1)) (xr (opB 2) (opB 1))) (cl op (opA 0) (opB 0)))

/-- The coefficient of `y^2`. -/
def d2L (op : BinOp) : Sym :=
  xr (xr (cl op (opA 0) (opB 0)) (cl op (opA 1) (opB 1)))
    (cl op (xr (opA 2) (opA 0)) (xr (opB 2) (opB 0)))

/-- `Field.Powers`' ghosts of the unreduced coefficients' qwords (`31` to `36`), the operands'. -/
def σM : Nat → Sym
  | 31 => d0L .clmul
  | 32 => d1L .clmul
  | 33 => d0L .clmulhi
  | 34 => d1L .clmulhi
  | 35 => d2L .clmul
  | 36 => d2L .clmulhi
  | i => .var i

/-- `Mul`'s lanes: the coefficients reduced. -/
def mulT : Fin 3 → Sym
  | 0 => symSubst σM (cT 0 (.var 31) (.var 33))
  | 1 => symSubst σM (cT 1 (.var 32) (.var 34))
  | 2 => symSubst σM c2T

/-- The tag test: R15's low byte `0` (`Xor`). -/
def tagC : SBool := .cmp .eq .W8 (.bin .and .W8 (.reg .r15) (.reg .r15)) (.lit 0)

/-- `ac`'s cover test: `used ≤ ac`, `ac` at `128(%rsp)`. -/
def usedC : SBool :=
  .or (.cmp .ult .W64 (.load 2 736 8) (.load 0 136 8)) (.cmp .eq .W64 (.load 2 736 8) (.load 0 136 8))

/-- The value's writes: `96(%rsp)`, `104(%rsp)` and `1936(%rsp)` to `1952(%rsp)`. -/
def limV : List (Nat × Nat × Nat) := [(0, 104, 120), (0, 1944, 1968)]

/-- **A value's leaf** of lanes `t`: written to `96(%rsp)`, `104(%rsp)`, `1936(%rsp)` to
`1952(%rsp)` and RBX; RSP `R`, R14 and R15 kept. -/
def ValLeaf (t : Fin 3 → Sym) (S : SState) : Prop :=
  writesWithin S limV = true ∧ frameFree false [5] limV = true ∧
    (∀ i < 8, findWrite 0 (104 + i) S.mem = some (t 0, i)) ∧
    (∀ i < 8, findWrite 0 (112 + i) S.mem = some (t 1, i)) ∧
    (∀ i < 8, findWrite 0 (1944 + i) S.mem = some (t 0, i)) ∧
    (∀ i < 8, findWrite 0 (1952 + i) S.mem = some (t 1, i)) ∧
    (∀ i < 8, findWrite 0 (1960 + i) S.mem = some (t 2, i)) ∧
    S.reg .rbx = some (t 2) ∧ S.reg .rsp = some (.ptr 0 8) ∧
    ∀ r ∈ [Reg64.r14, .r15], S.reg r = some (.reg r)

end

set_option Elab.async false

sym_walk vW := run code jt [5545] 5484 sVal
sym_walk vT := run code jt [5549, 6683] 5545 sNone
sym_walk vG := run code jt [] 6683 sNone
sym_walk vR := run code jt [5549] 6688 sNone

/-- **The value's leaves**: `Xor`'s (the tag `0`) and `Mul`'s. -/
public theorem vW_leaves :
    run code jt [5545] 5484 sVal = some [⟨[(tagC, true)], vW.S0, .at 5545⟩,
      ⟨[(tagC, false)], vW.S1, .at 5545⟩] :=
  vW

/-- **`Xor`'s value**: the operands' lanes `xor`ed. -/
public theorem xorVal_leaf : ValLeaf xorT vW.S0 := by unfold ValLeaf; decide +kernel

/-- **`Mul`'s value**: the product's lanes (`mulT`). -/
public theorem mulVal_leaf : ValLeaf mulT vW.S1 := by unfold ValLeaf; decide +kernel

/-- **`ac`'s cover test** (`vT`): nothing written, RSP `R`; RBX, R14, R15 kept. -/
public theorem vT_leaves :
    run code jt [5549, 6683] 5545 sNone = some [⟨[(usedC, true)], vT.S0, .at 6683⟩,
      ⟨[(usedC, false)], vT.S0, .at 5549⟩] ∧
    vT.S0.mem = [] ∧ vT.S0.reg .rsp = some (.ptr 0 8) ∧
    ∀ r ∈ [Reg64.rbx, .r14, .r15], vT.S0.reg r = some (.reg r) :=
  ⟨vT, by decide +kernel⟩

/-- **`Mem::grow(ma, ac)`'s call** (`vG`) and return (`vR`): RSI `ac` (`128(%rsp)`); RBX, R14,
R15 kept. -/
public theorem vG_leaves :
    (writesWithin vG.S0 [(0, 0, 8)] = true ∧ frameFree false [] [(0, 0, 8)] = true ∧
      vG.S0.reg .rsp = some (.ptr 0 0) ∧ vG.S0.reg .rdi = some (.ptr 2 0) ∧
      vG.S0.reg .rsi = some (.load 0 136 8) ∧
      ∀ r ∈ [Reg64.rbx, .r14, .r15], vG.S0.reg r = some (.reg r)) ∧
    (vR.S0.mem = [] ∧ vR.S0.reg .rsp = some (.ptr 0 8) ∧
      ∀ r ∈ [Reg64.rbx, .r14, .r15], vR.S0.reg r = some (.reg r)) := by
  decide +kernel

end ProverX64V3Clmul.Execute.WalkMem.E3.Xor
