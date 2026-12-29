module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Cuts2
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Cuts2
public import ProverX64V3Clmul.Field.Powers.Exec
public meta import ProverX64V3Clmul.Field.Powers.Exec
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `segments::run`'s serial part (x86-64): `predict`'s ratio, its templates, terms and walks

`c2.word * c1.word.inv()`, with `F192::inv` inlined: from the test at 798 (`rq`) the product `m = φ(k) · φ²(k)` of
`k = c1.word` (867, `rm`), the norm's `c0` in `F64::inv`'s argument (its return at 895, `rj`), `t = m · n⁻¹` (923,
`rk`), then `c · t`, whose upper limbs the code tests (`as_base`). The terms `BQ` are those of `walk::<Mem>`'s back-solve
(the same inlined code): the reductions of `Field.Powers` with the unreduced qwords' ghosts replaced (`symSubst`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsRun
open ProverX64V3Clmul.Field.Powers (gSpillLo gSpillHi tableLanes cl xr zS cT c2T)

@[expose] public section

/-! ## The templates -/

/-- The reduction's lookup (`.LCPI485_0`, region 10). -/
def lkW : List Write := [⟨10, 0, 8, .lit gSpillLo⟩, ⟨10, 8, 8, .lit gSpillHi⟩]

/-- The registers through the ratio. -/
def rR : List (Reg64 × Sym) := [(.r13, .var 170), (.r14, .var 157)]

/-- The ratio's start (798): `c1`'s limbs in RDX, RAX, RCX, `c2`'s first two in XMM0; `rq0` without the reduction's table, which the loop's
templates do not hold. -/
def rqR : List (Reg64 × Sym) := [(.rdx, .var 159), (.rax, .var 160), (.rcx, .var 161)] ++ rR ++ a2R
def rq0 : Cut2 := sc 798 rqR (plW ++ c2W) (vregs := [(.mm0, [.var 184, .var 185])])
def rq : Cut2 := sc 798 rqR (plW ++ c2W ++ lkW) (vregs := [(.mm0, [.var 184, .var 185])])

/-- `m`'s lanes (867): XMM7 (251, 252), R8 (250). -/
def rm : Cut2 :=
  sc 867 ([(.rax, .var 160), (.rcx, .var 161), (.r8, .var 250), (.r15, .var 184), (.rbp, .var 185)] ++ rR ++ a2R)
    (plW ++ c2W ++ lkW) (vregs := [(.mm0, [.var 159]), (.mm7, [.var 251, .var 252]), (.mm6, tableLanes)])
    (ret := 895)

/-- After `F64::inv` (895): the inverse in RAX (173), `m` in the frame. -/
def rj : Cut2 :=
  sc 895 ([(.rax, .var 173), (.r15, .var 184), (.rbp, .var 185)] ++ rR ++ a2R)
    (plW ++ c2W ++ lkW ++ [⟨0, 904, 8, .var 250⟩, ⟨0, 920, 8, .var 251⟩, ⟨0, 928, 8, .var 252⟩])

/-- `t`'s lanes (923): XMM1 (253, 254), RDX (255); RBP `c2`'s first two limbs' sum. -/
def rk : Cut2 :=
  sc 923 ([(.rdx, .var 255), (.r15, .var 184), (.rbp, .bin .xor .W64 (.var 185) (.var 184))] ++ rR ++ a2R) (plW ++ c2W ++ lkW)
    (vregs := [(.mm1, [.var 253, .var 254]), (.mm9, tableLanes)])

/-- The ratio's cuts. -/
def ratStops : List Nat := [867, 923, 975, 1007]

/-! ## Ghosts replaced -/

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

/-! ## The terms -/

namespace BQ

/-- A carry-less product's qword (`op`) of two ghosts. -/
def clv (op : BinOp) (a b : Nat) : Sym := cl op (.var a) (.var b)

/-- `m = φ(k) · φ²(k)`'s coefficients, `k`'s lanes the ghosts 13, 23, 14, as the code forms the
operands. -/
def k12 : Sym := xr (.var 14) (.var 23)
def mP0 (op : BinOp) : Sym := clv op 13 13
def mP1 (op : BinOp) : Sym := cl op (.var 14) k12
def mP2 (op : BinOp) : Sym := cl op k12 (.var 23)
def mP01 (op : BinOp) : Sym := cl op (xr (.var 14) (.var 13)) (xr (.var 13) k12)
def mP02 (op : BinOp) : Sym := cl op (xr k12 (.var 13)) (xr (.var 13) (.var 23))
def mP12 (op : BinOp) : Sym := cl op (xr k12 (.var 14)) (xr k12 (.var 23))
def mD0 (op : BinOp) : Sym := xr (xr (mP2 op) (mP1 op)) (xr (mP0 op) (mP12 op))
def mD1 (op : BinOp) : Sym := xr (mP01 op) (xr (mP0 op) (mP12 op))
def mD2 (op : BinOp) : Sym := xr (xr (mP0 op) (mP1 op)) (mP02 op)

/-- The norm's `y^0` coefficient: `k` (13, 23, 14) times `m` (44, 45, 46). -/
def nD0 (op : BinOp) : Sym :=
  xr (xr (clv op 14 46) (clv op 23 45)) (xr (cl op k12 (xr (.var 46) (.var 45))) (clv op 13 44))

/-- The norm's high qword as `vpshufd $238` leaves it, shifted to its top nibble. -/
def nMask : Sym :=
  .bin .shr .W64 (.bin .or .W64 (.un .trunc .W32 (.var 33))
    (.bin .shl .W64 (.bin .shr .W64 (.var 33) (.lit 32)) (.lit 32))) (.lit 60)

/-- The norm's `c0`, `F64::inv`'s argument: `gf2_64::reduce` of the qwords 31, 33. -/
def nRed : Sym :=
  xr (xr (.bin .mul .W64 (zS (.var 33)) (.lit 8))
    (xr (.var 31) (shufLaneSym tableLanes [nMask, nMask] 0))) (zS (.var 33))

/-- The quotient's product's coefficients: `c` (40, 41, 42) times `t` (48, 49, 50). -/
def qP0 (op : BinOp) : Sym := clv op 40 48
def qP1 (op : BinOp) : Sym := clv op 41 49
def qP2 (op : BinOp) : Sym := clv op 42 50
def qP01 (op : BinOp) : Sym := cl op (xr (.var 41) (.var 40)) (xr (.var 49) (.var 48))
def qP02 (op : BinOp) : Sym := cl op (xr (.var 42) (.var 40)) (xr (.var 50) (.var 48))
def qP12 (op : BinOp) : Sym := cl op (xr (.var 42) (.var 41)) (xr (.var 50) (.var 49))
def qD0 (op : BinOp) : Sym := xr (xr (qP2 op) (qP1 op)) (xr (qP12 op) (qP0 op))
def qD1 (op : BinOp) : Sym := xr (qP01 op) (xr (qP12 op) (qP0 op))
def qD2 (op : BinOp) : Sym := xr (xr (qP0 op) (qP1 op)) (qP02 op)

/-- A product's lanes from its unreduced qwords' ghosts 31 to 36. -/
def red : Fin 3 → Sym
  | 0 => cT 0 (.var 31) (.var 33)
  | 1 => cT 1 (.var 32) (.var 34)
  | 2 => c2T

/-- `k = c1.word`'s lanes. -/
def σk : Nat → Sym
  | 13 => .var 159
  | 23 => .var 160
  | 14 => .var 161
  | i => .var i

/-- `m`'s unreduced qwords. -/
def σm : Nat → Sym
  | 31 => mD0 .clmul
  | 32 => mD1 .clmul
  | 33 => mD0 .clmulhi
  | 34 => mD1 .clmulhi
  | 35 => mD2 .clmul
  | 36 => mD2 .clmulhi
  | i => .var i

/-- **`m`'s lanes** at 867. -/
def mT (j : Fin 3) : Sym := symSubst σk (symSubst σm (red j))

/-- The norm's unreduced `y^0` qwords. -/
def σn : Nat → Sym
  | 31 => nD0 .clmul
  | 33 => nD0 .clmulhi
  | i => .var i

/-- `k`'s and `m`'s lanes at 867. -/
def σkm : Nat → Sym
  | 13 => .var 159
  | 23 => .var 160
  | 14 => .var 161
  | 44 => .var 251
  | 45 => .var 252
  | 46 => .var 250
  | i => .var i

/-- **`F64::inv`'s argument**: the norm's `c0`. -/
def rdiT : Sym := symSubst σkm (symSubst σn nRed)

/-- `t`'s unreduced qwords: `m` (44, 45, 46) times the norm's inverse (47). -/
def σt : Nat → Sym
  | 31 => clv .clmul 44 47
  | 32 => clv .clmul 45 47
  | 33 => clv .clmulhi 44 47
  | 34 => clv .clmulhi 45 47
  | 35 => clv .clmul 47 46
  | 36 => clv .clmulhi 47 46
  | i => .var i

/-- `m` and the inverse at 895. -/
def σi : Nat → Sym
  | 44 => .var 251
  | 45 => .var 252
  | 46 => .var 250
  | 47 => .var 173
  | i => .var i

/-- **`t`'s lanes** at 923. -/
def tT (j : Fin 3) : Sym := symSubst σi (symSubst σt (red j))

/-- The quotient's unreduced qwords. -/
def σq : Nat → Sym
  | 31 => qD0 .clmul
  | 32 => qD1 .clmul
  | 33 => qD0 .clmulhi
  | 34 => qD1 .clmulhi
  | 35 => qD2 .clmul
  | 36 => qD2 .clmulhi
  | i => .var i

/-- `c = c2.word` and `t` at 923. -/
def σct : Nat → Sym
  | 40 => .var 184
  | 41 => .var 185
  | 42 => .var 183
  | 48 => .var 253
  | 49 => .var 254
  | 50 => .var 255
  | i => .var i

/-- **The quotient's lanes** at 923. -/
def qT (j : Fin 3) : Sym := symSubst σct (symSubst σq (red j))

/-- The test of the third limb: the low part against the last summand. -/
def q2C : SBool :=
  .not (.cmp .eq .W64 (symSubst σct (symSubst σq
    (.bin .xor .W64 (.bin .xor .W64 (.var 35) (ProverX64V3Clmul.Field.Powers.tq 0)) (.bin .mul .W64 (zS (.var 36)) (.lit 8)))))
    (symSubst σct (symSubst σq (zS (.var 36)))))

/-- The test of the second limb. -/
def q1C : SBool := .not (.cmp .eq .W64 (.bin .and .W64 (qT 1) (qT 1)) (.lit 0))

end BQ

end

set_option Elab.async false

sym_walk_shared wRq := run code jt ratStops rq.i rq.S
sym_walk_shared wRm := run code jt ratStops rm.i rm.S
sym_walk_shared wRj := run code jt ratStops rj.i rj.S
sym_walk_shared wRk := run code jt ratStops rk.i rk.S

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred
