module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.BackWalks
public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.ValueWalks
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Prefix.Err
public meta import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.BackWalks
public meta import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.ValueWalks

/-!
# `walk::<Mem>`'s `Xor`/`Mul` handler (x86-64): the back-solve's quotient, the walks

From `AtSolve` (`5384`, `.LBB484_809`), `k` the known operand in R8, `c = ac`'s cell at RCX + RDX:

| walk | from | to |
|---|---|---|
| `qK` | `5384` (`sQK`: region `5` `k`'s page entry, `6` its cell, `7` `Cell::UNWRITTEN`) | `6111` (`used ≤ k`, never: `k` is written), a panic, `7974` (`k`'s word zero), `6124` |
| `qB` | `6124` (`sQB`: region `5` `c`'s cell, `6` the lookup `.LCPI484_0`) | the call of `F64::inv` (`6209`), back at `6210` |
| `qD` | `6210` (`sQD`: region `5` the lookup) | `6886` (`.LBB484_1011`, `used ≤ t`), the put `6292` |
| `qG`, `qR` | `6886`, `6890` | `Mem::grow(ma, t)`'s call, back at `6890`; the put `6292` |
| `qZ`, `qZR` | `7974` (`.LBB484_1161`), `7982` | `ExecError::new` (fault tag `4`, `BackSolveThroughZero`), back at `7982`; the error exit `7658` |

The quotient is `F192::inv` inlined (`m = φ(k) · φ²(k)`, the norm's `c0`, `F64::inv` of it,
`t = m · n⁻¹`), then `c · t`. Its lanes are `Field.Powers`' reductions (`cT`, `c2T`) with the
ghosts of the unreduced coefficients' qwords replaced (`symSubst`) by the carry-less products the
code forms (`BQ.mT`, `BQ.rdiT`, `BQ.tT`, `BQ.qT`; the products as `SegWalk.Arith.Back.Inv.Cuts`
writes them for `walk::<Segment>`'s copy).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Xor

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Field.Powers (gSpillLo gSpillHi tableLanes cl xr zS cT c2T)

@[expose] public section

/-! ## The states -/

/-- The lookup `.LCPI484_0`'s words in region `r`. -/
def lkWords (r : Nat) : List Write := [⟨r, 0, 8, .lit gSpillLo⟩, ⟨r, 8, 8, .lit gSpillHi⟩]

/-- At `5384`, `k`'s word: RDI the page table; region `5` the page entry of R8's low `u32`, `6`
the cell R8, `7` `Cell::UNWRITTEN`'s 24 bytes (the `cmove`'s other side), all read-only. -/
def sQK : SState :=
  handlerS [8, 32, 24] [5, 6, 7] [(.rdi, .load 2 8 8)] []
    [(E4.Deref.entryOf (.un .trunc .W32 (.reg .r8)), 5, 0), (E4.Deref.cellOf 5 (.reg .r8), 6, 0)]
    [(zeroWordLabel, 7)]

/-- The `n` frame slots `o` (region `0`'s `o + 8`) 16-aligned. -/
def alignSlots (os : List Nat) : List (Sym × Nat) := os.map fun o ↦ alignFactAt 0 (o + 8) 16

/-- At `6124`, `m`'s product: region `5` `c`'s cell (RDX + RCX, read-only), `6` the lookup
(16-aligned, read-only); the slot `48` 16-aligned. -/
def sQB : SState :=
  handlerS [32, 16] [5, 6] [] (lkWords 6) [(.bin .add .W64 (.reg .rdx) (.reg .rcx), 5, 0)]
    [(lcpi0Label, 6)] (alignFact 6 16 :: alignSlots [48])

/-- A vector register's two low lanes, as they are. -/
def vLanes (r : RegMm) : List Sym := [.vreg r 0, .vreg r 1]

/-- At `6181`, the norm: `m`'s lanes `0`, `1` in XMM7, `k`'s lane `0` in XMM0 (its lane `1`
zero), the lookup in XMM6; the slots `448`, `720` 16-aligned. -/
def sQC : SState :=
  { handlerS [] [] [] [] [] [] (alignSlots [448, 720]) with
    vregs := [(.mm0, [.vreg .mm0 0]), (.mm7, vLanes .mm7), (.mm6, tableLanes)] }

/-- At `6210`, back from `F64::inv`, `t`'s product: region `5` the lookup (16-aligned,
read-only); the slot `448` 16-aligned. -/
def sQD : SState :=
  handlerS [16] [5] [] (lkWords 5) [] [(lcpi0Label, 5)] (alignFact 5 16 :: alignSlots [448])

/-- At `6237`, the quotient's product: `t`'s lanes `0`, `1` in XMM1, the lookup in XMM8; the
slots `48`, `720`, `1024` 16-aligned. -/
def sQE : SState :=
  { handlerS [] [] [] [] [] [] (alignSlots [48, 720, 1024]) with
    vregs := [(.mm1, vLanes .mm1), (.mm8, tableLanes)] }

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

/-- `k`'s lanes at `6124`: RDI, RAX, RSI. -/
def σk : Nat → Sym
  | 13 => .reg .rdi
  | 23 => .reg .rax
  | 14 => .reg .rsi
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

/-- **`m`'s lanes** at `6124`. -/
def mT (j : Fin 3) : Sym := symSubst σk (symSubst σm (red j))

/-- The norm's unreduced `y^0` qwords. -/
def σn : Nat → Sym
  | 31 => nD0 .clmul
  | 33 => nD0 .clmulhi
  | i => .var i

/-- `k`'s and `m`'s lanes at `6181`: XMM0's lane `0`, RAX, RSI; XMM7's lanes, R8. -/
def σkm : Nat → Sym
  | 13 => .vreg .mm0 0
  | 23 => .reg .rax
  | 14 => .reg .rsi
  | 44 => .vreg .mm7 0
  | 45 => .vreg .mm7 1
  | 46 => .reg .r8
  | i => .var i

/-- **`F64::inv`'s argument** at `6181`: the norm's `c0`. -/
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

/-- `m` at `6210`: `448(%rsp)`, `456(%rsp)`, `720(%rsp)`; the inverse in RAX. -/
def σi : Nat → Sym
  | 44 => .load 0 456 8
  | 45 => .load 0 464 8
  | 46 => .load 0 728 8
  | 47 => .reg .rax
  | i => .var i

/-- **`t`'s lanes** at `6210`. -/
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

/-- `c` and `t` at `6237`: `48(%rsp)`, `56(%rsp)`, RBX; XMM1's lanes, RDX. -/
def σct : Nat → Sym
  | 40 => .load 0 56 8
  | 41 => .load 0 64 8
  | 42 => .reg .rbx
  | 48 => .vreg .mm1 0
  | 49 => .vreg .mm1 1
  | 50 => .reg .rdx
  | i => .var i

/-- **The quotient's lanes** at `6237`. -/
def qT (j : Fin 3) : Sym := symSubst σct (symSubst σq (red j))

/-- `k`'s cell's address is null: the `cmove`'s test (never, the cell in a live page). -/
def nullK : SBool :=
  .cmp .eq .W64 (.bin .and .W64 (E4.Deref.cellOf 5 (.reg .r8)) (E4.Deref.cellOf 5 (.reg .r8)))
    (.lit 0)

/-- `k`'s lane at `o`: the cell's, or `Cell::UNWRITTEN`'s at a null cell. -/
def selK (o : Nat) : Sym := .ite nullK (.load 7 o 8) (.load 6 o 8)

/-- `k`'s word zero: its lanes `or`ed. -/
def zeroC : SBool :=
  .cmp .eq .W64 (.bin .or .W64 (.bin .or .W64 (selK 8) (selK 0)) (selK 16)) (.lit 0)

end BQ

/-- The registers the quotient keeps. -/
def keepQ : List Reg64 := [.rbp, .r12, .r13, .r14, .r15]

/-- `qB`'s writes: `c`'s lanes `0`, `1` at `48(%rsp)`. -/
def limQB : List (Nat × Nat × Nat) := [(0, 56, 72)]

/-- `qC`'s writes: the return address, `m` at `448(%rsp)` and `720(%rsp)`. -/
def limQC : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 456, 472), (0, 728, 744)]

/-- `qQ`'s writes: `t` at `48(%rsp)`, the quotient at `720(%rsp)` and `1024(%rsp)`. -/
def limQE : List (Nat × Nat × Nat) := [(0, 56, 64), (0, 728, 744), (0, 1032, 1056)]

/-- `used ≤ t`, `t`'s `u32` at `96(%rsp)`: `.LBB484_1011`'s test. -/
def qUsedC : SBool :=
  .or (.cmp .ult .W64 (.load 2 736 8) (.load 0 104 4)) (.cmp .eq .W64 (.load 2 736 8) (.load 0 104 4))

/-- `F64::inv`'s label. -/
def invLabel : Label := "_RNvMNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6gf2_64NtB2_3F643inv"

end

set_option Elab.async false

sym_walk qK := run code jt [6111, 6124, 7974] 5384 sQK
sym_walk_shared qB := run code jt [6181] 6124 sQB
sym_walk_shared qC := run code jt [] 6181 sQC
sym_walk_shared qD := run code jt [6237] 6210 sQD
sym_walk_shared qQ := run code jt [6292, 6886] 6237 sQE
sym_walk qG := run code jt [] 6886 sNone
sym_walk qR := run code jt [6292] 6890 sNone
sym_walk qZ := run code jt [] 7974 sNone
sym_walk qZR := run code jt [7658] 7982 sNone

/-! ## The leaves -/

/-- **`qK`'s leaves** `7974` and `6124`: nothing written; RDI, RAX, RSI `k`'s lanes; RCX, RDX,
RBX and the quotient's registers kept. -/
public theorem qK_leaf : qK.S2.mem = [] ∧ qK.S2.reg .rsp = some (.ptr 0 8) ∧
    qK.S2.reg .rdi = some (BQ.selK 0) ∧ qK.S2.reg .rax = some (BQ.selK 8) ∧
    qK.S2.reg .rsi = some (BQ.selK 16) ∧
    ∀ x ∈ Reg64.rcx :: .rdx :: .rbx :: keepQ, qK.S2.reg x = some (.reg x) := by
  decide +kernel

/-- **`qB`'s leaf** (`6181`): `c`'s lanes `0`, `1` at `48(%rsp)`, its lane `2` in RBX; `m`'s lanes
`0`, `1` in XMM7, its lane `2` in R8; `k`'s lane `0` in XMM0, the lookup in XMM6; RAX, RSI and the
quotient's registers kept. -/
public theorem qB_leaf : writesWithin qB.S0 limQB = true ∧ slotFree [5, 6] limQB = true ∧
    qB.S0.reg .rsp = some (.ptr 0 8) ∧ qB.S0.reg .rbx = some (.load 5 16 8) ∧
    qB.S0.reg .r8 = some (BQ.mT 2) ∧
    (∀ i < 8, findWrite 0 (56 + i) qB.S0.mem = some (.load 5 0 8, i)) ∧
    (∀ i < 8, findWrite 0 (64 + i) qB.S0.mem = some (.load 5 8 8, i)) ∧
    qB.S0.vreg .mm7 = some [BQ.mT 0, BQ.mT 1] ∧ qB.S0.vreg .mm0 = some [.reg .rdi] ∧
    qB.S0.vreg .mm6 = some tableLanes ∧
    ∀ x ∈ Reg64.rax :: .rsi :: keepQ, qB.S0.reg x = some (.reg x) := by
  decide +kernel

/-- **`qC`'s leaf**, the call of `F64::inv`: RDI the norm's `c0`; `m` at `448(%rsp)`,
`456(%rsp)` (XMM7's lanes) and `720(%rsp)` (R8, then `0`); RBX and the quotient's registers
kept. -/
public theorem qC_leaf : writesWithin qC.S0 limQC = true ∧ frameFree false [] limQC = true ∧
    qC.S0.reg .rsp = some (.ptr 0 0) ∧ qC.S0.reg .rdi = some BQ.rdiT ∧
    (∀ i < 8, findWrite 0 (456 + i) qC.S0.mem = some (.vreg .mm7 0, i)) ∧
    (∀ i < 8, findWrite 0 (464 + i) qC.S0.mem = some (.vreg .mm7 1, i)) ∧
    (∀ i < 8, findWrite 0 (728 + i) qC.S0.mem = some (.reg .r8, i)) ∧
    ∀ x ∈ Reg64.rbx :: keepQ, qC.S0.reg x = some (.reg x) := by
  decide +kernel

/-- **`qD`'s leaf** (`6237`): nothing written; `t`'s lanes `0`, `1` in XMM1, its lane `2` in RDX;
the lookup in XMM8; RBX and the quotient's registers kept. -/
public theorem qD_leaf : qD.S0.mem = [] ∧ qD.S0.reg .rsp = some (.ptr 0 8) ∧
    qD.S0.reg .rdx = some (BQ.tT 2) ∧ qD.S0.vreg .mm1 = some [BQ.tT 0, BQ.tT 1] ∧
    qD.S0.vreg .mm8 = some tableLanes ∧
    ∀ x ∈ Reg64.rbx :: keepQ, qD.S0.reg x = some (.reg x) := by
  decide +kernel

/-- **`qQ`'s leaves**: `.LBB484_1011` (`used ≤ t`) and the put. -/
public theorem qQ_eq : run code jt [6292, 6886] 6237 sQE =
    some [⟨[(qUsedC, true)], qQ.S0, .at 6886⟩, ⟨[(qUsedC, false)], qQ.S0, .at 6292⟩] :=
  qQ

/-- **`qQ`'s leaf**: `t` at `48(%rsp)`; the quotient at `720(%rsp)`, `728(%rsp)`, `1024(%rsp)` to
`1040(%rsp)` and in RBX; the quotient's registers kept. -/
public theorem qQ_leaf : writesWithin qQ.S0 limQE = true ∧ slotFree [] limQE = true ∧
    qQ.S0.reg .rsp = some (.ptr 0 8) ∧ qQ.S0.reg .rbx = some (BQ.qT 2) ∧
    (∀ i < 8, findWrite 0 (56 + i) qQ.S0.mem = some (.load 0 104 4, i)) ∧
    (∀ i < 8, findWrite 0 (728 + i) qQ.S0.mem = some (BQ.qT 0, i)) ∧
    (∀ i < 8, findWrite 0 (736 + i) qQ.S0.mem = some (BQ.qT 1, i)) ∧
    (∀ i < 8, findWrite 0 (1032 + i) qQ.S0.mem = some (BQ.qT 0, i)) ∧
    (∀ i < 8, findWrite 0 (1040 + i) qQ.S0.mem = some (BQ.qT 1, i)) ∧
    (∀ i < 8, findWrite 0 (1048 + i) qQ.S0.mem = some (BQ.qT 2, i)) ∧
    ∀ x ∈ keepQ, qQ.S0.reg x = some (.reg x) := by
  decide +kernel

/-- **`Mem::grow(ma, t)`'s call** (`qG`) and return (`qR`): RSI `t` (`48(%rsp)`); RBX and the
quotient's registers kept. -/
public theorem qG_leaves :
    (writesWithin qG.S0 [(0, 0, 8)] = true ∧ frameFree false [] [(0, 0, 8)] = true ∧
      qG.S0.reg .rsp = some (.ptr 0 0) ∧ qG.S0.reg .rdi = some (.ptr 2 0) ∧
      qG.S0.reg .rsi = some (.load 0 56 8) ∧ ∀ x ∈ Reg64.rbx :: keepQ, qG.S0.reg x = some (.reg x)) ∧
    (qR.S0.mem = [] ∧ qR.S0.reg .rsp = some (.ptr 0 8) ∧
      ∀ x ∈ Reg64.rbx :: keepQ, qR.S0.reg x = some (.reg x)) := by
  decide +kernel

/-- **`ExecError::new(144(%rsp), program, pc, &BackSolveThroughZero)`** (`qZ`, 7974): the fault's
tag `4` at `464(%rsp)`, the program from `40(%rsp)`. -/
public theorem qZ_leaf : E4.Deref.ErrCallLeaf qZ.S0 40 4 [(0, 0, 8), (0, 472, 476)] where
  rsp := by decide +kernel
  rdi := by decide +kernel
  rcx := by decide +kernel
  rsi := by decide +kernel
  within := by decide +kernel
  free := by decide +kernel
  tag := by decide +kernel
  dx := by decide +kernel

/-- **The error's copy to the result** (`qZR`, `.LBB484_1056`, `_1035`): its 104 bytes from
`144(%rsp)`, then the error exit. -/
public theorem qZR_ret :
    ((run code jt [7658] 7982 (E4.Deref.errRetS false)).getD []).all E4.Deref.errRetLeaf = true := by
  rw [show E4.Deref.errRetS false = sNone from rfl, qZR]
  decide +kernel

public theorem qZR' : run code jt [7658] 7982 (E4.Deref.errRetS false) = some [⟨[], qZR.S0, .at 7658⟩] :=
  qZR

end ProverX64V3Clmul.Execute.WalkMem.E3.Xor
