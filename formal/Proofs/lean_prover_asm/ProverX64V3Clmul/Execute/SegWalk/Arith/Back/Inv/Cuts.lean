module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import ProverX64V3Clmul.Field.Powers.Exec

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back` for `MUL`: the quotient's cuts

The quotient `c · k⁻¹`: `F192::inv` inlined (the norm's factor `m = φ(k) · φ²(k)`, the norm's
`c0`, `F64::inv` of it at 8727, `t = m · n⁻¹` by `mul_base`), then `impl Mul for F192`
(`c · t`). Directives of `ProverX64V3Clmul.Execute.SegmentsSegment.code`; each product stops at
its unreduced coefficients (`A…`, the qwords in ghosts 31 to 36 as `Field.Powers`' loop has them)
and after its first reduction (`B…`, the reduced `y^0`, `y^1` limbs in 37, 38):

| cut | directive | what |
|---|---|---|
| `E` | 8641 (`.LBB520_1432`) | `k`'s lanes in R13, `144(%rsp)`, R14 (13, 23, 14); `c`'s at `160`, `168`, `472` (40, 41, 42) |
| `A1`, `B1` | 8678, 8689 | `m`'s product |
| `N` | 8699 | `m` in XMM7 (lanes 0, 1) and RSI (lane 2): 44, 45, 46 |
| `A2` | 8715 | the norm's `y^0` coefficient in XMM0; `m` at `64(%rsp)` and `144` |
| `F` | 8728 | after `F64::inv` (8727): its result in RAX (47) |
| `A3`, `B3` | 8735, 8746 | `t = m · n⁻¹` (`mul_base`) |
| `T` | 8755 | `t` in XMM1 (lanes 0, 1) and RDX (lane 2): 48, 49, 50 |
| `A4`, `B4` | 8783, 8793 | `c · t` |
| `X` | 8805 | the quotient at `64(%rsp)` and `192` (lanes 0, 1) and in R14 (lane 2): 51, 52, 53 |

EBX is the cell `t` (ghost 39) from 8643 on (`cmovel`, on `a`'s state code, ghost 43, the byte at
`64(%rsp)`).
Region 0 is the frame from `R - 8` (ghost 17), region 1 the products' lookup `.LCPI520_1` (ghost
62, read-only, 16-aligned).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Inv

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Field.Powers (gSpillLo gSpillHi tableLanes maskB cl xr zS cT c2T)

@[expose] public section

/-- The products' lookup, `.LCPI520_1` (`G_SPILL`'s nibbles). -/
def spill1Label : Label := ".LCPI520_1"

/-- The frame (ghost 17, `R - 8`, 2808 bytes), the lookup (62). -/
def rsF : List (Nat × Nat) := [(17, 2808), (62, 16)]

/-- Where the piece writes: a callee's return slot, `64(%rsp)` to `80`, `144` to `160`, `192` to
`208`. -/
def dirtyRs : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 72, 88), (0, 152, 168), (0, 200, 216)]

/-- The lookup's words. -/
def lkW : List Write := [⟨1, 0, 8, .lit gSpillLo⟩, ⟨1, 8, 8, .lit gSpillHi⟩]

/-- `c`'s lanes at `160(%rsp)`, `168`, `472`. -/
def vcW : List Write := [⟨0, 168, 8, .var 40⟩, ⟨0, 176, 8, .var 41⟩, ⟨0, 480, 8, .var 42⟩]

/-- `m`'s lanes at `64(%rsp)` (0, 1) and `144` (2, then zero). -/
def vmW : List Write :=
  [⟨0, 72, 8, .var 44⟩, ⟨0, 80, 8, .var 45⟩, ⟨0, 152, 8, .var 46⟩, ⟨0, 160, 8, .lit 0⟩]

/-- EBX, the cell `t`: `ab` (EBP) if `a`'s state code is `2`, else `aa` (R12D). -/
def rbxS : Sym :=
  .ite (.cmp .eq .W8 (.un (.bytes 0 1) .W64 (.var 43)) (.lit 2)) (.un .trunc .W32 (.var 7))
    (.un .trunc .W32 (.var 12))

/-- A cut of the piece at `i`: RSP the frame's `8`, R12 `aa`, RBP `ab`, then `regs`; the frame's
16-byte stores and loads aligned, the lookup aligned and read-only. -/
def mk (i : Nat) (regs : List (Reg64 × Sym)) (vr : List (RegMm × List Sym)) (ws : List Write)
    (ret : Nat := 0) : Cut2 where
  i := i
  rs := rsF
  regs := (.rsp, .ptr 0 8) :: (.r12, .var 12) :: (.rbp, .var 7) :: regs ++ [(.r15, .var 15)]
  vregs := vr
  words := ws ++ lkW
  bounds := [alignFactAt 0 72 16, alignFactAt 0 152 16, alignFactAt 0 168 16,
    alignFactAt 0 200 16, alignFact 1 16]
  labels := [(spill1Label, 1)]
  ro := [1]
  dirty := dirtyRs
  ret := ret

/-- The unreduced coefficients' qwords: lanes `lo` (`y^0`, `y^1`), `hi`, `d2` in the vector
registers. -/
def unred (lo hi d2 : RegMm) : List (RegMm × List Sym) :=
  [(lo, [.var 31, .var 32]), (hi, [.var 33, .var 34]), (d2, [.var 35, .var 36])]

/-! ## `m = φ(k) · φ²(k)` -/

/-- `.LBB520_1432`, the quotient's entry. -/
def E : Cut2 :=
  mk 8641 [(.r13, .var 13), (.r14, .var 14)] [] (⟨0, 72, 1, .var 43⟩ :: ⟨0, 152, 8, .var 23⟩ :: vcW)

/-- `m`'s unreduced product: XMM2 the low qwords, XMM3 the high, XMM1 `y^2`'s; XMM0 `k`'s lane
0, R14 its lane 1, RDI its lane 2. -/
def A1 : Cut2 :=
  mk 8678 [(.rbx, .var 39), (.r14, .var 23), (.rdi, .var 14)]
    ((.mm0, [.var 13]) :: unred .mm2 .mm3 .mm1) vcW

/-- `m`'s `y^0`, `y^1` limbs reduced (XMM7); `y^2`'s high nibble (XMM2), the lookup (XMM6). -/
def B1 : Cut2 :=
  mk 8689 [(.rbx, .var 39), (.r14, .var 23), (.rdi, .var 14)]
    [(.mm0, [.var 13]), (.mm7, [.var 37, .var 38]), (.mm2, [maskB, maskB]),
      (.mm1, [.var 35, .var 36]), (.mm6, tableLanes)] vcW

/-- `m`: XMM7 (lanes 0, 1), RSI (lane 2). -/
def N : Cut2 :=
  mk 8699 [(.rbx, .var 39), (.r14, .var 23), (.rdi, .var 14), (.rsi, .var 46)]
    [(.mm0, [.var 13]), (.mm7, [.var 44, .var 45]), (.mm6, tableLanes)] vcW

/-! ## The norm and its inverse -/

/-- The norm's `y^0` coefficient, unreduced (XMM0); `m` stored; `F64::inv` returns to `8728`. -/
def A2 : Cut2 :=
  mk 8715 [(.rbx, .var 39)] [(.mm0, [.var 31, .var 33]), (.mm6, tableLanes)] (vmW ++ vcW) 8728

/-- After `F64::inv`: RAX its result. -/
def F : Cut2 := mk 8728 [(.rbx, .var 39), (.rax, .var 47)] [] (vmW ++ vcW)

/-! ## `t = m · n⁻¹` -/

/-- `t`'s unreduced product: XMM3 the low qwords, XMM1 the high, XMM0 `y^2`'s. -/
def A3 : Cut2 := mk 8735 [(.rbx, .var 39)] (unred .mm3 .mm1 .mm0) vcW

/-- `t`'s `y^0`, `y^1` limbs reduced (XMM1); `y^2`'s high nibble (XMM2), the lookup (XMM8). -/
def B3 : Cut2 :=
  mk 8746 [(.rbx, .var 39)]
    [(.mm1, [.var 37, .var 38]), (.mm2, [maskB, maskB]), (.mm0, [.var 35, .var 36]),
      (.mm8, tableLanes)] vcW

/-- `t`: XMM1 (lanes 0, 1), RDX (lane 2); the lookup (XMM8). -/
def T : Cut2 :=
  mk 8755 [(.rbx, .var 39), (.rdx, .var 50)] [(.mm1, [.var 48, .var 49]), (.mm8, tableLanes)] vcW

/-! ## `c · t` -/

/-- The quotient's unreduced product: XMM3 the low qwords, XMM0 the high, XMM1 `y^2`'s. -/
def A4 : Cut2 := mk 8783 [(.rbx, .var 39)] ((.mm8, tableLanes) :: unred .mm3 .mm0 .mm1) []

/-- The quotient's `y^0`, `y^1` limbs reduced (XMM2); `y^2`'s high nibble (XMM0). -/
def B4 : Cut2 :=
  mk 8793 [(.rbx, .var 39)]
    [(.mm2, [.var 37, .var 38]), (.mm0, [maskB, maskB]), (.mm1, [.var 35, .var 36]),
      (.mm8, tableLanes)] []

/-- `put`'s entry in `back`: the quotient at `64(%rsp)` and `192` (lanes 0, 1), in R14 (lane
2). -/
def X : Cut2 :=
  mk 8805 [(.rbx, .var 39), (.r14, .var 53)] []
    [⟨0, 72, 8, .var 51⟩, ⟨0, 80, 8, .var 52⟩, ⟨0, 200, 8, .var 51⟩, ⟨0, 208, 8, .var 52⟩]


/-! ## The ghosts the edges give -/

/-- A carry-less product's qword (`op`: low or high) of two ghosts' values. -/
def clv (op : BinOp) (a b : Nat) : Sym := cl op (.var a) (.var b)

/-- `m`'s product's coefficients, `φ(k) = (k0, k2, k1 + k2)` times `φ²(k) = (k0, k1 + k2, k1)`,
as the code forms the operands (`k`'s lanes 13, 23, 14). -/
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

/-- `m`'s unreduced product; EBX the cell `t` (39). -/
def σ1 : List (Nat × Sym) :=
  [(39, rbxS), (31, mD0 .clmul), (32, mD1 .clmul), (33, mD0 .clmulhi), (34, mD1 .clmulhi), (35, mD2 .clmul),
    (36, mD2 .clmulhi)]

/-- A product's `y^0`, `y^1` limbs reduced (`Field.Powers.cT`). -/
def σB : List (Nat × Sym) := [(37, cT 0 (.var 31) (.var 33)), (38, cT 1 (.var 32) (.var 34))]

/-- A product's three limbs: `y^0`, `y^1` reduced, `y^2` reduced (`Field.Powers.c2T`), into the
ghosts `j`, `j + 1`, `j + 2`. -/
def σR (j : Nat) : List (Nat × Sym) := [(j, .var 37), (j + 1, .var 38), (j + 2, c2T)]

/-- The norm's `y^0` coefficient: `k` (13, 23, 14) times `m` (44, 45, 46). -/
def nD0 (op : BinOp) : Sym :=
  xr (xr (clv op 14 46) (clv op 23 45)) (xr (cl op k12 (xr (.var 46) (.var 45))) (clv op 13 44))

/-- The norm's unreduced `y^0` coefficient. -/
def σ2 : List (Nat × Sym) := [(31, nD0 .clmul), (33, nD0 .clmulhi)]

/-- The norm's `y^0` coefficient's high qword as `vpshufd $238` leaves it, shifted to its top
nibble. -/
def nMask : Sym :=
  .bin .shr .W64 (.bin .or .W64 (.un .trunc .W32 (.var 33))
    (.bin .shl .W64 (.bin .shr .W64 (.var 33) (.lit 32)) (.lit 32))) (.lit 60)

/-- The norm's `c0`, `F64::inv`'s argument: `gf2_64::reduce` of the qwords 31, 33. -/
def nRed : Sym :=
  xr (xr (.bin .mul .W64 (zS (.var 33)) (.lit 8)) (xr (.var 31) (shufLaneSym tableLanes [nMask, nMask] 0)))
    (zS (.var 33))

/-- `t`'s unreduced product: `m`'s limbs (44, 45, 46) times the norm's inverse (47). -/
def σ3 : List (Nat × Sym) :=
  [(31, clv .clmul 44 47), (32, clv .clmul 45 47), (33, clv .clmulhi 44 47),
    (34, clv .clmulhi 45 47), (35, clv .clmul 47 46), (36, clv .clmulhi 47 46)]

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

/-- The quotient's unreduced product. -/
def σ4 : List (Nat × Sym) :=
  [(31, qD0 .clmul), (32, qD1 .clmul), (33, qD0 .clmulhi), (34, qD1 .clmulhi), (35, qD2 .clmul),
    (36, qD2 .clmulhi)]

/-- `m`'s and the quotient's writes: `64(%rsp)`, `144`; `64`, `192`. -/
def limM : List (Nat × Nat × Nat) := [(0, 72, 88), (0, 152, 168)]
def limX : List (Nat × Nat × Nat) := [(0, 72, 88), (0, 200, 216)]

/-- The call's own write: its return slot. -/
def limR : List (Nat × Nat × Nat) := [(0, 0, 8)]

/-- `F64::inv`'s label. -/
def invLabel : Label := "_RNvMNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6gf2_64NtB2_3F643inv"

/-- The directives the jumps of the piece's paths go to: none. -/
def jt : List (Nat × Nat) := []

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Inv
