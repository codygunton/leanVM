module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import ProverX64V3Clmul.Field.Powers.Exec

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back` for `MUL`: the quotient's cuts

The quotient `c · k⁻¹` (`F192::inv`, inlined, then `impl Mul for F192`), directives 8641 to 8805
of `ProverX64V3Clmul.Execute.SegmentsSegment.code`:

| cut | directive | what |
|---|---|---|
| `E` | 8641 (`.LBB520_1432`) | `k`'s word in R13, `144(%rsp)`, R14; `c`'s at `160`, `168`, `472` |
| `N` | 8699 | `m = φ(k) · φ²(k)` in XMM7 (lanes 0, 1) and RSI (lane 2) |
| `F` | 8728 | after `F64::inv` (8727) of the norm's `c0`: RAX; `m` at `64(%rsp)` and `144` |
| `T` | 8755 | `t = m · n⁻¹` (`mul_base`) in XMM1 (lanes 0, 1) and RDX (lane 2) |
| `X` | 8805 | the quotient `c · t` at `64(%rsp)`, `192` (lanes 0, 1) and in R14 (lane 2) |

Region 0 is the frame from `R - 8` (ghost 17), region 1 the products' lookup `.LCPI520_1`
(ghost 62, read-only). The ghosts: `k`'s lanes (13, 23, 14: R13, `144(%rsp)`, R14), `c`'s (40,
41, 42), `a`'s state code (43, the byte at `64(%rsp)`), `m`'s lanes (44, 45, 46), the inverse of
the norm (47), `t`'s lanes (48, 49, 50), the quotient's (51, 52, 53).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Inv

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Field.Powers (gSpillLo gSpillHi tableLanes)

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

/-- A cut of the piece at `i`: RSP the frame's `8`, R12 `aa`, RBP `ab`; the frame's 16-byte
stores and loads aligned, the lookup aligned and read-only. -/
def mk (i : Nat) (regs : List (Reg64 × Sym)) (vr : List (RegMm × List Sym)) (ws : List Write)
    (ret : Nat := 0) : Cut2 where
  i := i
  rs := rsF
  regs := (.rsp, .ptr 0 8) :: (.r12, .var 12) :: (.rbp, .var 7) :: regs
  vregs := vr
  words := ws ++ lkW
  bounds := [alignFactAt 0 72 16, alignFactAt 0 152 16, alignFactAt 0 168 16,
    alignFactAt 0 200 16, alignFact 1 16]
  labels := [(spill1Label, 1)]
  ro := [1]
  dirty := dirtyRs
  ret := ret

/-- `.LBB520_1432`, the quotient's entry: `k`'s lanes in R13, `144(%rsp)`, R14; `c`'s at `160`,
`168`, `472`; `a`'s state code at `64`. -/
def E : Cut2 :=
  mk 8641 [(.r13, .var 13), (.r14, .var 14)] []
    (⟨0, 72, 1, .var 43⟩ :: ⟨0, 152, 8, .var 23⟩ :: vcW)

/-- The directives the jumps of the piece's paths go to: none. -/
def jt : List (Nat × Nat) := []

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Inv
