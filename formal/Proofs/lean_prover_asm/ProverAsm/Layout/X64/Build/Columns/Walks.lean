module

public import ProverAsm.Layout.X64.Build.Columns.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.X64.Build.Columns.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
import ProverAsm.Heavy

/-!
# `Witness::columns` inlined into `cpu::prove_execution`: the walks

One walk from each cut of `Cuts.lean`, and what the proof reads of the two copies.
-/

namespace ProverAsm.Layout.X64.Columns

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

sym_walk wS := run code jt cuts cS.i cS.S
sym_walk wR := run code jt cuts cR.i cR.S
sym_walk wO := run code jt cuts cO.i cO.S
sym_walk wO2 := run code jt cuts cO2.i cO2.S
sym_walk wI := run code jt cuts cI.i cI.S
sym_walk wI2 := run code jt cuts cI2.i cI2.S

/-- A word that a blend of dwords put together again from its two halves, as the word. -/
def whole : Sym → Sym
  | .bin .or .W64 (.un .trunc .W32 a) (.bin .shl .W64 (.bin .shr .W64 b (.lit 32)) (.lit 32)) =>
    if a = b then a else .bin .or .W64 (.un .trunc .W32 a) (.bin .shl .W64 (.bin .shr .W64 b (.lit 32)) (.lit 32))
  | s => s

/-- What the end of a copy of `n` words to the columns from byte `lo` of the result has: RSP, the result in R12, R14 and
R15 as at the start, RBX the constant that the second copy uses; memory changed only in these columns' slices, each the
address and the length in the `Vec`'s header. -/
def copyOk (S : SState) (lo n : Nat) : Bool :=
  S.reg .rsp == some (.ptr 0 0) && S.reg .r12 == some (.ptr 2 0) && S.reg .r14 == some (.var 21) &&
    S.reg .r15 == some (.ptr 0 1264) && S.reg .rbx == some (.lit 2305843009213693951) &&
    writesWithin S [(2, lo, lo + 16 * n)] && (List.range (16 * n)).all fun i =>
      (findWrite 2 (lo + i) S.mem).map (fun q => (whole q.1, q.2)) ==
        some (.load 1 (24 * (i / 16) + 8 + 8 * (i % 16 / 8)) 8, i % 8)

theorem wO_copy : copyOk wO.S0 1856 36 = true := by heavy_decide

theorem wO2_copy : (copyOk wO2.S0 1856 36 && copyOk wO2.S1 1856 36 && copyOk wO2.S2 1856 36) = true := by
  heavy_decide

theorem wI_copy : copyOk wI.S0 2432 27 = true := by heavy_decide

theorem wI2_copy : (copyOk wI2.S0 2432 27 && copyOk wI2.S1 2432 27 && copyOk wI2.S2 2432 27) = true := by
  heavy_decide

/-- `n` cut to 61 bits, as the code computes it. -/
def bzS (n : Nat) : Sym := .bin .bzhi .W64 (.lit n) (.bin .merge .W8 (.reg .r11) (.lit 61))

/-- The smaller of `x` and `n`, as the code computes it. -/
def minS (x : Sym) (n : Nat) : Sym := .ite (.not (.cmp .ult .W64 x (.lit n))) (.lit n) x

/-- The registers at the second cut of a copy of `n` words to byte `lo`, with `r` columns from it on. -/
def midOk (S : SState) (lo n r : Nat) : Bool :=
  let N := 2305843009213693951 + n
  [(Reg64.rsp, Sym.ptr 0 0), (.r12, .ptr 2 0), (.r14, .var 21), (.r15, .ptr 0 1264), (.rbx, .lit 2305843009213693951),
    (.rax, .ptr 1 0), (.rcx, .lit (3 * n)), (.rsi, .ptr 1 0), (.r8, .lit N), (.r9, minS (bzS N) r), (.r10, .lit r),
    (.rdx, bzS N), (.rdi, .ptr 2 lo)].all (fun q => S.reg q.1 == some q.2) && S.mem.isEmpty

theorem wO_mid : midOk wO.S1 1856 36 94 = true := by heavy_decide

theorem wI_mid : midOk wI.S1 2432 27 58 = true := by heavy_decide

/-! ## The loop over the placements -/

/-- What a turn's end has: the registers of the next turn, and the slice `sa`, `sl` at region 2. -/
def turnOk (S : SState) (sa sl : Sym) : Bool :=
  S.reg .rsp == some (.ptr 0 0) && S.reg .r8 == some (.lit 1) && S.reg .r10 == some (.ptr 2 24) &&
    S.reg .r14 == some (.ptr 1 40) && S.reg .rbp == some (.bin .add .W64 (.var 7) (.lit 1)) &&
    [Reg64.rbx, .r9, .r11, .r12, .r15].all (fun r => S.reg r == some (.var r.idx)) &&
    S.mem == [⟨2, 8, 8, sl⟩, ⟨2, 0, 8, sa⟩]

/-- The address of slot `i + K` as the code computes it: `K` is `-23` or `-91`. -/
def slotS (K : Nat) : Sym :=
  .bin .add .W64 (.var 9) (.bin .mul .W64 (.bin .add .W64 (.var 15)
    (.bin .shl .W64 (.bin .add .W64 (.var 7) (.lit K)) (.var 12))) (.lit 8))

/-- The address of the column's placement. -/
def placeS : Sym := .bin .add .W64 (.var 9) (.bin .mul .W64 (.var 23) (.lit 8))

/-- The length of the column's placement. -/
def lenS : Sym := .bin .shl .W64 (.lit 1) (.un (.zext .W8) .W32 (.un (.bytes 0 1) .W64 (.var 22)))

theorem wR_turn : (turnOk wR.S2 (slotS 18446744073709551593) (.var 1) && turnOk wR.S3 (.lit 8) (.lit 0) &&
    turnOk wR.S5 placeS lenS && turnOk wR.S9 (slotS 18446744073709551525) (.var 1)) = true := by
  heavy_decide

/-- The registers and the write of the start's end. -/
def startOk (S : SState) : Bool :=
  [(Reg64.rsp, Sym.ptr 0 0), (.r8, .lit 1), (.r9, .var 21), (.r10, .ptr 2 8), (.r11, .var 22),
    (.r12, .bin .and .W32 (.var 12) (.lit 63)), (.r14, .ptr 1 16), (.r15, .var 15),
    (.rbx, .bin .shl .W64 (.lit 1) (.bin .and .W32 (.var 12) (.lit 63))), (.rbp, .lit 0)].all (fun q =>
      S.reg q.1 == some q.2) && S.mem == [⟨0, 120, 8, .ptr 2 0⟩]

theorem wS_start : startOk wS.S1 = true := by heavy_decide

end

end ProverAsm.Layout.X64.Columns
