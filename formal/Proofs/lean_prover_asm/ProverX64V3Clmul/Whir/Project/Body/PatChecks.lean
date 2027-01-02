module

public import ProverX64V3Clmul.Whir.Project.Body.PatWalks
public import ProverX64V3Clmul.Whir.Project.Body.PjKit
import all ProverX64V3Clmul.Whir.Project.Body.PatWalks

/-!
# The closure of `Terms::project`: the edges of a sweep's pass over the patterns

The ghosts that each edge sets (`p…`), and the kernel's checks of the edges (`q…`).
-/

namespace ProverX64V3Clmul.Whir.Project.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Project.Walk ProverX64V3Clmul.Whir.Kernels ProverX64V3Clmul.Whir.ChunkWalk ProverX64V3Clmul.Whir.ProjectClosure0

set_option Elab.async false

@[expose] public section

/-- Lane `j` of a vector register at a leaf. -/
def lane (S : SState) (r : RegMm) (j : Nat) : Sym := ((S.vreg r).getD []).getD j (.lit 0)

def minS : Sym := .ite (.cmp .ult .W64 (.var 64) (.var 114)) (.var 64) (.var 114)
def p3370 : List (Nat × Sym) := [(116, .lit 0), (117, minS)]
def p3370e : List (Nat × Sym) := [(117, minS)]
def shl5 : Sym := .bin .shl .W64 (.var 116) (.lit 5)
def p3389 : List (Nat × Sym) := [(106, .bin .add .W64 (.lit 8) (.bin .add .W64 shl5 (.var 72))), (110, .bin .add .W64 (.var 116) (.lit 1)), (118, .var 115),
  (119, .bin .add .W64 (.var 34) (.bin .mul .W64 (.var 116) (.lit 120))), (120, .bin .add .W64 (.var 72) shl5), (121, .bin .mul .W64 (.var 116) (.var 64))]
def p3408 : List (Nat × Sym) := [(127, .bin .add .W64 (.var 68) (.var 118))]
def w10 : Sym := .bin .add .W64 (.var 76) (.bin .mul .W64 (.bin .shl .W64 (.var 118) (.lit 10)) (.lit 8))
def p3416d : List (Nat × Sym) := [(125, .bin .add .W64 (.lit 160) (.var 124)), (126, w10), (127, .lit 0), (128, .lit 128), (129, .var 124), (130, w10)] ++
  (List.range 12).map fun j ↦ (131 + j, .lit 0)
def p109 : List (Nat × Sym) := [(109, el 70 (.bin .add .W64 (.var 118) (.var 121)))]
/-- The dot's sums at a leaf. -/
def accs (S : SState) : List (Nat × Sym) := (List.range 12).map fun j ↦ (131 + j, lane S ([RegMm.mm2, .mm1, .mm0].getD (j / 4) .mm0) (j % 4))
def p3456 : List (Nat × Sym) := [(125, .bin .add .W64 (.lit 192) (.var 125)), (127, .bin .add .W64 (.var 127) (.lit 1)), (128, .bin .sub .W64 (.var 128) (.lit 1)),
  (129, .bin .add .W64 (.lit 192) (.var 129)), (130, .bin .add .W64 (.lit 64) (.var 130))] ++ accs P3456.S0
def p3404p : List (Nat × Sym) := [(116, .var 110)]
def p3404b : List (Nat × Sym) := [(118, .bin .add .W64 (.var 118) (.lit 1))]

end

public section

theorem q3370z : edgeC 11984 p3370e c3370 c3546 P3370.S0 = true := by decide +kernel
theorem q3370 : edgeC 11984 p3370 c3370 c3389 P3370.S2 = true := by decide +kernel
theorem q3389 : edgeC 11984 p3389 c3389 c3408 P3389.S0 = true := by decide +kernel
theorem q3408a : edgeC 11984 [] c3408 c3416p P3408.S0 [(33, 0, 8)] = true := by decide +kernel
theorem q3408b : edgeC 11984 p3408 c3408 c3411 P3408.S1 = true := by decide +kernel
theorem q3411a : edgeC 11984 [] c3411 c3416p P3411.S0 = true := by decide +kernel
theorem q3411b : edgeC 11984 [] c3411 c3416p P3411.S1 [(34, 0, 8)] = true := by decide +kernel
theorem q3416n : edgeC 11984 [] c3416 c3404 P3416.S1 = true := by decide +kernel
theorem q3416s : edgeC 11984 p109 c3416 c3536 P3416.S2 = true := by decide +kernel
theorem q3416d : edgeC 11984 p3416d c3416 c3456 P3416.S5 = true := by decide +kernel
theorem q3456 : edgeC 11984 p3456 c3456 c3456 P3456.S0 = true := by decide +kernel
theorem q3456e : edgeC 11984 (accs P3456.S0) c3456 c3501 P3456.S0 = true := by decide +kernel
theorem q3501 : edgeC 11984 p109 c3501 c3536 P3501.S0 [(33, 0, 32)] = true := by decide +kernel
theorem q3536 : edgeC 11984 [] c3536 c3404 P3536.S1 [(34, 0, 24)] = true := by decide +kernel
theorem q3404e : edgeC 11984 [] c3404 c3546 P3404.S0 = true := by decide +kernel
theorem q3404p : edgeC 11984 p3404p c3404 c3389 P3404.S0 = true := by decide +kernel
theorem q3404b : edgeC 11984 p3404b c3404 c3408 P3404.S1 = true := by decide +kernel

/-! ## The stores -/

def lo2 (i : Nat) : Sym := .bin .xor .W64 (.var (133 + 4 * i)) (.var (131 + 4 * i))
def hi2 (i : Nat) : Sym := .bin .xor .W64 (.var (134 + 4 * i)) (.var (132 + 4 * i))

theorem s3408 : wal P3408.S0 33 = true ∧ wok P3408.S0 33 0 = true ∧ wat P3408.S0 33 0 = .lit 0 := by decide +kernel
theorem s3411 : wal P3411.S1 34 = true ∧ wok P3411.S1 34 0 = true ∧ wat P3411.S1 34 0 = .lit 0 := by decide +kernel
theorem s3501 : wal P3501.S0 33 = true ∧ (∀ j < 4, wok P3501.S0 33 (8 * j) = true) ∧ wat P3501.S0 33 0 = .lit 1 ∧
    (∀ l < 2, acEq 4 (wat P3501.S0 33 (8 + 8 * l)) (redV (sh2 [hi2 0, hi2 1] l) (lo2 l) (hi2 l)) = true) ∧
    acEq 4 (wat P3501.S0 33 24) (redG (shN (hi2 2)) (lo2 2) (hi2 2)) = true := by decide +kernel
theorem s3536 : wal P3536.S1 34 = true ∧ ∀ l < 3, wok P3536.S1 34 (8 * l) = true ∧ wat P3536.S1 34 (8 * l) = .load 33 (8 + 8 * l) 8 := by decide +kernel

end

end ProverX64V3Clmul.Whir.Project.Body
