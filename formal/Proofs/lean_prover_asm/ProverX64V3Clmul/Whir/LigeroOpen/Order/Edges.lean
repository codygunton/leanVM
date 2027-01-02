module

public import ProverX64V3Clmul.Whir.LigeroOpen.Order.Checks
public import ProverX64V3Clmul.Whir.Open.HeapWalk.Calls
import all ProverX64V3Clmul.Whir.LigeroOpen.Order.Checks
import ProverAsm.Heavy

/-!
# The queries are sorted and made unique: the edges' checks

`σI`: the ghosts of the next cut, from a path of the walk at `I`. `cI…`: the kernel's check that the path's state is the next cut's. `fI…`: the words that the path writes.
-/

namespace ProverX64V3Clmul.Whir.LigeroOpen.Order

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverX64V3Clmul.Whir.Open.Groups (elt)

set_option Elab.async false

@[expose] public section

/-! ## The sort -/

/-- The next pair of numbers. -/
def σnext : List (Nat × Sym) := [(21, .bin .add .W64 (.lit 16) (.var 21)), (22, .bin .add .W64 (.lit 16) (.var 22)), (25, .bin .add .W64 (.var 21) (.lit 8))]

/-- `dedup`'s scan from the second number on. -/
def σscan : List (Nat × Sym) := [(21, .lit 1), (25, .var 19)]

def end79 : Sym := .bin .add .W64 (.var 19) (.bin .mul .W64 (.var 2) (.lit 8))

/-- The sort from the second number on, and from the third one on. -/
def σ1077a : List (Nat × Sym) := [(21, .bin .add .W64 (.var 19) (.lit 8)), (22, .bin .add .W64 (.var 19) (.lit 16)), (24, end79), (25, .var 19)]
def σ1077b : List (Nat × Sym) := [(21, .bin .add .W64 (.var 19) (.lit 16)), (22, .bin .add .W64 (.var 19) (.lit 24)), (24, end79), (25, .bin .add .W64 (.var 19) (.lit 8))]

theorem c1077a : edgeC 0 σscan c1077 c1114 w1077.S1 = true := by decide +kernel
theorem c1077b : edgeC 0 σ1077a c1077 c1188 w1077.S0 = true := by decide +kernel
theorem c1077c : edgeC 0 σ1077b c1077 c1188 w1077.S2 = true := by decide +kernel
theorem c1077d : edgeC 0 σscan c1077 c1114 w1077.S3 = true := by decide +kernel
theorem c1077e : edgeC 0 σ1077b c1077 c1188 w1077.S4 [(2, 0, 16)] = true := by decide +kernel
theorem c1077f : edgeC 0 σscan c1077 c1114 w1077.S5 [(2, 0, 16)] = true := by decide +kernel
theorem f1077a : ∀ t < 8, findWrite 2 (0 + t) w1077.S4.mem = some (.load 2 8 8, t) := by decide +kernel
theorem f1077b : ∀ t < 8, findWrite 2 (8 + t) w1077.S4.mem = some (.load 2 0 8, t) := by decide +kernel
theorem f1077c : ∀ t < 8, findWrite 2 (0 + t) w1077.S5.mem = some (.load 2 8 8, t) := by decide +kernel
theorem f1077d : ∀ t < 8, findWrite 2 (8 + t) w1077.S5.mem = some (.load 2 0 8, t) := by decide +kernel

theorem c1112a : edgeC 0 σscan c1112 c1114 w1112.S0 = true := by decide +kernel

/-- The number at `o` is taken out, that before it at `p`, and its place is `a`. -/
def σtake (a p o : Nat) (r : Nat) : List (Nat × Sym) := [(25, .var a), (26, .var a), (27, .load r p 8), (28, .load r o 8)]

theorem c1188a : edgeC 0 (σtake 21 0 8 2) c1188 c1194 w1188.S3 = true := by decide +kernel
theorem c1188b : edgeC 0 σscan c1188 c1114 w1188.S0 = true := by decide +kernel
theorem c1188c : edgeC 0 σnext c1188 c1188 w1188.S1 = true := by decide +kernel
theorem c1188d : edgeC 0 (σtake 22 8 16 2) c1188 c1214 w1188.S2 = true := by decide +kernel

/-- The place before. -/
def b26 : Sym := .bin .add .W64 (.var 26) (.lit 18446744073709551608)
def σfirst : List (Nat × Sym) := [(25, .var 19), (29, .var 19)]
def σback : List (Nat × Sym) := [(25, .bin .add .W64 (.var 26) (.lit 18446744073709551600)), (29, b26)]
def σfound : List (Nat × Sym) := [(25, .var 29)]
def σmove : List (Nat × Sym) := [(25, .var 29), (26, .var 29), (27, .load 2 0 8)]

theorem c1194a : edgeC 0 (σfirst ++ [(30, .var 21)]) c1194 c1206 w1194.S0 [(2, 0, 8)] = true := by decide +kernel
theorem c1194b : edgeC 0 σback c1194 c1198 w1194.S1 [(2, 0, 8)] = true := by decide +kernel
theorem c1198a : edgeC 0 σmove c1198 c1194 w1198.S0 = true := by decide +kernel
theorem c1198b : edgeC 0 (σfound ++ [(30, .var 21)]) c1198 c1206 w1198.S0 = true := by decide +kernel
theorem c1214a : edgeC 0 σfirst c1214 c1181 w1214.S0 [(2, 0, 8)] = true := by decide +kernel
theorem c1214b : edgeC 0 σback c1214 c1218 w1214.S1 [(2, 0, 8)] = true := by decide +kernel
theorem c1218a : edgeC 0 σmove c1218 c1214 w1218.S0 = true := by decide +kernel
theorem c1218b : edgeC 0 σfound c1218 c1181 w1218.S0 = true := by decide +kernel
theorem c1206a : edgeC 0 σscan c1206 c1114 w1206.S0 [(3, 0, 8)] = true := by decide +kernel
theorem c1206b : edgeC 0 σnext c1206 c1188 w1206.S1 [(3, 0, 8)] = true := by decide +kernel
theorem c1206c : edgeC 0 (σtake 22 0 8 2) c1206 c1214 w1206.S2 [(3, 0, 8)] = true := by decide +kernel
theorem c1181a : edgeC 0 σscan c1181 c1114 w1181.S0 [(2, 0, 8)] = true := by decide +kernel
theorem c1181b : edgeC 0 σnext c1181 c1188 w1181.S1 [(2, 0, 8)] = true := by decide +kernel
theorem f1194a : ∀ t < 8, findWrite 2 (0 + t) w1194.S0.mem = some (.var 27, t) := by decide +kernel
theorem f1194b : ∀ t < 8, findWrite 2 (0 + t) w1194.S1.mem = some (.var 27, t) := by decide +kernel
theorem f1214a : ∀ t < 8, findWrite 2 (0 + t) w1214.S0.mem = some (.var 27, t) := by decide +kernel
theorem f1214b : ∀ t < 8, findWrite 2 (0 + t) w1214.S1.mem = some (.var 27, t) := by decide +kernel
theorem f1206a : ∀ t < 8, findWrite 3 (0 + t) w1206.S0.mem = some (.var 28, t) := by decide +kernel
theorem f1206b : ∀ t < 8, findWrite 3 (0 + t) w1206.S1.mem = some (.var 28, t) := by decide +kernel
theorem f1206c : ∀ t < 8, findWrite 3 (0 + t) w1206.S2.mem = some (.var 28, t) := by decide +kernel
theorem f1181a : ∀ t < 8, findWrite 2 (0 + t) w1181.S0.mem = some (.var 28, t) := by decide +kernel
theorem f1181b : ∀ t < 8, findWrite 2 (0 + t) w1181.S1.mem = some (.var 28, t) := by decide +kernel

/-! ## `dedup` -/

def σdone : List (Nat × Sym) := []
def σdoneL : List (Nat × Sym) := [(21, .bin .add .W64 (.var 21) (.lit 1))]

theorem c1114a : edgeC 0 σdone c1114 c1148 w1114.S0 = true := by decide +kernel
/-- The scan has found two equal numbers, and the numbers after them are even many. -/
theorem c1114b : edgeC 0 [(22, .bin .add .W64 (.var 21) (.lit 1)), (26, .bin .add .W64 (.var 19) (.bin .mul .W64 (.bin .add .W64 (.var 21) (.lit 1)) (.lit 8)))] c1114 c1156 w1114.S1 = true := by
  decide +kernel
theorem c1114c : edgeC 0 σdone c1114 c1148 w1114.S1 = true := by decide +kernel
theorem c1114d : edgeC 0 [(22, .bin .add .W64 (.var 21) (.lit 1)), (31, .bin .add .W64 (.var 21) (.lit 18446744073709551615)), (32, .bin .add .W64 (.lit 18446744073709551613) (.var 2))] c1114 c1134
    w1114.S2 = true := by decide +kernel
theorem c1114e : edgeC 0 [(21, .bin .add .W64 (.var 21) (.lit 1)), (25, .bin .add .W64 (.var 25) (.lit 8))] c1114 c1114 w1114.S3 = true := by decide +kernel
theorem c1114f : edgeC 0 [(21, .var 2)] c1114 c1148 w1114.S4 = true := by decide +kernel

/-- RCX two numbers later. -/
def j158 : Sym := .bin .add .W64 (.lit 2) (.var 21)
def j22 : Sym := .bin .add .W64 (.lit 2) (.var 22)
def e19 (i : Sym) : Sym := .bin .add .W64 (.var 19) (.bin .mul .W64 i (.lit 8))

theorem c1134a : edgeC 0 [(22, j158), (26, e19 j158)] c1134 c1156 w1134.S0 = true := by decide +kernel
theorem c1134b : edgeC 0 σdone c1134 c1148 w1134.S0 = true := by decide +kernel
theorem c1134c : edgeC 0 [(21, .bin .add .W64 (.var 21) (.lit 1)), (22, j158), (25, .bin .add .W64 (.var 25) (.lit 8)), (26, e19 j158)] c1134 c1156 w1134.S1 [(2, 8, 16)] = true := by decide +kernel
theorem c1134d : edgeC 0 σdoneL c1134 c1148 w1134.S1 [(2, 8, 16)] = true := by decide +kernel
theorem f1134 : ∀ t < 8, findWrite 2 (8 + t) w1134.S1.mem = some (.load 2 16 8, t) := by decide +kernel

/-- The number at `o` goes to the next place. -/
def σpush (o : Nat) : List (Nat × Sym) := [(25, .bin .add .W64 (.var 25) (.lit 8)), (28, .load 3 o 8)]

theorem c1156a : edgeC 0 (σpush 0) c1156 c1164 w1156.S0 = true := by decide +kernel
theorem c1156b : edgeC 0 σdone c1156 c1148 w1156.S1 = true := by decide +kernel
theorem c1156c : edgeC 0 [(22, j22), (26, e19 j22)] c1156 c1156 w1156.S1 = true := by decide +kernel
theorem c1156d : edgeC 0 (σpush 8) c1156 c1170 w1156.S2 = true := by decide +kernel
theorem c1164a : edgeC 0 [(21, .bin .add .W64 (.var 21) (.lit 1)), (26, .bin .add .W64 (elt 19 22) (.lit 8))] c1164 c1166 w1164.S0 [(2, 0, 8)] = true := by decide +kernel
theorem c1166a : edgeC 0 σdone c1166 c1148 w1166.S0 = true := by decide +kernel
theorem c1166b : edgeC 0 [(22, j22), (26, e19 j22)] c1166 c1156 w1166.S0 = true := by decide +kernel
theorem c1166c : edgeC 0 (σpush 0) c1166 c1170 w1166.S1 = true := by decide +kernel
theorem c1170a : edgeC 0 σdoneL c1170 c1148 w1170.S0 [(2, 0, 8)] = true := by decide +kernel
theorem c1170b : edgeC 0 [(21, .bin .add .W64 (.var 21) (.lit 1)), (22, j22), (26, e19 j22)] c1170 c1156 w1170.S0 [(2, 0, 8)] = true := by decide +kernel
theorem f1164 : ∀ t < 8, findWrite 2 (0 + t) w1164.S0.mem = some (.var 28, t) := by decide +kernel
theorem f1170 : ∀ t < 8, findWrite 2 (0 + t) w1170.S0.mem = some (.var 28, t) := by decide +kernel


end

end ProverX64V3Clmul.Whir.LigeroOpen.Order
