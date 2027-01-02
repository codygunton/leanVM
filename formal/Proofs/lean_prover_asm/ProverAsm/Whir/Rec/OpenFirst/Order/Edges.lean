module

public import ProverAsm.Whir.Rec.OpenFirst.Order.Checks
public import ProverX64V3Clmul.Whir.Open.HeapWalk.Calls
import all ProverAsm.Whir.Rec.OpenFirst.Order.Checks
import ProverAsm.Heavy

/-!
# The opened leaves are sorted and made unique: the edges' checks

`σI`: the ghosts of the next cut, from a path of the walk at `I`. `cI…`: the kernel's check that the path's state is the next cut's. `fI…`: the words that the path writes.
-/

namespace ProverAsm.Whir.Rec.OpenFirst.Order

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
def σ6963a : List (Nat × Sym) := [(21, .bin .add .W64 (.var 19) (.lit 8)), (22, .bin .add .W64 (.var 19) (.lit 16)), (24, end79), (25, .var 19)]
def σ6963b : List (Nat × Sym) := [(21, .bin .add .W64 (.var 19) (.lit 16)), (22, .bin .add .W64 (.var 19) (.lit 24)), (24, end79), (25, .bin .add .W64 (.var 19) (.lit 8))]

theorem c6963a : edgeC 96 σscan c6963 c7069 w6963.S2 = true := by decide +kernel
theorem c6963b : edgeC 96 σ6963a c6963 c7142 w6963.S1 = true := by decide +kernel
theorem c6963c : edgeC 96 σ6963b c6963 c7142 w6963.S3 = true := by decide +kernel
theorem c6963d : edgeC 96 σscan c6963 c7069 w6963.S4 = true := by decide +kernel
theorem c6963e : edgeC 96 σ6963b c6963 c7142 w6963.S5 [(2, 0, 16)] = true := by decide +kernel
theorem c6963f : edgeC 96 σscan c6963 c7069 w6963.S6 [(2, 0, 16)] = true := by decide +kernel
theorem f6963a : ∀ t < 8, findWrite 2 (0 + t) w6963.S5.mem = some (.load 2 8 8, t) := by decide +kernel
theorem f6963b : ∀ t < 8, findWrite 2 (8 + t) w6963.S5.mem = some (.load 2 0 8, t) := by decide +kernel
theorem f6963c : ∀ t < 8, findWrite 2 (0 + t) w6963.S6.mem = some (.load 2 8 8, t) := by decide +kernel
theorem f6963d : ∀ t < 8, findWrite 2 (8 + t) w6963.S6.mem = some (.load 2 0 8, t) := by decide +kernel

theorem c7508a : edgeC 96 σscan c7508 c7069 w7508.S0 = true := by decide +kernel

/-- The number at `o` is taken out, that before it at `p`, and its place is `a`. -/
def σtake (a p o : Nat) (r : Nat) : List (Nat × Sym) := [(25, .var a), (26, .var a), (27, .load r p 8), (28, .load r o 8)]

theorem c7142a : edgeC 96 (σtake 21 0 8 2) c7142 c7148 w7142.S3 = true := by decide +kernel
theorem c7142b : edgeC 96 σscan c7142 c7069 w7142.S0 = true := by decide +kernel
theorem c7142c : edgeC 96 σnext c7142 c7142 w7142.S1 = true := by decide +kernel
theorem c7142d : edgeC 96 (σtake 22 8 16 2) c7142 c7168 w7142.S2 = true := by decide +kernel

/-- The place before. -/
def b26 : Sym := .bin .add .W64 (.var 26) (.lit 18446744073709551608)
def σfirst : List (Nat × Sym) := [(25, .var 19), (29, .var 19)]
def σback : List (Nat × Sym) := [(25, .bin .add .W64 (.var 26) (.lit 18446744073709551600)), (29, b26)]
def σfound : List (Nat × Sym) := [(25, .var 29)]
def σmove : List (Nat × Sym) := [(25, .var 29), (26, .var 29), (27, .load 2 0 8)]

theorem c7148a : edgeC 96 (σfirst ++ [(30, .var 21)]) c7148 c7160 w7148.S0 [(2, 0, 8)] = true := by decide +kernel
theorem c7148b : edgeC 96 σback c7148 c7153 w7148.S1 [(2, 0, 8)] = true := by decide +kernel
theorem c7153a : edgeC 96 σmove c7153 c7148 w7153.S0 = true := by decide +kernel
theorem c7153b : edgeC 96 (σfound ++ [(30, .var 21)]) c7153 c7160 w7153.S0 = true := by decide +kernel
theorem c7168a : edgeC 96 σfirst c7168 c7135 w7168.S0 [(2, 0, 8)] = true := by decide +kernel
theorem c7168b : edgeC 96 σback c7168 c7173 w7168.S1 [(2, 0, 8)] = true := by decide +kernel
theorem c7173a : edgeC 96 σmove c7173 c7168 w7173.S0 = true := by decide +kernel
theorem c7173b : edgeC 96 σfound c7173 c7135 w7173.S0 = true := by decide +kernel
theorem c7160a : edgeC 96 σscan c7160 c7069 w7160.S0 [(3, 0, 8)] = true := by decide +kernel
theorem c7160b : edgeC 96 σnext c7160 c7142 w7160.S1 [(3, 0, 8)] = true := by decide +kernel
theorem c7160c : edgeC 96 (σtake 22 0 8 2) c7160 c7168 w7160.S2 [(3, 0, 8)] = true := by decide +kernel
theorem c7135a : edgeC 96 σscan c7135 c7069 w7135.S0 [(2, 0, 8)] = true := by decide +kernel
theorem c7135b : edgeC 96 σnext c7135 c7142 w7135.S1 [(2, 0, 8)] = true := by decide +kernel
theorem f7148a : ∀ t < 8, findWrite 2 (0 + t) w7148.S0.mem = some (.var 27, t) := by decide +kernel
theorem f7148b : ∀ t < 8, findWrite 2 (0 + t) w7148.S1.mem = some (.var 27, t) := by decide +kernel
theorem f7168a : ∀ t < 8, findWrite 2 (0 + t) w7168.S0.mem = some (.var 27, t) := by decide +kernel
theorem f7168b : ∀ t < 8, findWrite 2 (0 + t) w7168.S1.mem = some (.var 27, t) := by decide +kernel
theorem f7160a : ∀ t < 8, findWrite 3 (0 + t) w7160.S0.mem = some (.var 28, t) := by decide +kernel
theorem f7160b : ∀ t < 8, findWrite 3 (0 + t) w7160.S1.mem = some (.var 28, t) := by decide +kernel
theorem f7160c : ∀ t < 8, findWrite 3 (0 + t) w7160.S2.mem = some (.var 28, t) := by decide +kernel
theorem f7135a : ∀ t < 8, findWrite 2 (0 + t) w7135.S0.mem = some (.var 28, t) := by decide +kernel
theorem f7135b : ∀ t < 8, findWrite 2 (0 + t) w7135.S1.mem = some (.var 28, t) := by decide +kernel

/-! ## `dedup` -/

def σdone : List (Nat × Sym) := []
def σdoneL : List (Nat × Sym) := [(21, .bin .add .W64 (.var 21) (.lit 1))]

theorem c7069a : edgeC 96 σdone c7069 c7102 w7069.S0 = true := by decide +kernel
/-- The scan has found two equal numbers, and the numbers after them are even many. -/
theorem c7069b : edgeC 96 [(22, .bin .add .W64 (.var 21) (.lit 1)), (26, .bin .add .W64 (.var 19) (.bin .mul .W64 (.bin .add .W64 (.var 21) (.lit 1)) (.lit 8)))] c7069 c7109 w7069.S1 = true := by
  decide +kernel
theorem c7069c : edgeC 96 σdone c7069 c7102 w7069.S1 = true := by decide +kernel
theorem c7069d : edgeC 96 [(22, .bin .add .W64 (.var 21) (.lit 1)), (31, .bin .add .W64 (.var 21) (.lit 18446744073709551615)), (32, .bin .add .W64 (.lit 18446744073709551613) (.var 2))] c7069 c7087
    w7069.S2 = true := by decide +kernel
theorem c7069e : edgeC 96 [(21, .bin .add .W64 (.var 21) (.lit 1)), (25, .bin .add .W64 (.var 25) (.lit 8))] c7069 c7069 w7069.S3 = true := by decide +kernel
theorem c7069f : edgeC 96 [(21, .var 2)] c7069 c7102 w7069.S4 = true := by decide +kernel

/-- RCX two numbers later. -/
def j158 : Sym := .bin .add .W64 (.lit 2) (.var 21)
def j22 : Sym := .bin .add .W64 (.lit 2) (.var 22)
def e19 (i : Sym) : Sym := .bin .add .W64 (.var 19) (.bin .mul .W64 i (.lit 8))

theorem c7087a : edgeC 96 [(22, j158), (26, e19 j158)] c7087 c7109 w7087.S0 = true := by decide +kernel
theorem c7087b : edgeC 96 σdone c7087 c7102 w7087.S0 = true := by decide +kernel
theorem c7087c : edgeC 96 [(21, .bin .add .W64 (.var 21) (.lit 1)), (22, j158), (25, .bin .add .W64 (.var 25) (.lit 8)), (26, e19 j158)] c7087 c7109 w7087.S1 [(2, 8, 16)] = true := by decide +kernel
theorem c7087d : edgeC 96 σdoneL c7087 c7102 w7087.S1 [(2, 8, 16)] = true := by decide +kernel
theorem f7087 : ∀ t < 8, findWrite 2 (8 + t) w7087.S1.mem = some (.load 2 16 8, t) := by decide +kernel

/-- The number at `o` goes to the next place. -/
def σpush (o : Nat) : List (Nat × Sym) := [(25, .bin .add .W64 (.var 25) (.lit 8)), (28, .load 3 o 8)]

theorem c7109a : edgeC 96 (σpush 0) c7109 c7117 w7109.S0 = true := by decide +kernel
theorem c7109b : edgeC 96 σdone c7109 c7102 w7109.S1 = true := by decide +kernel
theorem c7109c : edgeC 96 [(22, j22), (26, e19 j22)] c7109 c7109 w7109.S1 = true := by decide +kernel
theorem c7109d : edgeC 96 (σpush 8) c7109 c7123 w7109.S2 = true := by decide +kernel
theorem c7117a : edgeC 96 [(21, .bin .add .W64 (.var 21) (.lit 1)), (26, .bin .add .W64 (elt 19 22) (.lit 8))] c7117 c7120 w7117.S0 [(2, 0, 8)] = true := by decide +kernel
theorem c7120a : edgeC 96 σdone c7120 c7102 w7120.S0 = true := by decide +kernel
theorem c7120b : edgeC 96 [(22, j22), (26, e19 j22)] c7120 c7109 w7120.S0 = true := by decide +kernel
theorem c7120c : edgeC 96 (σpush 0) c7120 c7123 w7120.S1 = true := by decide +kernel
theorem c7123a : edgeC 96 σdoneL c7123 c7102 w7123.S0 [(2, 0, 8)] = true := by decide +kernel
theorem c7123b : edgeC 96 [(21, .bin .add .W64 (.var 21) (.lit 1)), (22, j22), (26, e19 j22)] c7123 c7109 w7123.S0 [(2, 0, 8)] = true := by decide +kernel
theorem f7117 : ∀ t < 8, findWrite 2 (0 + t) w7117.S0.mem = some (.var 28, t) := by decide +kernel
theorem f7123 : ∀ t < 8, findWrite 2 (0 + t) w7123.S0.mem = some (.var 28, t) := by decide +kernel

theorem c6963s : callC 96 [] [] c6963 c7508 w6963.S0 [] [(2, 0, 16)] = true := by decide +kernel
theorem r6963a : w6963.S0.reg .rsp = some (.ptr 0 0) := by decide +kernel
theorem r6963b : w6963.S0.reg .rdi = some (.var 19) := by decide +kernel
theorem r6963c : w6963.S0.reg .rsi = some (.var 2) := by decide +kernel
theorem l6963 : writesWithin w6963.S0 ((0, 0, 96) :: []) = true := by decide +kernel

end

end ProverAsm.Whir.Rec.OpenFirst.Order
