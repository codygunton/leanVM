module

public import ProverX64V3Clmul.Whir.Open.Groups.Checks
import all ProverX64V3Clmul.Whir.Open.Groups.Checks
import ProverAsm.Heavy

/-!
# `CutTree::groups`: the edges' checks

`σI`: the ghosts of the next cut, from a path of the walk at `I`. `cI…`: the kernel's check that the path's state is the next cut's. `fI…`: the words that the path writes.
-/

namespace ProverX64V3Clmul.Whir.Open.Groups

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk

set_option Elab.async false

@[expose] public section

/-! ## The copy -/

/-- A shifted lane. -/
def shS (o : Nat) : Sym := .ite (.cmp .ult .W64 (.var 23) (.lit 64)) (.bin .shr .W64 (.load 2 o 8) (.var 23)) (.lit 0)

/-- RDX after a turn. -/
def i43 : Sym := .bin .sub .W64 (.var 21) (.lit 18446744073709551488)

def σ43 : List (Nat × Sym) := [(21, i43), (25, .bin .add .W64 (.var 3) i43), (26, .bin .add .W64 (.var 19) i43)]

/-- From the multiple of sixteen on, one number a turn. -/
def σ43a : List (Nat × Sym) := [(21, .var 24), (25, elt 3 24), (26, elt 19 24)]

/-- From there on, four numbers a turn. -/
def σ43b : List (Nat × Sym) := [(21, .var 24), (24, .bin .and .W64 (.bin .add .W64 (.lit 12) (.var 22)) (.var 2)), (25, elt 3 24), (26, elt 19 24)]

theorem c43a : edgeC 64 σ43 c43 c43 w43.S0 [(3, 0, 128)] = true := by decide +kernel
theorem c43b : edgeC 64 [] c43 c79 w43.S1 [(3, 0, 128)] = true := by decide +kernel
theorem c43c : edgeC 64 σ43a c43 c101 w43.S2 [(3, 0, 128)] = true := by decide +kernel
theorem c43d : edgeC 64 σ43b c43 c70 w43.S3 [(3, 0, 128)] = true := by decide +kernel
theorem f43a : ∀ j < 16, ∀ t < 8, findWrite 3 (8 * j + t) w43.S0.mem = some (shS (8 * j), t) := by decide +kernel
theorem f43b : ∀ j < 16, ∀ t < 8, findWrite 3 (8 * j + t) w43.S1.mem = some (shS (8 * j), t) := by decide +kernel
theorem f43c : ∀ j < 16, ∀ t < 8, findWrite 3 (8 * j + t) w43.S2.mem = some (shS (8 * j), t) := by decide +kernel
theorem f43d : ∀ j < 16, ∀ t < 8, findWrite 3 (8 * j + t) w43.S3.mem = some (shS (8 * j), t) := by decide +kernel
def i70 : Sym := .bin .add .W64 (.lit 4) (.var 21)

def σ70 : List (Nat × Sym) := [(21, i70), (25, .bin .add .W64 (.var 3) (.bin .mul .W64 i70 (.lit 8))), (26, .bin .add .W64 (.var 19) (.bin .mul .W64 i70 (.lit 8)))]

theorem c70a : edgeC 64 σ70 c70 c70 w70.S0 [(3, 0, 32)] = true := by decide +kernel
theorem c70b : edgeC 64 σ43a c70 c101 w70.S1 [(3, 0, 32)] = true := by decide +kernel
theorem c70c : edgeC 64 [] c70 c79 w70.S1 [(3, 0, 32)] = true := by decide +kernel
theorem f70a : ∀ j < 4, ∀ t < 8, findWrite 3 (8 * j + t) w70.S0.mem = some (shS (8 * j), t) := by decide +kernel
theorem f70b : ∀ j < 4, ∀ t < 8, findWrite 3 (8 * j + t) w70.S1.mem = some (shS (8 * j), t) := by decide +kernel
def i101 : Sym := .bin .add .W64 (.var 21) (.lit 1)

def σ101 : List (Nat × Sym) := [(21, i101), (25, .bin .add .W64 (.var 3) (.bin .mul .W64 i101 (.lit 8))), (26, .bin .add .W64 (.var 19) (.bin .mul .W64 i101 (.lit 8)))]

theorem c101a : edgeC 64 σ101 c101 c101 w101.S0 [(3, 0, 8)] = true := by decide +kernel
theorem c101b : edgeC 64 [] c101 c79 w101.S1 [(3, 0, 8)] = true := by decide +kernel
theorem c101c : edgeC 64 [(21, .lit 1)] c101 c110 w101.S1 [(3, 0, 8)] = true := by decide +kernel
theorem f101a : ∀ t < 8, findWrite 3 (0 + t) w101.S0.mem = some (.bin .shr .W64 (.load 2 0 8) (.var 23), t) := by decide +kernel
theorem f101b : ∀ t < 8, findWrite 3 (0 + t) w101.S1.mem = some (.bin .shr .W64 (.load 2 0 8) (.var 23), t) := by decide +kernel

/-! ## The sort -/

/-- The next pair of numbers. -/
def σnext : List (Nat × Sym) := [(21, .bin .add .W64 (.lit 16) (.var 21)), (22, .bin .add .W64 (.lit 16) (.var 22)), (25, .bin .add .W64 (.var 21) (.lit 8))]

/-- `dedup`'s scan from the second number on. -/
def σscan : List (Nat × Sym) := [(21, .lit 1), (25, .var 19)]

def end79 : Sym := .bin .add .W64 (.var 19) (.bin .mul .W64 (.var 2) (.lit 8))

/-- The sort from the second number on, and from the third one on. -/
def σ79a : List (Nat × Sym) := [(21, .bin .add .W64 (.var 19) (.lit 8)), (22, .bin .add .W64 (.var 19) (.lit 16)), (24, end79), (25, .var 19)]
def σ79b : List (Nat × Sym) := [(21, .bin .add .W64 (.var 19) (.lit 16)), (22, .bin .add .W64 (.var 19) (.lit 24)), (24, end79), (25, .bin .add .W64 (.var 19) (.lit 8))]

theorem c79a : edgeC 64 σscan c79 c139 w79.S1 = true := by decide +kernel
theorem c79b : edgeC 64 σ79a c79 c210 w79.S2 = true := by decide +kernel
theorem c79c : edgeC 64 σ79b c79 c210 w79.S3 = true := by decide +kernel
theorem c79d : edgeC 64 σscan c79 c139 w79.S4 = true := by decide +kernel
theorem c79e : edgeC 64 σ79b c79 c210 w79.S5 [(2, 0, 16)] = true := by decide +kernel
theorem c79f : edgeC 64 σscan c79 c139 w79.S6 [(2, 0, 16)] = true := by decide +kernel
theorem f79a : ∀ t < 8, findWrite 2 (0 + t) w79.S5.mem = some (.load 2 8 8, t) := by decide +kernel
theorem f79b : ∀ t < 8, findWrite 2 (8 + t) w79.S5.mem = some (.load 2 0 8, t) := by decide +kernel
theorem f79c : ∀ t < 8, findWrite 2 (0 + t) w79.S6.mem = some (.load 2 8 8, t) := by decide +kernel
theorem f79d : ∀ t < 8, findWrite 2 (8 + t) w79.S6.mem = some (.load 2 0 8, t) := by decide +kernel

theorem c261a : edgeC 64 σscan c261 c139 w261.S0 = true := by decide +kernel

/-- The number at `o` is taken out, that before it at `p`, and its place is `a`. -/
def σtake (a p o : Nat) (r : Nat) : List (Nat × Sym) := [(25, .var a), (26, .var a), (27, .load r p 8), (28, .load r o 8)]

theorem c210a : edgeC 64 (σtake 21 0 8 2) c210 c224 w210.S0 = true := by decide +kernel
theorem c210b : edgeC 64 σscan c210 c139 w210.S1 = true := by decide +kernel
theorem c210c : edgeC 64 σnext c210 c210 w210.S2 = true := by decide +kernel
theorem c210d : edgeC 64 (σtake 22 8 16 2) c210 c246 w210.S3 = true := by decide +kernel

/-- The place before. -/
def b26 : Sym := .bin .add .W64 (.var 26) (.lit 18446744073709551608)
def σfirst : List (Nat × Sym) := [(25, .var 19), (29, .var 19)]
def σback : List (Nat × Sym) := [(25, .bin .add .W64 (.var 26) (.lit 18446744073709551600)), (29, b26)]
def σfound : List (Nat × Sym) := [(25, .var 29)]
def σmove : List (Nat × Sym) := [(25, .var 29), (26, .var 29), (27, .load 2 0 8)]

theorem c224a : edgeC 64 (σfirst ++ [(30, .var 21)]) c224 c237 w224.S0 [(2, 0, 8)] = true := by decide +kernel
theorem c224b : edgeC 64 σback c224 c229 w224.S1 [(2, 0, 8)] = true := by decide +kernel
theorem c229a : edgeC 64 σmove c229 c224 w229.S0 = true := by decide +kernel
theorem c229b : edgeC 64 (σfound ++ [(30, .var 21)]) c229 c237 w229.S0 = true := by decide +kernel
theorem c246a : edgeC 64 σfirst c246 c203 w246.S0 [(2, 0, 8)] = true := by decide +kernel
theorem c246b : edgeC 64 σback c246 c251 w246.S1 [(2, 0, 8)] = true := by decide +kernel
theorem c251a : edgeC 64 σmove c251 c246 w251.S0 = true := by decide +kernel
theorem c251b : edgeC 64 σfound c251 c203 w251.S0 = true := by decide +kernel
theorem c237a : edgeC 64 σscan c237 c139 w237.S0 [(3, 0, 8)] = true := by decide +kernel
theorem c237b : edgeC 64 σnext c237 c210 w237.S1 [(3, 0, 8)] = true := by decide +kernel
theorem c237c : edgeC 64 (σtake 22 0 8 2) c237 c246 w237.S2 [(3, 0, 8)] = true := by decide +kernel
theorem c203a : edgeC 64 σscan c203 c139 w203.S0 [(2, 0, 8)] = true := by decide +kernel
theorem c203b : edgeC 64 σnext c203 c210 w203.S1 [(2, 0, 8)] = true := by decide +kernel
theorem f224a : ∀ t < 8, findWrite 2 (0 + t) w224.S0.mem = some (.var 27, t) := by decide +kernel
theorem f224b : ∀ t < 8, findWrite 2 (0 + t) w224.S1.mem = some (.var 27, t) := by decide +kernel
theorem f246a : ∀ t < 8, findWrite 2 (0 + t) w246.S0.mem = some (.var 27, t) := by decide +kernel
theorem f246b : ∀ t < 8, findWrite 2 (0 + t) w246.S1.mem = some (.var 27, t) := by decide +kernel
theorem f237a : ∀ t < 8, findWrite 3 (0 + t) w237.S0.mem = some (.var 28, t) := by decide +kernel
theorem f237b : ∀ t < 8, findWrite 3 (0 + t) w237.S1.mem = some (.var 28, t) := by decide +kernel
theorem f237c : ∀ t < 8, findWrite 3 (0 + t) w237.S2.mem = some (.var 28, t) := by decide +kernel
theorem f203a : ∀ t < 8, findWrite 2 (0 + t) w203.S0.mem = some (.var 28, t) := by decide +kernel
theorem f203b : ∀ t < 8, findWrite 2 (0 + t) w203.S1.mem = some (.var 28, t) := by decide +kernel

/-! ## `dedup` -/

def σdone : List (Nat × Sym) := []
def σdoneL : List (Nat × Sym) := [(21, .bin .add .W64 (.var 21) (.lit 1))]

theorem c139a : edgeC 64 σdone c139 c110 w139.S0 = true := by decide +kernel
/-- The scan has found two equal numbers, and the numbers after them are even many. -/
theorem c139b : edgeC 64 [(22, .bin .add .W64 (.var 21) (.lit 1)), (26, .bin .add .W64 (.var 19) (.bin .mul .W64 (.bin .add .W64 (.var 21) (.lit 1)) (.lit 8)))] c139 c177 w139.S1 = true := by
  decide +kernel
theorem c139c : edgeC 64 σdone c139 c110 w139.S1 = true := by decide +kernel
theorem c139d : edgeC 64 [(22, .bin .add .W64 (.var 21) (.lit 1)), (31, .bin .add .W64 (.var 21) (.lit 18446744073709551615)), (32, .bin .add .W64 (.var 2) (.lit 18446744073709551613))] c139 c158
    w139.S2 = true := by decide +kernel
theorem c139e : edgeC 64 [(21, .bin .add .W64 (.var 21) (.lit 1)), (25, .bin .add .W64 (.var 25) (.lit 8))] c139 c139 w139.S3 = true := by decide +kernel
theorem c139f : edgeC 64 [(21, .var 2)] c139 c110 w139.S4 = true := by decide +kernel

/-- RCX two numbers later. -/
def j158 : Sym := .bin .add .W64 (.lit 2) (.var 21)
def j22 : Sym := .bin .add .W64 (.lit 2) (.var 22)
def e19 (i : Sym) : Sym := .bin .add .W64 (.var 19) (.bin .mul .W64 i (.lit 8))

theorem c158a : edgeC 64 [(22, j158), (26, e19 j158)] c158 c177 w158.S0 = true := by decide +kernel
theorem c158b : edgeC 64 σdone c158 c110 w158.S0 = true := by decide +kernel
theorem c158c : edgeC 64 [(21, .bin .add .W64 (.var 21) (.lit 1)), (22, j158), (25, .bin .add .W64 (.var 25) (.lit 8)), (26, e19 j158)] c158 c177 w158.S1 [(2, 8, 16)] = true := by decide +kernel
theorem c158d : edgeC 64 σdoneL c158 c110 w158.S1 [(2, 8, 16)] = true := by decide +kernel
theorem f158 : ∀ t < 8, findWrite 2 (8 + t) w158.S1.mem = some (.load 2 16 8, t) := by decide +kernel

/-- The number at `o` goes to the next place. -/
def σpush (o : Nat) : List (Nat × Sym) := [(25, .bin .add .W64 (.var 25) (.lit 8)), (28, .load 3 o 8)]

theorem c177a : edgeC 64 (σpush 0) c177 c186 w177.S0 = true := by decide +kernel
theorem c177b : edgeC 64 σdone c177 c110 w177.S1 = true := by decide +kernel
theorem c177c : edgeC 64 [(22, j22), (26, e19 j22)] c177 c177 w177.S1 = true := by decide +kernel
theorem c177d : edgeC 64 (σpush 8) c177 c192 w177.S2 = true := by decide +kernel
theorem c186a : edgeC 64 [(21, .bin .add .W64 (.var 21) (.lit 1)), (26, .bin .add .W64 (elt 19 22) (.lit 8))] c186 c189 w186.S0 [(2, 0, 8)] = true := by decide +kernel
theorem c189a : edgeC 64 σdone c189 c110 w189.S0 = true := by decide +kernel
theorem c189b : edgeC 64 [(22, j22), (26, e19 j22)] c189 c177 w189.S0 = true := by decide +kernel
theorem c189c : edgeC 64 (σpush 0) c189 c192 w189.S1 = true := by decide +kernel
theorem c192a : edgeC 64 σdoneL c192 c110 w192.S0 [(2, 0, 8)] = true := by decide +kernel
theorem c192b : edgeC 64 [(21, .bin .add .W64 (.var 21) (.lit 1)), (22, j22), (26, e19 j22)] c192 c177 w192.S0 [(2, 0, 8)] = true := by decide +kernel
theorem f186 : ∀ t < 8, findWrite 2 (0 + t) w186.S0.mem = some (.var 28, t) := by decide +kernel
theorem f192 : ∀ t < 8, findWrite 2 (0 + t) w192.S0.mem = some (.var 28, t) := by decide +kernel

theorem f110a : ∀ t < 8, findWrite 2 (0 + t) w110.S0.mem = some (.var 2, t) := by decide +kernel
theorem f110b : ∀ t < 8, findWrite 2 (8 + t) w110.S0.mem = some (.var 19, t) := by decide +kernel
theorem f110c : ∀ t < 8, findWrite 2 (16 + t) w110.S0.mem = some (.var 21, t) := by decide +kernel

end

end ProverX64V3Clmul.Whir.Open.Groups
