module

public import ProverX64V3Clmul.Whir.LigeroOpen.TokCuts
import all ProverX64V3Clmul.Whir.LigeroOpen.TokCuts
public import ProverX64V3Clmul.Whir.LigeroOpen.Edges
public import ProverX64V3Clmul.Whir.LigeroOpen.Once
public import ProverX64V3Clmul.Whir.Open.HeapWalk.Calls
import ProverAsm.Heavy

/-!
# `LigeroWitness::open`: the edges' checks of the rows' tokens
-/

namespace ProverX64V3Clmul.Whir.LigeroOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk

set_option Elab.async false

@[expose] public section

/-- The bytes of the sorted queries, as the code computes them, and the list's. -/
def b8S : Sym := .bin .sub .W64 (.bin .add .W64 (.var 38) (.bin .mul .W64 (.var 39) (.lit 8))) (.var 38)
def b24S : Sym := .bin .add .W64 b8S (.bin .mul .W64 b8S (.lit 2))
/-- The place of query `i`. -/
def qpS (i : Sym) : Sym := .bin .add .W64 (.var 38) (.bin .mul .W64 i (.lit 8))

def s385 : List (Nat × Sym) := [(52, .bin .shr .W64 b8S (.lit 3))]
def s405 : List (Nat × Sym) := [(41, .var 52), (51, .lit 0), (55, qpS (.lit 0))]
def s455 : List (Nat × Sym) := [(55, psS (.lit 0)), (56, .load 4 0 8), (58, .lit 0)]
def s455s : List (Nat × Sym) := [(55, psS (.bin .add .W64 (hfS (.var 24)) (.lit 0))), (56, .load 4 0 8), (57, .var 24), (58, .lit 0)]
def s494 : List (Nat × Sym) := [(60, rwS)]
def s515 : List (Nat × Sym) := [(61, .bin .add .W64 (.var 40) (.bin .mul .W64 (.bin .add .W64 (.var 51) (.bin .mul .W64 (.var 51) (.lit 2))) (.lit 8)))]
def s447 : List (Nat × Sym) := [(51, .bin .add .W64 (.var 51) (.lit 1)), (55, qpS (.bin .add .W64 (.var 51) (.lit 1)))]
def s447e : List (Nat × Sym) := [(42, .var 41)]

theorem e385 : callC 656 s385 [(.rax, 40)] c385 c405 w385.S1 [] [] = true := by decide +kernel
theorem r385 : w385.S1.reg .rsp = some (.ptr 0 0) ∧ w385.S1.reg .rdi = some b24S := by decide +kernel
theorem e405r : edgeC 656 [] c405 c1304 w405.S0 = true := by decide +kernel
theorem r1304 : w1304.S0.reg .rdi = some (.lit 8) := by decide +kernel
theorem e405 : edgeC 656 s405 c405 c455 w405.S2 = true := by decide +kernel
theorem e455 : edgeC 656 s455 c455 c477 w455.S0 = true := by decide +kernel
theorem e455s : edgeC 656 s455s c455 c464 w455.S2 = true := by decide +kernel
theorem e464 : edgeC 656 s116 c464 c464 w464.S0 = true := by decide +kernel
theorem e464e : edgeC 656 s116e c464 c477 w464.S0 = true := by decide +kernel
theorem e477 : callC 656 [] [(.rax, 59)] c477 c494 w477.S3 [] [] = true := by decide +kernel
theorem r477 : w477.S3.reg .rsp = some (.ptr 0 0) ∧ w477.S3.reg .rdi = some (.lit 384) := by decide +kernel
theorem e494 : edgeC 656 s494 c494 c515 w494.S0 = true := by decide +kernel
theorem e494r : edgeC 656 [] c494 c1254 w494.S0 = true := by decide +kernel
theorem r1254 : w1254.S0.reg .rdi = some (.lit 1) := by decide +kernel
theorem e515 : edgeC 656 s515 c515 c447 w515.S0 [(5, 0, 384)] = true := by decide +kernel
theorem m515 : ∀ j < 48, ∀ t < 8, findWrite 5 (8 * j + t) w515.S0.mem = some (.load 4 (8 * j) 8, t) := by decide +kernel
theorem e447 : edgeC 656 s447 c447 c455 w447.S1 [(4, 0, 24)] = true := by decide +kernel
theorem e447e : edgeC 656 s447e c447 c643b w447.S0 [(4, 0, 24)] = true := by decide +kernel
theorem m447 : ∀ t < 8, findWrite 4 (0 + t) w447.S0.mem = some (.lit 384, t) ∧ findWrite 4 (8 + t) w447.S0.mem = some (.var 59, t) ∧ findWrite 4 (16 + t) w447.S0.mem = some (.lit 384, t) := by decide +kernel
theorem m447' : ∀ t < 8, findWrite 4 (0 + t) w447.S1.mem = some (.lit 384, t) ∧ findWrite 4 (8 + t) w447.S1.mem = some (.var 59, t) ∧ findWrite 4 (16 + t) w447.S1.mem = some (.lit 384, t) := by decide +kernel

/-- The words of the witness that `c643` knows. -/
def W643 : List Write := [⟨4, 128, 8, .var 46⟩, ⟨4, 136, 8, .var 47⟩]

theorem w643 : c643.words.all (fun w ↦ W643.contains w || wOk [46, 47] c643b w) = true := by decide +kernel

end

end ProverX64V3Clmul.Whir.LigeroOpen
