module

public import ProverX64V3Clmul.Whir.LigeroOpen.Checks
import all ProverX64V3Clmul.Whir.LigeroOpen.Checks
public import ProverX64V3Clmul.Whir.Open.HeapWalk.Calls
import ProverAsm.Heavy

/-!
# `LigeroWitness::open`: the edges' checks of the opened rows
-/

namespace ProverX64V3Clmul.Whir.LigeroOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk

set_option Elab.async false

@[expose] public section

/-- The result's bytes. -/
def szS : Sym := .bin .add .W64 (.bin .mul .W64 (.bin .mul .W64 (.lit 16) (.var 2)) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.bin .mul .W64 (.lit 16) (.var 2)) (.lit 8)) (.lit 2))
/-- The place of the next scalar. -/
def nxS : Sym := .bin .add .W64 (.var 32) (.bin .mul .W64 (.bin .add .W64 (.var 51) (.bin .mul .W64 (.var 51) (.lit 2))) (.lit 8))
/-- The place of a position. -/
def psS (i : Sym) : Sym := .bin .add .W64 (.var 22) (.bin .mul .W64 i (.lit 8))
/-- A step of the search: what is left of it, and where it starts. -/
def hfS (z : Sym) : Sym := .bin .shr .W64 z (.lit 1)
def lfS : Sym := .bin .sub .W64 (.var 57) (hfS (.var 57))
def bsS : Sym := .ite (.and (.not (.cmp .ult .W64 (.load 4 0 8) (.var 56))) (.not (.cmp .eq .W64 (.load 4 0 8) (.var 56)))) (.var 58) (.bin .add .W64 (hfS (.var 57)) (.var 58))
def rwS : Sym := .bin .add .W64 (.var 25) (.bin .mul .W64 (.bin .mul .W64 (.var 58) (.lit 48)) (.lit 8))

def s27 : List (Nat × Sym) := [(30, .bin .mul .W64 (.lit 16) (.var 2)), (50, szS)]
def s48 : List (Nat × Sym) := [(33, .lit 384), (34, .bin .add .W64 (.var 25) (.lit 384)), (35, .bin .add .W64 (.var 3) (.bin .mul .W64 (.var 2) (.lit 8))), (51, .lit 0), (52, .var 3), (53, .lit 0), (54, .reg .rdi)]
def s97m : List (Nat × Sym) := [(55, nxS)]
def s97q : List (Nat × Sym) := [(52, .bin .add .W64 (.lit 8) (.var 52)), (53, .var 25), (54, .var 34), (55, nxS)]
def s97s : List (Nat × Sym) := [(55, psS (.bin .add .W64 (hfS (.var 24)) (.lit 0))), (56, .load 4 0 8), (57, .var 24), (58, .lit 0)]
def s116 : List (Nat × Sym) := [(55, psS (.bin .add .W64 (hfS lfS) bsS)), (57, lfS), (58, bsS)]
def s116e : List (Nat × Sym) := [(55, psS bsS), (58, bsS)]
def s125 : List (Nat × Sym) := [(52, .bin .add .W64 (.lit 8) (.var 52)), (53, rwS), (54, .bin .add .W64 rwS (.var 33)), (55, nxS)]
def s159 : List (Nat × Sym) := [(51, .bin .add .W64 (.var 51) (.lit 1)), (53, .bin .add .W64 (.lit 24) (.var 53))]

theorem e27 : callC 656 s27 [(.rax, 32)] c27 c48 w27.S1 [] [] = true := by decide +kernel
theorem r27 : w27.S1.reg .rsp = some (.ptr 0 0) ∧ w27.S1.reg .rdi = some szS := by decide +kernel
theorem r48 : w48.S0.reg .rdi = some (.lit 8) := by decide +kernel
theorem e48 : edgeC 656 s48 c48 c97q w48.S1 = true := by decide +kernel
theorem e97m : edgeC 656 s97m c97m c159 w97m.S3 = true := by decide +kernel
theorem e97e : edgeC 656 [] c97m c184 w97m.S0 = true := by decide +kernel
theorem e97f : edgeC 656 [] c97m c184 w97m.S2 = true := by decide +kernel
theorem e97q : edgeC 656 s97q c97q c159 w97q.S2 = true := by decide +kernel
theorem e97s : edgeC 656 s97s c97q c116 w97q.S5 = true := by decide +kernel
theorem e116 : edgeC 656 s116 c116 c116 w116.S0 = true := by decide +kernel
theorem e116e : edgeC 656 s116e c116 c125 w116.S0 = true := by decide +kernel
theorem e125 : edgeC 656 s125 c125 c159 w125.S3 = true := by decide +kernel
theorem e159m : edgeC 656 s159 c159 c97m w159.S0 [(5, 0, 24)] = true := by decide +kernel
theorem e159q : edgeC 656 s159 c159 c97q w159.S0 [(5, 0, 24)] = true := by decide +kernel
theorem m159 : ∀ t < 8, findWrite 5 (0 + t) w159.S0.mem = some (.load 4 0 8, t) ∧ findWrite 5 (8 + t) w159.S0.mem = some (.load 4 8 8, t) ∧ findWrite 5 (16 + t) w159.S0.mem = some (.load 4 16 8, t) := by decide +kernel

end

end ProverX64V3Clmul.Whir.LigeroOpen
