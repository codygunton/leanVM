module

public import ProverX64V3Clmul.Whir.Open.GrowVecs.Checks
import all ProverX64V3Clmul.Whir.Open.GrowVecs.Checks
public import ProverX64V3Clmul.Whir.Open.HeapWalk.Calls
import ProverAsm.Heavy

/-!
# `RawVec<Vec<u8>>::grow_one`: the edges' checks
-/

namespace ProverX64V3Clmul.Whir.Open.GrowVecs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk

set_option Elab.async false

@[expose] public section

/-- Twice the capacity, and the new capacity. -/
def dS : Sym := .bin .add .W64 (.load 1 0 8) (.load 1 0 8)
def nS : Sym := .ite (.not (.cmp .ult .W64 dS (.lit 5))) dS (.lit 4)

theorem e0 : callC 64 [(19, nS)] [] c0 cR w0.S0 [] [(0, 16, 40)] [(0, 16, 20), (0, 24, 21)] = true := by decide +kernel
theorem r0a : w0.S0.reg .rsp = some (.ptr 0 0) := by decide +kernel
theorem r0b : w0.S0.reg .rdi = some (.ptr 0 16) := by decide +kernel
theorem r0c : w0.S0.reg .rsi = some (.load 1 0 8) := by decide +kernel
theorem r0d : w0.S0.reg .rdx = some (.load 1 8 8) := by decide +kernel
theorem r0e : w0.S0.reg .rcx = some nS := by decide +kernel
theorem r0f : w0.S0.reg .r8 = some (.lit 8) := by decide +kernel
theorem r0g : w0.S0.reg .r9 = some (.lit 24) := by decide +kernel
theorem rR : wR.S0.reg .rdi = some (.var 21) := by decide +kernel
theorem eR : exitOk 64 cR.toCut wR.S1 (.var 16) [(0, 0, 64), (1, 0, 16)] = true := by decide +kernel
theorem fRa : ∀ t < 8, findWrite 1 (0 + t) wR.S1.mem = some (.var 19, t) := by decide +kernel
theorem fRb : ∀ t < 8, findWrite 1 (8 + t) wR.S1.mem = some (.var 21, t) := by decide +kernel

end

end ProverX64V3Clmul.Whir.Open.GrowVecs
