module

public import ProverX64V3Clmul.Whir.LigeroOpen.EndCuts
import all ProverX64V3Clmul.Whir.LigeroOpen.EndCuts
public import ProverX64V3Clmul.Whir.Open.HeapWalk.Calls
import ProverAsm.Heavy

/-!
# `LigeroWitness::open`, the join, the frees and the return: the edges' checks
-/

namespace ProverX64V3Clmul.Whir.LigeroOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk

set_option Elab.async false

@[expose] public section

/-- The tokens' end. -/
def teS : Sym := .bin .add .W64 (.var 40) (.bin .mul .W64 (.bin .add .W64 (.var 42) (.bin .mul .W64 (.var 42) (.lit 2))) (.lit 8))

theorem e960 : callC 656 [] [] c960 c975 w960.S0 [] [(0, 360, 384), (0, 384, 480)] m960 = true := by decide +kernel
theorem r960 : w960.S0.reg .rsp = some (.ptr 0 0) ∧ w960.S0.reg .rdi = some (.ptr 0 360) ∧ w960.S0.reg .rsi = some (.ptr 0 384) := by decide +kernel
theorem k960 : ∀ t < 8, findWrite 0 (384 + t) w960.S0.mem = some (.var 40, t) ∧ findWrite 0 (392 + t) w960.S0.mem = some (.var 40, t) ∧ findWrite 0 (400 + t) w960.S0.mem = some (.var 41, t) ∧
    findWrite 0 (408 + t) w960.S0.mem = some (teS, t) ∧ findWrite 0 (416 + t) w960.S0.mem = some (.lit 0, t) ∧ findWrite 0 (448 + t) w960.S0.mem = some (.lit 0, t) := by decide +kernel
theorem e975 : callC 656 [] [] c975 c979 w975.S1 [] [] = true := by decide +kernel
theorem r975 : w975.S1.reg .rsp = some (.ptr 0 0) ∧ w975.S1.reg .rdi = some (.var 38) := by decide +kernel
theorem e979o : edgeC 656 [] c979 c984 w979.S0 = true := by decide +kernel
theorem e979 : callC 656 [] [] c979 c984 w979.S1 [] [] = true := by decide +kernel
theorem r979 : w979.S1.reg .rsp = some (.ptr 0 0) ∧ w979.S1.reg .rdi = some (.var 36) := by decide +kernel
theorem e984 : callC 656 [] [] c984 c989 w984.S1 [] [] = true := by decide +kernel
theorem r984 : w984.S1.reg .rsp = some (.ptr 0 0) ∧ w984.S1.reg .rdi = some (.var 34) := by decide +kernel
theorem e989 : edgeC 656 [] c989 c990 w989.S0 = true := by decide +kernel
theorem e990 : edgeC 656 [] c990 c999 w990.S0 [(4, 0, 48)] = true := by decide +kernel
theorem k990 : ∀ t < 8, findWrite 4 (0 + t) w990.S0.mem = some (.var 30, t) ∧ findWrite 4 (8 + t) w990.S0.mem = some (.var 32, t) ∧ findWrite 4 (16 + t) w990.S0.mem = some (.var 45, t) ∧
    findWrite 4 (24 + t) w990.S0.mem = some (.var 51, t) ∧ findWrite 4 (32 + t) w990.S0.mem = some (.var 52, t) ∧ findWrite 4 (40 + t) w990.S0.mem = some (.var 53, t) := by decide +kernel
theorem e999 : callC 656 [] [] c999 c1003 w999.S1 [] [] = true := by decide +kernel
theorem r999 : w999.S1.reg .rsp = some (.ptr 0 0) ∧ w999.S1.reg .rdi = some (.var 25) := by decide +kernel
theorem e1003 : callC 656 [] [] c1003 c1008 w1003.S1 [] [] = true := by decide +kernel
theorem r1003 : w1003.S1.reg .rsp = some (.ptr 0 0) ∧ w1003.S1.reg .rdi = some (.var 22) := by decide +kernel
theorem x1008 : exitOk 656 c1008.toCut w1008.S0 (.var 16) [(0, 0, 656)] = true := by decide +kernel

end

end ProverX64V3Clmul.Whir.LigeroOpen
