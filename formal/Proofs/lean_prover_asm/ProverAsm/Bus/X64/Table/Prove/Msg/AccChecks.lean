module

public import ProverAsm.Bus.X64.Table.Prove.Msg.AccWalks
import all ProverAsm.Bus.X64.Table.Prove.Msg.AccWalks

/-!
# The sum of the workers' slots: what the leaves of its walks have
-/

namespace ProverAsm.Bus.X64.Table.Prove.Msg

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.KeccakGkr.RowsSums

public section

theorem clear_ok : accTerms clearT wClearX.S1 [] (fun _ ↦ []) = true := by decide +kernel

/-- An empty slot leaves the sums. -/
theorem none_ok : accTerms sumT wSumX.S0 sumE (fun j ↦ names [j]) = true := by decide +kernel

/-- At the call of `free` the sums are in the frame. -/
theorem saved_ok : memTerms sumT wSumX.S2 sumE (locM ++ locS) (fun j ↦ names [j]) = true := by decide +kernel

/-- So are the slot's words. -/
theorem slot_ok : memTerms sumT wSumX.S2 sumE locN (fun j ↦ names [144 + j]) = true := by decide +kernel

/-- After `free` the slot's words are added. -/
theorem freed_ok : accTerms freedT wFreedX.S0 freedE (fun j ↦ names [j, 144 + j]) = true := by decide +kernel

end

end ProverAsm.Bus.X64.Table.Prove.Msg
