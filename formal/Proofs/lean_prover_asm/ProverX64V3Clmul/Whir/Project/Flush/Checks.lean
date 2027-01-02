module

public import ProverX64V3Clmul.Whir.Project.Flush.Cuts
public import ProverX64V3Clmul.Whir.Project.Mem
public import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Whir.Project.Flush.Cuts
public meta import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy

/-!
# `basis::flush`: the code between the cuts

The walks, and what the kernel checks of them. All 64 products are in one walk: each of the 192 words that it writes is the reduced product's, up to the order of XORs (`sums_ok`).
-/

namespace ProverX64V3Clmul.Whir.Project.Flush

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Project ProverX64V3Clmul.Whir.Project.Walk ProverX64V3Clmul.Whir.BasisFlush

set_option Elab.async false

@[expose] public section

sym_walk w0 := run code (jumpTable code) [] c0.i c0.S
sym_walk_shared w46 := run code (jumpTable code) [] c46.i c46.S

/-- Limb `l` of element `i` of the copied fold, and of the mass. -/
def fS (i l : Nat) : Sym := .load 0 (320 + (24 * i + 8 * l)) 8
def mS (l : Nat) : Sym := .load 4 (8 * l) 8

theorem e46 : callC 1904 [] [] c0 c46 w0.S1 [(3, 0, 8)] [(0, 320, 1856)] = true := by decide +kernel
theorem r46 : w0.S1.reg .rsp = some (.ptr 0 0) ∧ w0.S1.reg .rdi = some (.ptr 0 320) ∧ w0.S1.reg .rsi = some (.ptr 3 8) ∧ w0.S1.reg .rdx = some (.lit 1536) := by
  decide +kernel
theorem ww46 : writesWithin w0.S1 [(0, 0, 1904), (3, 0, 8)] = true := by decide +kernel
theorem x0 : exitOk 1904 c0.toCut w0.S0 (.var 16) [(0, 0, 1904), (3, 0, 8), (4, 0, 24)] = true := by decide +kernel
theorem x46 : exitOk 1904 c46.toCut w46.S0 (.var 16) [(0, 0, 1904), (4, 0, 24), (5, 0, 1536)] = true := by decide +kernel

theorem al0 : wal w0.S0 3 = true ∧ wal w0.S0 4 = true ∧ wal w0.S1 3 = true := by decide +kernel
theorem al46 : wal w46.S0 4 = true ∧ wal w46.S0 5 = true := by decide +kernel
theorem ok0 : wok w0.S0 3 0 = true ∧ wok w0.S1 3 0 = true ∧ ∀ l < 3, wok w0.S0 4 (8 * l) = true ∧ wok w46.S0 4 (8 * l) = true := by decide +kernel
theorem ok46 : ∀ i < 64, ∀ l < 3, wok w46.S0 5 (24 * i + 8 * l) = true := by decide +kernel
theorem z0 : wat w0.S0 3 0 = .lit 0 ∧ wat w0.S1 3 0 = .lit 0 ∧ ∀ l < 3, wat w0.S0 4 (8 * l) = .lit 0 ∧ wat w46.S0 4 (8 * l) = .lit 0 := by decide +kernel

/-- **The sums that the code stores**: the old sum plus the fold's element times the mass. -/
theorem sums_ok : ∀ i < 64, ∀ l < 3, acS 6 (nrm 60 (wat w46.S0 5 (24 * i + 8 * l))) (redS l (fS i) mS (.load 5 (24 * i + 8 * l) 8)) = true := by decide +kernel

end

end ProverX64V3Clmul.Whir.Project.Flush
