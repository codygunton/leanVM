module

public import ProverAsm.Runtime.OpenSite
public import ProverAsm.Heavy
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Rows
public meta import Elf.X64.Sym.State
public meta import ProverAsm.Runtime.OpenCheck
public meta import ProverAsm.Runtime.OpenView
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Rows
public meta import ProverAsm.Runtime.OpenSite

/-!
# The dispatches of `rows`: the windows from the opening to `drain`'s call, the certificates

`br1` is the job of `built_rows` for a codeword kept before its deep layers, `br2` for a codeword built again, and `run`
the job of `Rebuild::run`. Other threads run from the opening on. The atomic steps are the `lock incq` of the pool's
generation and the `xchgl` of a worker's parker word. `Open.check` accepts another step only when it reads and writes
what `QuietOpen` allows it. No site has a slot of its own in the window.
-/

namespace ProverX64V3Clmul.Ntt.RowsDisp

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Ntt.AdditiveNttF64Rows (code)

@[expose] public section

def br1Cert : Open.Cert := ⟨1444, 1552, [.rbp], [], [], [(".LAdditiveNttF64Rows_276", 1540),
  (".LAdditiveNttF64Rows_278", 1551), (".LAdditiveNttF64Rows_277", 1547),
  (".LAdditiveNttF64Rows_255", 1441), (".LAdditiveNttF64Rows_295", 1649)]⟩

/-- At the read of a worker's flag (1552). -/
def br1Head : Open.St := Open.cutOf br1Cert code 60 1432 (Open.openSt .r14 [] br1Cert)

/-- The callee-saved registers at `drain`'s call. -/
def br1Fin : Open.Vals := Open.finalsOf br1Cert code 60 [] br1Head

def br2Cert : Open.Cert := ⟨2078, 2212, [.rbp], [], [], [(".LAdditiveNttF64Rows_407", 2200),
  (".LAdditiveNttF64Rows_409", 2211), (".LAdditiveNttF64Rows_408", 2207),
  (".LAdditiveNttF64Rows_380", 2075), (".LAdditiveNttF64Rows_426", 2310)]⟩

/-- At the read of a worker's flag (2212). -/
def br2Head : Open.St := Open.cutOf br2Cert code 60 2066 (Open.openSt .r14 [] br2Cert)

/-- The callee-saved registers at `drain`'s call. -/
def br2Fin : Open.Vals := Open.finalsOf br2Cert code 60 [] br2Head

def runCert : Open.Cert := ⟨645, 819, [.r13], [], [], [(".LAdditiveNttF64Rows_133", 807),
  (".LAdditiveNttF64Rows_135", 818), (".LAdditiveNttF64Rows_134", 814),
  (".LAdditiveNttF64Rows_101", 643), (".LAdditiveNttF64Rows_157", 952)]⟩

/-- At the read of a worker's flag (819). -/
def runHead : Open.St := Open.cutOf runCert code 60 634 (Open.openSt .rbp [] runCert)

/-- The callee-saved registers at `drain`'s call. -/
def runFin : Open.Vals := Open.finalsOf runCert code 60 [] runHead

end

public section

theorem br1_check : Open.check br1Cert br1Fin code br1Head 60 1432 (Open.openSt .r14 [] br1Cert) = true := by
  heavy_decide

theorem br1_fixed : br1Fin.fixed br1Cert = true := by
  decide +kernel

/-- At `drain`'s call: the pool, and the register that is as at the opening. -/
theorem br1_regs : br1Fin.regs.lookup .r14 = some (.var 1) ∧
    br1Fin.regs.lookup .rbx = some (.var 21) := by
  decide +kernel

theorem br2_check : Open.check br2Cert br2Fin code br2Head 60 2066 (Open.openSt .r14 [] br2Cert) = true := by
  heavy_decide

theorem br2_fixed : br2Fin.fixed br2Cert = true := by
  decide +kernel

/-- At `drain`'s call: the pool, and the register that is as at the opening. -/
theorem br2_regs : br2Fin.regs.lookup .r14 = some (.var 1) ∧
    br2Fin.regs.lookup .rbx = some (.var 21) := by
  decide +kernel

theorem run_check : Open.check runCert runFin code runHead 60 634 (Open.openSt .rbp [] runCert) = true := by
  heavy_decide

theorem run_fixed : runFin.fixed runCert = true := by
  decide +kernel

/-- At `drain`'s call: the pool, and the register that is as at the opening. -/
theorem run_regs : runFin.regs.lookup .rbp = some (.var 1) ∧
    runFin.regs.lookup .r12 = some (.var 32) := by
  decide +kernel

end

end ProverX64V3Clmul.Ntt.RowsDisp
