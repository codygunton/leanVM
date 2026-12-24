module

public import ProverX64V3Clmul.Shim.ProgramNew.GPow.Cuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.LinSpec
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Shim.ProgramNew.GPow.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Isa.ProgramGPow

/-!
# `g_pow`'s walks and their edges' checks

The walk from each cut (`wE`, `wI`, `wL`, `wC`, `wL3`; `lo b` and `l3 b` walk as `lo true` and
`l3 true`, their states alike) and, by `decide +kernel` in this module, the checks of each leaf's
edge under the ghosts it gives:

- from the entry: `e` (`eE`, EDI's low 32 bits) to the initializer's call; its halves (`loE`, `hiE`)
  and the tables' buffers (`TABLES + 8`, `TABLES + 32`) to `lo true`; `e` and the first buffer to
  `l3 true`;
- from `ini`: the same over ghost `20` (`eI`, `loI`, `hiI`) to `lo false` and `l3 false`;
- from `lo b`: `clmul`'s words to `cl`;
- from `cl` and `l3 b`: the return, RAX the reduction of `clmul`'s words (`retC_check`) or the
  first buffer's word (`retL3`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.GPow

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Isa.ProgramGPow

set_option Elab.async false

@[expose] public section

sym_walk wE := run code (jumpTable code) cuts entry.i entry.S
sym_walk wI := run code (jumpTable code) cuts ini.i ini.S
sym_walk wL := run code (jumpTable code) cuts (lo true).i (lo true).S
sym_walk wC := run code (jumpTable code) cuts cl.i cl.S
sym_walk wL3 := run code (jumpTable code) cuts (l3 true).i (l3 true).S

theorem lo_i (b : Bool) : (lo b).i = (lo true).i := by cases b <;> rfl
theorem lo_S (b : Bool) : (lo b).S = (lo true).S := by cases b <;> rfl
theorem l3_i (b : Bool) : (l3 b).i = (l3 true).i := by cases b <;> rfl
theorem l3_S (b : Bool) : (l3 b).S = (l3 true).S := by cases b <;> rfl

/-! ## The ghosts the edges give -/

/-- `e`, EDI's low 32 bits at the entry. -/
def eE : Sym := .un .trunc .W32 (.var Reg64.rdi.idx)

/-- `e`'s low half at the entry (`movzwl %di, %edi`). -/
def loE : Sym := .un (.zext .W16) .W32 (.var Reg64.rdi.idx)

/-- `e`, past the initializer (`movl %ebx, %edi`). -/
def eI : Sym := .un .trunc .W32 (.var 20)

/-- `e`'s low half past the initializer. -/
def loI : Sym := .un (.zext .W16) .W32 eI

/-- `e`'s high half (`shrl $16`). -/
def hiOf (x : Sym) : Sym := .bin .shr .W32 x (.lit 16)

/-- To `ini`: `e`. -/
def σIni : List (Nat × Sym) := [(20, eE)]

/-- To `lo b`: `e`'s halves, the tables' buffers. -/
def σLo (x y : Sym) : List (Nat × Sym) := [(21, x), (22, y), (23, .load 1 8 8), (24, .load 1 32 8)]

/-- To `l3 b`: `e`, the first table's buffer. -/
def σL3 (x : Sym) : List (Nat × Sym) := [(21, x), (23, .load 1 8 8)]

/-- The writes of a leaf: the frame, below the return address. -/
def limF : List (Nat × Nat × Nat) := [(0, 0, fsz)]

/-- `clmul`'s results. -/
def resC : List (Reg64 × Nat) := [(.rax, 25), (.rdx, 26)]

/-! ## The edges -/

theorem ini_ok : callOk2 σIni [] [] entry ini 2 wE.S0 limF [(1, 0, 56)] [] = true := by decide +kernel

theorem ini_cov : ((entry.dirty ++ limF ++ [(1, 0, 56)]).all (covered σIni (exOf [] []) entry ini)) = true := by
  decide +kernel

theorem eLo_ok : edgeOk2 (σLo loE (hiOf eE)) entry (lo true) 2 wE.S3 limF = true := by decide +kernel

theorem eLo_cov : ((entry.dirty ++ limF).all (covered (σLo loE (hiOf eE)) [] entry (lo true))) = true := by
  decide +kernel

theorem eL3_ok : edgeOk2 (σL3 eE) entry (l3 true) 2 wE.S1 limF = true := by decide +kernel

theorem eL3_cov : ((entry.dirty ++ limF).all (covered (σL3 eE) [] entry (l3 true))) = true := by
  decide +kernel

theorem iLo_ok : edgeOk2 (σLo loI (hiOf eI)) ini (lo false) 2 wI.S1 limF = true := by decide +kernel

theorem iLo_cov : ((ini.dirty ++ limF).all (covered (σLo loI (hiOf eI)) [] ini (lo false))) = true := by
  decide +kernel

theorem iL3_ok : edgeOk2 (σL3 eI) ini (l3 false) 2 wI.S2 limF = true := by decide +kernel

theorem iL3_cov : ((ini.dirty ++ limF).all (covered (σL3 eI) [] ini (l3 false))) = true := by
  decide +kernel

theorem cl_ok (b : Bool) : callOk2 [] resC [] (lo b) cl 2 wL.S0 limF [] [] = true := by
  cases b <;> decide +kernel

theorem cl_cov (b : Bool) : (((lo b).dirty ++ limF ++ []).all (covered [] (exOf resC []) (lo b) cl)) = true := by
  cases b <;> decide +kernel

/-! ## The calls' arguments and the returns -/

theorem wE0_rsp : wE.S0.reg .rsp = some (.ptr 0 0) := by decide +kernel
theorem wL0_rsp : wL.S0.reg .rsp = some (.ptr 0 0) := by decide +kernel
theorem wL0_rdi : wL.S0.reg .rdi = some (.loadx 2 0 (.bin .mul .W64 (.var 21) (.lit 8)) 8) := by
  decide +kernel
theorem wL0_rsi : wL.S0.reg .rsi = some (.loadx 3 0 (.bin .mul .W64 (.var 22) (.lit 8)) 8) := by
  decide +kernel

theorem exitC_ok : exitOk fsz cl.toCut wC.S0 (.var 16) [] = true := by decide +kernel

theorem exitL3_ok (b : Bool) : exitOk fsz (l3 b).toCut wL3.S0 (.var 16) [] = true := by
  cases b <;> decide +kernel

/-- RAX at `cl`'s return. -/
def retC : Sym := (wC.S0.reg .rax).getD (.lit 0)

theorem wC0_rax : wC.S0.reg .rax = some retC := by decide +kernel

/-- **The reduction**: RAX is `clmul`'s words reduced. -/
theorem retC_check : Lin.check 64 retC (Lin.reduceShortS (.var 25) (.var 26)) = true := by decide +kernel

theorem wL30_rax : wL3.S0.reg .rax = some (.loadx 2 0 (.bin .mul .W64 (.var 21) (.lit 8)) 8) := by
  decide +kernel

end

end ProverX64V3Clmul.Shim.ProgramNew.GPow
