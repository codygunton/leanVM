module

public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort.Cuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Isa.FieldKClosure03

/-!
# `drift::sort`'s walks: the entry and the runs' creation

Every edge check is its own theorem, by the kernel on the walk's states.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Model.Sort.Drift
open ProverX64V3Clmul.Isa.FieldKClosure03

set_option Elab.async false

@[expose] public section

sym_walk wE := run code (jumpTable code) cuts entry.i entry.S

sym_walk wD64 := run code (jumpTable code) cuts 21 (afterDiv 21 22 wE.S0)

sym_walk wHd := run code (jumpTable code) cuts hd.i hd.S

sym_walk wSh := run code (jumpTable code) cuts sh.i sh.S

sym_walk wQ1r := run code (jumpTable code) cuts q1r.i q1r.S

sym_walk wF := run code (jumpTable code) cuts f.i f.S

sym_walk wA0 := run code (jumpTable code) cuts a0.i a0.S

sym_walk wD0 := run code (jumpTable code) cuts d0.i d0.S

sym_walk wRn := run code (jumpTable code) cuts rn.i rn.S

sym_walk wRv := run code (jumpTable code) cuts rv.i rv.S

/-- At either division (the walk's two leaves, one state): RAX `len + 2^62 - 1`, RDX zero, RSI
`len`. -/
theorem wE_div : wE.S0.reg .rax = some (.bin .sub .W64 (add64 (.var 4) (.lit 4611686018427387904)) (.lit 1)) ∧
    wE.S0.reg .rdx = some (.lit 0) ∧ wE.S0.reg .rsi = some (.var 4) := by
  decide +kernel

/-- `entry` does not mention the division's ghosts. -/
theorem entry_free : stFree (some 21) entry.S = true ∧ stFree (some 22) entry.S = true := by decide +kernel

theorem okD64Hd : edgeOkF 18 (σHd0 (mgBigOf (.var 4) fbE)) entry hd 2 wD64.S1 (writable entry) = true := by
  decide +kernel

theorem okD64Hd2 : edgeOkF 18 (σHd0 (mgSmallOf (.var 4))) entry hd 2 wD64.S3 (writable entry) = true := by
  decide +kernel

theorem okHdF : edgeOkF 18 σF hd f 2 wHd.S0 (writable hd) = true := by
  decide +kernel

theorem okHdDp : edgeOkF 18 σOne hd dp 2 wHd.S1 (writable hd) = true := by
  decide +kernel

theorem okHdSh : edgeOkF 18 σF hd sh 2 wHd.S2 (writable hd) = true := by
  decide +kernel

theorem okShDp : edgeOkF 18 σLazy sh dp 2 wSh.S0 (writable sh) = true := by
  decide +kernel

theorem okShQ : callOk2 σQ1 [] [] sh q1r 2 wSh.S1 (writable sh) [] [] = true := by
  decide +kernel

theorem okQ1rDp : edgeOkF 18 σQ1r q1r dp 2 wQ1r.S0 (writable q1r) = true := by
  decide +kernel

theorem okFDp : edgeOkF 18 σTwo f dp 2 wF.S0 (writable f) = true := by
  decide +kernel

theorem okFA0 : edgeOkF 18 σScan0 f a0 2 wF.S1 (writable f) = true := by
  decide +kernel

theorem okFD0 : edgeOkF 18 σScan0 f d0 2 wF.S1 (writable f) = true := by
  decide +kernel

theorem okFRv : edgeOkF 18 σRv2 f rv 2 wF.S2 (writable f) = true := by
  decide +kernel

theorem okA0Sh : edgeOkF 18 [] a0 sh 2 wA0.S0 (writable a0) = true := by
  decide +kernel

theorem okA0Rn : edgeOkF 18 [] a0 rn 2 wA0.S0 (writable a0) = true := by
  decide +kernel

theorem okA0A0 : edgeOkF 18 σScanN a0 a0 2 wA0.S1 (writable a0) = true := by
  decide +kernel

theorem okA0Sh2 : edgeOkF 18 [] a0 sh 2 wA0.S2 (writable a0) = true := by
  decide +kernel

theorem okA0Rn2 : edgeOkF 18 σRnEnd a0 rn 2 wA0.S2 (writable a0) = true := by
  decide +kernel

theorem okD0Sh : edgeOkF 18 [] d0 sh 2 wD0.S0 (writable d0) = true := by
  decide +kernel

theorem okD0Rn : edgeOkF 18 [] d0 rn 2 wD0.S0 (writable d0) = true := by
  decide +kernel

theorem okD0D0 : edgeOkF 18 σScanN d0 d0 2 wD0.S1 (writable d0) = true := by
  decide +kernel

theorem okD0Sh2 : edgeOkF 18 [] d0 sh 2 wD0.S2 (writable d0) = true := by
  decide +kernel

theorem okD0Rn2 : edgeOkF 18 σRnEnd d0 rn 2 wD0.S2 (writable d0) = true := by
  decide +kernel

theorem okRnDp : edgeOkF 18 σRnSorted rn dp 2 wRn.S0 (writable rn) = true := by
  decide +kernel

theorem okRnRv : edgeOkF 18 σRv rn rv 2 wRn.S2 (writable rn) = true := by
  decide +kernel

theorem okRvRv : edgeOkF 18 σRvN rv rv 2 wRv.S0 (writable rv) = true := by
  decide +kernel

theorem okRvDp : edgeOkF 18 σRnSorted rv dp 2 wRv.S1 (writable rv) = true := by
  decide +kernel


end

end ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort
