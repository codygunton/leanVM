module

public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort.Cuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Isa.FieldKClosure03

/-!
# `drift::sort`'s walks: the depth, the push and the merges

Every edge check is its own theorem, by the kernel on the walk's states.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Model.Sort.Drift
open ProverX64V3Clmul.Isa.FieldKClosure03

set_option Elab.async false

@[expose] public section

sym_walk wDp := run code (jumpTable code) cuts dp.i dp.S

sym_walk wPs := run code (jumpTable code) cuts ps.i ps.S

sym_walk wMh := run code (jumpTable code) cuts mh.i mh.S

sym_walk wMh2 := run code (jumpTable code) cuts mh2.i mh2.S

sym_walk wQl := run code (jumpTable code) cuts ql.i ql.S

sym_walk wQr := run code (jumpTable code) cuts qr.i qr.S

sym_walk wCp := run code (jumpTable code) cuts cp.i cp.S

sym_walk wMc := run code (jumpTable code) cuts mc.i mc.S

sym_walk wMd := run code (jumpTable code) cuts md.i md.S

sym_walk wMu := run code (jumpTable code) cuts mu.i mu.S

sym_walk wMf := run code (jumpTable code) cuts mf.i mf.S

theorem okDpPs : edgeOkF 18 σDp dp ps 2 wDp.S0 (writable dp) = true := by
  decide +kernel

theorem okDpMh : edgeOkF 18 σDp dp mh 2 wDp.S1 (writable dp) = true := by
  decide +kernel

theorem okPsHd : edgeOkF 18 σPsHd ps hd 2 wPs.S0 (writable ps) = true := by
  decide +kernel

theorem okPsMh : edgeOkF 18 σPsEnd ps mh 2 wPs.S1 (writable ps) = true := by
  decide +kernel

theorem okPsPs : edgeOkF 18 σPsEnd ps ps 2 wPs.S2 (writable ps) = true := by
  decide +kernel

theorem okMhPs : edgeOkF 18 [] mh ps 2 wMh.S0 (writable mh) = true := by
  decide +kernel

theorem okMhMh2 : edgeOkF 18 σMh2 mh mh2 2 wMh.S1 (writable mh) = true := by
  decide +kernel


end

end ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort
