module

public import ProverAsm.Bus.X64.Sort.IpnU.Elem
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Sort.IpnU.Elem

/-!
# `ipnsort<usize>`: `fin`'s walk

The return, or the reverse's first block.
-/

namespace ProverAsm.Bus.X64.Sort.IpnU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Contract.Sort ProverAsm.Bus.X64.Sort.IpnKey
open ProverX64V3Clmul.Std.UsizeLt

set_option Elab.async false

@[expose] public section

sym_walk wFin := run code jumpTargets cuts (fin shape).i (fin shape).S

theorem okFinRet : exitOk elem.H.F (fin elem.H).toCut wFin.S0 (.var 16) [] = true := by decide +kernel
theorem okFinRv : edgeOk2 σ2 (fin elem.H) rv 1 wFin.S1 [] = true := by decide +kernel
theorem wwFin0 : writesWithin wFin.S0 [] = true := by decide +kernel
theorem wwFin1 : writesWithin wFin.S1 [] = true := by decide +kernel

end

end ProverAsm.Bus.X64.Sort.IpnU
