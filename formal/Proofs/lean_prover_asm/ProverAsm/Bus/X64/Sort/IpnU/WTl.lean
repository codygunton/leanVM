module

public import ProverAsm.Bus.X64.Sort.IpnU.Elem
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Sort.IpnU.Elem

/-!
# `ipnsort<usize>`: the single elements' walk

A swap of two elements, then the next, or the return.
-/

namespace ProverAsm.Bus.X64.Sort.IpnU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Contract.Sort ProverAsm.Bus.X64.Sort.IpnKey
open ProverX64V3Clmul.Std.UsizeLt

set_option Elab.async false

@[expose] public section

sym_walk wTl := run code jumpTargets cuts tl.i tl.S

theorem okTlTl : edgeOk2 σ5 tl tl 1 wTl.S0 (swapLim 8 1) = true := by decide +kernel
theorem okTlRet : exitOk 0 tl.toCut wTl.S1 (.var 16) (swapLim 8 1) = true := by decide +kernel
theorem wwTl0 : writesWithin wTl.S0 (swapLim 8 1) = true := by decide +kernel
theorem wwTl1 : writesWithin wTl.S1 (swapLim 8 1) = true := by decide +kernel
theorem swTl0 : swapOk 8 1 wTl.S0.mem = true := by decide +kernel
theorem swTl1 : swapOk 8 1 wTl.S1.mem = true := by decide +kernel

end

end ProverAsm.Bus.X64.Sort.IpnU
