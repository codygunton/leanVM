module

public import ProverAsm.Bus.X64.Sort.IpnU.Elem
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Sort.IpnU.Elem

/-!
# `ipnsort<usize>`: the blocks' walk

A block's swap of `8` elements with `8`, then the next block, the return, or the single elements.
-/

namespace ProverAsm.Bus.X64.Sort.IpnU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Contract.Sort ProverAsm.Bus.X64.Sort.IpnKey
open ProverX64V3Clmul.Std.UsizeLt

set_option Elab.async false

@[expose] public section

sym_walk_shared wRv := run code jumpTargets cuts rv.i rv.S

theorem okRvRv : edgeOk2 σ3 rv rv 1 wRv.S0 (swapLim 8 8) = true := by decide +kernel
theorem okRvRet : exitOk 0 rv.toCut wRv.S1 (.var 16) (swapLim 8 8) = true := by decide +kernel
theorem okRvTl : edgeOk2 σ4 rv tl 1 wRv.S2 (swapLim 8 8) = true := by decide +kernel
theorem wwRv0 : writesWithin wRv.S0 (swapLim 8 8) = true := by decide +kernel
theorem wwRv1 : writesWithin wRv.S1 (swapLim 8 8) = true := by decide +kernel
theorem wwRv2 : writesWithin wRv.S2 (swapLim 8 8) = true := by decide +kernel
theorem swRv0 : swapOk 8 8 wRv.S0.mem = true := by decide +kernel
theorem swRv1 : swapOk 8 8 wRv.S1.mem = true := by decide +kernel
theorem swRv2 : swapOk 8 8 wRv.S2.mem = true := by decide +kernel

end

end ProverAsm.Bus.X64.Sort.IpnU
