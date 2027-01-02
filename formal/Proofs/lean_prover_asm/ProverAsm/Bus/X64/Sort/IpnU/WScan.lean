module

public import ProverAsm.Bus.X64.Sort.IpnU.Elem
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Sort.IpnU.Elem

/-!
# `ipnsort<usize>`: the scan's walks

The entry, `c0` and the scan's cuts, every edge checked by the kernel (`scanCode`).
-/

namespace ProverAsm.Bus.X64.Sort.IpnU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Contract.Sort ProverAsm.Bus.X64.Sort.IpnKey
open ProverX64V3Clmul.Std.UsizeLt

set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code jumpTargets cuts (entry shape).i (entry shape).S

sym_walk wC0 := run code jumpTargets cuts (c0 shape 8).i (c0 shape 8).S

sym_walk wDn := run code jumpTargets cuts (dn shape).i (dn shape).S

sym_walk wUp := run code jumpTargets cuts (up shape).i (up shape).S

/-- **The scan's code**, its walks checked by the kernel. -/
def scanCode : ScanCode elem where
  code := code
  jt := jumpTargets
  cuts := cuts
  ql := quicksortUsizeLabel
  wE := ⟨_, wEntry, by decide +kernel, by decide +kernel⟩
  wC0 := ⟨_, wC0, by decide +kernel, by decide +kernel, by decide +kernel⟩
  wScan
    | true => ⟨_, _, _, wDn, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel⟩
    | false => ⟨_, _, _, wUp, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel⟩

end

end ProverAsm.Bus.X64.Sort.IpnU
