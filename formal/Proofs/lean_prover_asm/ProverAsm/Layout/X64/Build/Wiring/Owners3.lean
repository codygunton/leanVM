module

public import ProverAsm.Layout.X64.Build.Wiring.Turns
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.X64.Build.Wiring.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
import ProverAsm.Heavy

/-!
# The bus's wiring in `cpu::prove_execution`: the count side's owner list

A turn's walk for each source below 8, and the loop.
-/

namespace ProverAsm.Layout.X64.Wiring

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

sym_walk t3v0 := run code jt cuts l3.i (srcC l3 0).S
sym_walk t3v1 := run code jt cuts l3.i (srcC l3 1).S
sym_walk t3v2 := run code jt cuts l3.i (srcC l3 2).S
sym_walk t3v3 := run code jt cuts l3.i (srcC l3 3).S
sym_walk t3v4 := run code jt cuts l3.i (srcC l3 4).S
sym_walk t3v5 := run code jt cuts l3.i (srcC l3 5).S
sym_walk t3v6 := run code jt cuts l3.i (srcC l3 6).S
sym_walk t3v7 := run code jt cuts l3.i (srcC l3 7).S

theorem turns3 : ∀ v < 8, TurnOk l3 k13 nCount dead2 v
  | 0, _ => ⟨_, _, _, t3v0, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  | 1, _ => ⟨_, _, _, t3v1, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  | 2, _ => ⟨_, _, _, t3v2, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  | 3, _ => ⟨_, _, _, t3v3, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  | 4, _ => ⟨_, _, _, t3v4, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  | 5, _ => ⟨_, _, _, t3v5, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  | 6, _ => ⟨_, _, _, t3v6, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  | 7, _ => ⟨_, _, _, t3v7, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  | _ + 8, h => absurd h (by omega)

end

end ProverAsm.Layout.X64.Wiring
