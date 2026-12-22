module

public import ProverAsm.Bus.X64.LayoutTables.DropForm.Cuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Rt
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.DropForm.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFormForm

namespace ProverAsm.Bus.X64.LayoutTables.DropForm

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutFormForm

set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S
sym_walk wNz := run code (jumpTable code) cuts nz.i nz.S
sym_walk wTop := run code (jumpTable code) cuts top.i top.S
sym_walk wBack := run code (jumpTable code) cuts back.i back.S
sym_walk wKs := run code (jumpTable code) cuts ks.i ks.S
sym_walk wFr := run code (jumpTable code) cuts fr.i fr.S

/-- The key's base ghost. -/
def σKs : List (Nat × Sym) := [(23, capAt)]

/-- `dying_next`'s results: the result's node, height and index. -/
def resDn : List (Nat × Nat × Nat) := [(0, 80, 20), (0, 88, 21), (0, 96, 22)]

theorem e_entry_top : edgeOk2 [] entry top 2 wEntry.S0 [(0, 0, 128)] = true := by decide +kernel
theorem e_entry_nz : edgeOk2 [] entry nz 2 wEntry.S1 [(0, 0, 128)] = true := by decide +kernel
theorem e_nz_top : edgeOk2 [] nz top 2 wNz.S0 [(0, 0, 128)] = true := by decide +kernel
theorem e_ks_top : edgeOk2 [] ks top 2 wKs.S0 [] = true := by decide +kernel
theorem e_fr_top : edgeOk2 [] fr top 2 wFr.S0 [] = true := by decide +kernel
theorem e_back_ks : edgeOk2 σKs back ks 2 wBack.S1 [] = true := by decide +kernel
theorem e_top_back : callOk2 [] [] resDn top back 2 wTop.S0 [(0, 0, 8)] [(0, 8, 104)] [] = true := by
  decide +kernel
theorem e_ks_fr : callOk2 [] [] [] ks fr 2 wKs.S1 [(0, 0, 8)] [] [] = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.DropForm
