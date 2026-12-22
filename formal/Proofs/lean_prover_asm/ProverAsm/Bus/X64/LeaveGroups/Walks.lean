module

public import ProverAsm.Bus.X64.LeaveGroups.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LeaveGroups.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.QuaternaryLayerStateLeaveGroups

/-! # `leave_groups`' walks (probe) -/

namespace ProverAsm.Bus.X64.LeaveGroups

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.QuaternaryLayerStateLeaveGroups

set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S
sym_walk wPm := run code (jumpTable code) cuts pm.i pm.S
sym_walk wHErr := run code (jumpTable code) cuts hErr.i hErr.S
sym_walk wMs := run code (jumpTable code) cuts ms.i ms.S
sym_walk wH := run code (jumpTable code) cuts h.i h.S
sym_walk wBs := run code (jumpTable code) cuts bs.i bs.S
sym_walk wB6 := run code (jumpTable code) cuts b6.i b6.S
sym_walk wB8 := run code (jumpTable code) cuts b8.i b8.S
sym_walk wCp := run code (jumpTable code) cuts cp.i cp.S
sym_walk wOn := run code (jumpTable code) cuts on.i on.S
sym_walk wFr := run code (jumpTable code) cuts fr.i fr.S
sym_walk wF1 := run code (jumpTable code) cuts f1.i f1.S
sym_walk wF2 := run code (jumpTable code) cuts f2.i f2.S
sym_walk wF2r := run code (jumpTable code) cuts f2r.i f2r.S
sym_walk wF3 := run code (jumpTable code) cuts f3.i f3.S
sym_walk wF3r := run code (jumpTable code) cuts f3r.i f3r.S

end

end ProverAsm.Bus.X64.LeaveGroups
