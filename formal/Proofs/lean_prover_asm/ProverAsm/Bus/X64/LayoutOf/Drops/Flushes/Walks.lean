module

public import ProverAsm.Bus.X64.LayoutOf.Drops.Flushes.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutOf.Drops.Flushes.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFlushesFlushes

namespace ProverAsm.Bus.X64.LayoutOf.Drops.Flushes

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutFlushesFlushes

set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S
sym_walk wSt := run code (jumpTable code) cuts st.i st.S
sym_walk wHd0 := run code (jumpTable code) cuts (hd 0).i (hd 0).S
sym_walk wDr0 := run code (jumpTable code) cuts (dr 0).i (dr 0).S
sym_walk wFr0 := run code (jumpTable code) cuts (fr 0).i (fr 0).S
sym_walk wPb := run code (jumpTable code) cuts pb.i pb.S
sym_walk wQ := run code (jumpTable code) cuts q.i q.S
sym_walk wHd1 := run code (jumpTable code) cuts (hd 1).i (hd 1).S
sym_walk wDr1 := run code (jumpTable code) cuts (dr 1).i (dr 1).S
sym_walk wFr1 := run code (jumpTable code) cuts (fr 1).i (fr 1).S

end

end ProverAsm.Bus.X64.LayoutOf.Drops.Flushes
