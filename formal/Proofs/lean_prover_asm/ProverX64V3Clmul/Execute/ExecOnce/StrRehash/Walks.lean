module

public import ProverX64V3Clmul.Execute.ExecOnce.StrRehash.Cuts
public meta import ProverX64V3Clmul.Execute.ExecOnce.StrRehash.Cuts
public meta import Elf.X64.Sym.WalkCmd

/-!
# The names' `reserve_rehash`, x86v3clmul: the walks of the resize

Each cut's walk to the next cuts, checked by the kernel (`sym_walk`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.StrRehash

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.ExecuteFoldClosure0 (code)

set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S
sym_walk w34 := run code (jumpTable code) cuts c34.i c34.S
sym_walk w45 := run code (jumpTable code) cuts c45.i c45.S
sym_walk w53 := run code (jumpTable code) cuts c53.i c53.S
sym_walk w57 := run code (jumpTable code) cuts c57.i c57.S
sym_walk w70 := run code (jumpTable code) cuts c70.i c70.S
sym_walk w88 := run code (jumpTable code) cuts c88.i c88.S
sym_walk w104 := run code (jumpTable code) cuts c104.i c104.S
sym_walk w117 := run code (jumpTable code) cuts c117.i c117.S
sym_walk w152 := run code (jumpTable code) cuts c152.i c152.S
sym_walk w125 := run code (jumpTable code) cuts c125.i c125.S
sym_walk w159 := run code (jumpTable code) cuts c159.i c159.S
sym_walk w133 := run code (jumpTable code) cuts c133.i c133.S
sym_walk w140 := run code (jumpTable code) cuts c140.i c140.S
sym_walk w195 := run code (jumpTable code) cuts c195.i c195.S

/-- The overflow's panic (`.LBB273_60`): RSP 8 into the 8 bytes below it. -/
def stopS : SState := init [8] [(.rsp, .ptr 0 8)]

sym_walk wStop398 := run code (jumpTable code) [] 398 stopS

end

end ProverX64V3Clmul.Execute.ExecOnce.StrRehash
