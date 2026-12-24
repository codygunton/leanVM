module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.States
public meta import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.States
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `Mem::spread` (x86-64): the walks

The walks of `Mem::spread` from each cut (`Spread.States`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Execute.MemSpread

set_option Elab.async false

sym_walk wEnt := run code (jumpTable code) cuts 0 entS
sym_walk wNull := run code (jumpTable code) cuts 14 nullS
sym_walk wAlloc := run code (jumpTable code) cuts 14 allocS
sym_walk wPop := run code (jumpTable code) cuts 34 popS
sym_walk wGrp := run code (jumpTable code) cuts 49 grpS
sym_walk wBit := run code (jumpTable code) cuts 56 bitS
sym_walk wCmp := run code (jumpTable code) cuts 64 cmpS
sym_walk wErase := run code (jumpTable code) cuts 83 eraseS
sym_walk wSet := run code (jumpTable code) cuts 100 setS
sym_walk wMirror := run code (jumpTable code) cuts 102 mirrorS
sym_walk wMiss := run code (jumpTable code) cuts 113 missS
sym_walk wElem := run code (jumpTable code) cuts 144 elemS
sym_walk wGrown := run code (jumpTable code) cuts 213 plainS
sym_walk wBound := run code (jumpTable code) cuts 149 plainS
sym_walk wPage := run code (jumpTable code) cuts 157 pageS
sym_walk wCell := run code (jumpTable code) cuts 159 cellS
sym_walk wLinked := run code (jumpTable code) cuts 180 plainS
sym_walk wGrew := run code (jumpTable code) cuts 188 plainS
sym_walk wPush := run code (jumpTable code) cuts 137 pushS
sym_walk wNext := run code (jumpTable code) cuts 140 plainS
sym_walk wConf := run code (jumpTable code) cuts 196 plainS
sym_walk wErr := run code (jumpTable code) cuts 238 outS
sym_walk wErrEnd := run code (jumpTable code) cuts 253 freeS
sym_walk wFree := run code (jumpTable code) cuts 215 freeS
sym_walk wFreed := run code (jumpTable code) cuts 221 plainS
sym_walk wHead := run code (jumpTable code) cuts 29 plainS
sym_walk wOk := run code (jumpTable code) cuts 222 outS

end ProverX64V3Clmul.Execute.WalkMem.Spread
