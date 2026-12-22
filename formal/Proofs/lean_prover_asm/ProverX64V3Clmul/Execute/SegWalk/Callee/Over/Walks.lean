module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.Over.States
public meta import ProverX64V3Clmul.Execute.SegWalk.Callee.Over.States
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `Segment::over` (x86-64): the walks from the cuts (`Over.States`)
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Callee.Over

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegmentOver

set_option Elab.async false

sym_walk wEntry := run code (jumpTable code) cuts 0 entryS
sym_walk wGrp := run code (jumpTable code) cuts 37 grpS
sym_walk wBit := run code (jumpTable code) cuts 44 segS
sym_walk wCmp := run code (jumpTable code) cuts 51 cmpS
sym_walk wMiss := run code (jumpTable code) cuts 70 segS
sym_walk wRehash := run code (jumpTable code) cuts 117 segS
sym_walk wBack := run code (jumpTable code) cuts 127 backS
sym_walk wSGrp := run code (jumpTable code) cuts 81 grpS
sym_walk wSBit := run code (jumpTable code) cuts 88 segS
sym_walk wSCmp := run code (jumpTable code) cuts 94 seedCmpS
sym_walk wSeed := run code (jumpTable code) cuts 109 seedS
sym_walk wNoSeed := run code (jumpTable code) cuts 133 segS
sym_walk wPageT := run code (jumpTable code) cuts 141 segS
sym_walk wPagePtr := run code (jumpTable code) cuts 146 pagePtrS
sym_walk wStatic := run code (jumpTable code) cuts 150 staticS
sym_walk wCell := run code (jumpTable code) cuts 152 cellS
sym_walk wSlot0 := run code (jumpTable code) cuts 158 slot0S
sym_walk wSlotG := run code (jumpTable code) cuts 213 slotGS
sym_walk wByte := run code (jumpTable code) cuts 174 byteS
sym_walk wFix := run code (jumpTable code) cuts 222 fixS
sym_walk wFixB := run code (jumpTable code) cuts 226 byteS
sym_walk wSlot := run code (jumpTable code) cuts 177 slotS
sym_walk wMirror := run code (jumpTable code) cuts 181 mirrorS
sym_walk wExit := run code (jumpTable code) cuts 201 exitS

end ProverX64V3Clmul.Execute.SegWalk.Callee.Over
