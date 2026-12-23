module

public import ProverX64V3Clmul.Execute.SegWalk.HeapBase.States
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment2
public meta import ProverX64V3Clmul.Execute.SegWalk.HeapBase.States
public meta import Elf.X64.Sym.WalkCmd

/-!
# `heap_base::<Segment>` (x86-64): the walks

Each walk runs from a cut of `HeapBase.States` (`cuts`) to the next cuts, a call or the return.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.HeapBase

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegmentsSegment2

set_option Elab.async false

sym_walk wEnt := run code (jumpTable code) cuts 0 entS
sym_walk wPage0 := run code (jumpTable code) cuts 21 (pageS .rdx .rax)
sym_walk wCell0 := run code (jumpTable code) cuts 24 cell0S
sym_walk wSlot := run code (jumpTable code) cuts 34 plainS
sym_walk wPage1 := run code (jumpTable code) cuts 59 (pageS .rsi .rcx)
sym_walk wOver := run code (jumpTable code) cuts 48 plainS
sym_walk wCell := run code (jumpTable code) cuts 60 cellS
sym_walk wFull := run code (jumpTable code) cuts 234 plainS
sym_walk wGrown := run code (jumpTable code) cuts 238 plainS
sym_walk wPush := run code (jumpTable code) cuts 84 pushS
sym_walk wNotK := run code (jumpTable code) cuts 99 plainS
sym_walk wKey := run code (jumpTable code) cuts 114 gpowS
sym_walk wTag := run code (jumpTable code) cuts 131 tagS
sym_walk wLoop := run code (jumpTable code) cuts 139 loopS
sym_walk wCache := run code (jumpTable code) cuts 150 plainS
sym_walk wGrp := run code (jumpTable code) cuts 164 grpS
sym_walk wBit := run code (jumpTable code) cuts 171 bitS
sym_walk wFind := run code (jumpTable code) cuts 193 plainS
sym_walk wFound := run code (jumpTable code) cuts 197 plainS
sym_walk wIns := run code (jumpTable code) cuts 204 plainS
sym_walk wP240 := run code (jumpTable code) cuts 240 panicS
sym_walk wP245 := run code (jumpTable code) cuts 245 panicS
sym_walk wP249 := run code (jumpTable code) cuts 249 panicS

end ProverX64V3Clmul.Execute.SegWalk.HeapBase
