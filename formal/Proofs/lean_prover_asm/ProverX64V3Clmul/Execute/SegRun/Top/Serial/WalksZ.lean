module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Cuts1
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Cuts1
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `segments::run`'s serial part (x86-64): `frame1`, its templates and walks

From iteration 1's cursors (287): the test of the frame, `frame1`'s block and its cells, one at a time, the walk to
iteration 2 called at 372.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsRun

set_option Elab.async false

@[expose] public section

/-- `at1.fp - fp0` in `u32`, `0` below. -/
def lowS : Sym := .ite (.cmp .ult .W32 (hi32 61) (hi32 47)) (.lit 0) (.bin .sub .W32 (hi32 61) (hi32 47))

/-- The cells' loop's head (339): R9 the cell (94), R8 the cells left (95), RDX the destination (96, region 13); RAX the
`Mem`'s cells (91), RCX the page table (92), RSI its length (93); RBP `frame1`'s end (189). -/
def f1h : Cut2 :=
  sc 339 [(.rax, .var 91), (.rcx, .var 92), (.rsi, .var 93), (.r9, .var 94), (.r8, .var 95), (.rdx, .var 96),
      (.r14, .var 64),
      (.rbx, lo32 47), (.r12, .var 51), (.rbp, .var 189)]
    f1W (rs := [(100, 32)]) (al := [(.var 96, 13, 0)])

/-- The page's slot (346): RDI the page; the slot (region 13), the destination (region 14). -/
def f1p : Cut2 :=
  sc 346 [(.rax, .var 91), (.rcx, .var 92), (.rsi, .var 93), (.r9, .var 94), (.r8, .var 95), (.rdx, .var 96),
      (.rdi, .bin .shr .W64 (.var 94) (.lit 16)), (.r14, .var 64),
      (.rbx, lo32 47), (.r12, .var 51), (.rbp, .var 189)]
    f1W (rs := [(98, 8), (100, 32)])
    (al := [(.bin .add .W64 (.var 92) (.bin .mul .W64 (.bin .shr .W64 (.var 94) (.lit 16)) (.lit 8)), 13, 0),
      (.var 96, 14, 0)])
    (ro := [13])

/-- `frame1` done (360, `.LBB485_42`): its flag (101), its block (90), its length (102). -/
def zc : Cut2 := sc 360 [(.rbx, lo32 47), (.r12, .var 51), (.r14, .var 64)] w3W

/-- The directives of `frame1`'s templates. -/
def f1Stops : List Nat := [315, 339, 346, 349, 360, 373, 1591]

end

sym_walk wZj := run code jt f1Stops a1j.i a1j.S
sym_walk wZm := run code jt f1Stops f1m.i f1m.S
sym_walk wZh := run code jt f1Stops f1h.i f1h.S
sym_walk wZp := run code jt f1Stops f1p.i f1p.S
sym_walk wZc := run code jt f1Stops f1c.i f1c.S
sym_walk wZz := run code jt f1Stops zc.i zc.S

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
