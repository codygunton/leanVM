module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFlushesFlushes

/-!
# `drop_glue::<Flushes>`'s cuts

`core::ptr::drop_glue::<verifier::layout::Flushes>(f)` of the pinned assembly
(`ProverX64V3Clmul.Verifier.LayoutFlushesFlushes.code`): for each of `push` and `pull` (a
`Vec<Vec<Form>>` at `0` and `24` of the `Flushes`), each row's forms dropped (`drop_glue::<[Form]>`)
and its buffer freed, then the `Vec`'s buffer freed (`pull`'s by a tail call).

The frame (region 0) is the seven pushes and the callee's return slot: 64 bytes below the return
address, the body's RSP the frame's offset 8. Region 1 is `free`'s GOT slot, region 2 the `Flushes`'
48 bytes (read-only, the function's to read). In a row's loop, region 3 is the row's 24 bytes in the
`Vec`'s buffer (read-only, born: a block's).

The cuts, with their directives (`s` the side, `0` push, `1` pull):

- `st` (9): after the pushes, RBX and RDI the `Flushes`;
- `hd s` (21, 48): the row loop's head; `dr s` (26, 53): after the row's forms' drop; `fr s` (30, 57):
  after the row buffer's `free`;
- `pb` (35): `push`'s buffer's `free`; `q` (36): after it, before `pull`.

Ghosts: 5 the `Flushes`, 17 the frame, 18 the GOT slot; 19 the row, 20 the rows left, 21 the
`Vec`'s buffer, 22 the row's buffer.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Drops.Flushes

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutFlushesFlushes

set_option Elab.async false

@[expose] public section

/-- The cuts' directives. -/
def cuts : List Nat := [9, 21, 26, 30, 35, 36, 48, 53, 57]

/-- The entry: the frame, `free`'s GOT slot. -/
def entry : Cut2 := Cut2.entryGot 64 [] ["free"]

/-- The pushed callee-saved registers and the return address, in the frame. -/
def pushW : List Write :=
  [⟨0, 64, 8, .var 16⟩, ⟨0, 56, 8, .var 7⟩, ⟨0, 48, 8, .var 15⟩, ⟨0, 40, 8, .var 14⟩,
    ⟨0, 32, 8, .var 13⟩, ⟨0, 24, 8, .var 12⟩, ⟨0, 16, 8, .var 1⟩]

/-- `free`'s GOT slot's word. -/
def gotW : Write := ⟨1, 0, 8, .label "free"⟩

/-- A cut at `i`: the frame, the GOT slot, the `Flushes`, and (in a row's loop) the row; the
registers `regs`. -/
def mk (i : Nat) (row : Bool) (regs : List (Reg64 × Sym)) (ret : Nat := 0) : Cut2 where
  i := i
  rs := [(17, 72), (18, 8), (5, 48)] ++ if row then [(19, 24)] else []
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 2 0)] ++ regs
  words := pushW ++ [gotW]
  dirty := [(0, 0, 64)]
  born := if row then [3] else []
  labels := [(gotLabel "free", 1)]
  ro := if row then [1, 2, 3] else [1, 2]
  ret := ret

/-- The loop's registers: `free` (R14), the buffer (R15), the rows left (R13), the row (RBP). -/
def loopR : List (Reg64 × Sym) := [(.r14, .label "free"), (.r15, .var 21), (.r13, .var 20), (.rbp, .ptr 3 0)]

/-- After the pushes: the `Flushes` (RBX). -/
def st : Cut2 := mk 9 false [(.rdi, .ptr 2 0)]

/-- A row loop's head. -/
def hd (s : Nat) : Cut2 := mk (if s = 0 then 21 else 48) true loopR (if s = 0 then 26 else 53)

/-- After a row's forms' drop: the row's buffer (R12). -/
def dr (s : Nat) : Cut2 := mk (if s = 0 then 26 else 53) true (loopR ++ [(.r12, .var 22)]) (if s = 0 then 30 else 57)

/-- After the row buffer's `free`. -/
def fr (s : Nat) : Cut2 := mk (if s = 0 then 30 else 57) true loopR

/-- `push`'s buffer's `free` (RDI, R15). -/
def pb : Cut2 := mk 35 false [(.rdi, .var 21), (.r15, .var 21)] 36

/-- After it. -/
def q : Cut2 := mk 36 false []

end

end ProverAsm.Bus.X64.LayoutOf.Drops.Flushes
