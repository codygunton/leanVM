module

public import Elf.X64.Sym.Cfg.Got
public import ProverAsm.Field.F192Lanes
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafPushTerms

/-!
# `leaf::push_terms`' cuts

`push_terms(c, w, public, terms, constant)` (`lean_vm_core::leaf`) of the pinned `x86v3clmul` tier, as the
ingested code `ProverX64V3Clmul.Bus.LeafPushTerms.code`. The frame (region 0) is the six pushes, the 56 bytes
of locals and the callees' return slot: 112 bytes below the return address; the term passed to `add_term` is
the locals' 48 bytes at RSP + 8. Region 1 is the coordinate (RDI, 32 bytes, read-only), region 2 `w` (RSI,
24 bytes, read-only), region 3 the constant (R8, 24 bytes); regions 4 and 5 the jump table `.LJTI383_0` (28
bytes) and the nibble table `.LCPI383_0` (16 bytes), read-only.

The entry (directive 0) jumps through the table on the coordinate's tag to its arm: `Const` (17), `Col`
(127), `Scaled` (55), `Prod` (91), `Index` (52), `Public` (132), `Sum` (154). Every arm but `Const` and `Sum`
calls `add_term` (returning to 145); `Const` sums into the constant and jumps to 145; at 145 the frame is
popped and the function returns. `Sum` loops over the children at 160, calling `push_terms` on each, which
returns to 167.

Ghosts: 18, 19 the tables' bases; 20 the children's buffer end, 21 the child's address.
-/

namespace ProverAsm.Bus.X64.BalanceCallees.PushTerms.Push

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Field.Lanes
open ProverX64V3Clmul.Bus.LeafPushTerms

set_option Elab.async false

@[expose] public section

/-- The jump table's label. -/
def jtL : Label := ".LJTI383_0"

/-- The arms, by tag. -/
def armsL : List Label :=
  [".LLeafPushTerms_11", ".LLeafPushTerms_1", ".LLeafPushTerms_2", ".LLeafPushTerms_3", ".LLeafPushTerms_4",
    ".LLeafPushTerms_7", ".LLeafPushTerms_8"]

/-- The jump table's words (region 4) and the nibble table's (region 5). -/
def tabW : List Write :=
  ((List.range 7).map fun j => ⟨4, 4 * j, 4, .bin .sub .W64 (.label (armsL.getD j "")) (.label jtL)⟩) ++
    [⟨5, 0, 8, .lit tab0⟩, ⟨5, 8, 8, .lit tab1⟩]

/-- The entry: the frame (112 bytes), the coordinate, `w`, the constant, the tables; the tag below 7, the
nibble table 16-aligned. -/
def entry : Cut2 :=
  { Cut2.entry 112 [(Reg64.rdi.idx, 32), (Reg64.rsi.idx, 24), (Reg64.r8.idx, 24)]
      [(jtL, 28), (".LCPI383_0", 16)] tabW 0 [1, 2, 4, 5] with
    bounds := [(.load 1 0 8, 7), alignFact 5 16] }

/-- The pushed callee-saved registers and the return address. -/
def pushW : List Write :=
  [⟨0, 112, 8, .var 16⟩, ⟨0, 104, 8, .var Reg64.rbp.idx⟩, ⟨0, 96, 8, .var Reg64.r15.idx⟩,
    ⟨0, 88, 8, .var Reg64.r14.idx⟩, ⟨0, 80, 8, .var Reg64.r13.idx⟩, ⟨0, 72, 8, .var Reg64.r12.idx⟩,
    ⟨0, 64, 8, .var Reg64.rbx.idx⟩]

/-- The registers after the prologue: the frame, the coordinate, `w`, the constant, the terms, `public`. -/
def armRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rdi, .ptr 1 0), (.r15, .ptr 2 0), (.r14, .ptr 3 0), (.rbx, .var Reg64.rcx.idx),
    (.r12, .var Reg64.rdx.idx), (.rbp, .var Reg64.rbp.idx), (.r13, .var Reg64.r13.idx)]

/-- An arm at directive `i`. -/
def arm (i : Nat) : Cut2 where
  i := i
  rs := entry.rs
  regs := armRegs
  words := pushW ++ tabW
  bounds := [alignFact 5 16]
  ro := entry.ro
  labels := entry.labels
  dirty := [(0, 0, 112)]
  ret := 145

/-- After the arm (145): the frame popped next; the constant maybe written. -/
def done : Cut2 where
  i := 145
  rs := entry.rs
  regs := [(.rsp, .ptr 0 8), (.rbp, .var Reg64.rbp.idx), (.r13, .var Reg64.r13.idx)]
  words := pushW ++ tabW
  ro := entry.ro
  labels := entry.labels
  dirty := [(0, 0, 112), (3, 0, 24)]

/-- The `Sum` loop's head (160): RDI the child (region 6, ghost 21), R13 the bytes left (ghost 20). -/
def sumHead : Cut2 where
  i := 160
  rs := entry.rs ++ [(21, 32)]
  regs := [(.rsp, .ptr 0 8), (.rdi, .ptr 6 0), (.r15, .ptr 2 0), (.r14, .ptr 3 0),
    (.rbx, .var Reg64.rcx.idx), (.r12, .var Reg64.rdx.idx), (.r13, .var 20)]
  words := pushW ++ tabW
  ro := entry.ro ++ [6]
  labels := entry.labels
  dirty := [(0, 0, 112), (3, 0, 24)]
  ret := 167

/-- After a child (167): RBP the next child, R13 the bytes left. -/
def sumNext : Cut2 where
  i := 167
  rs := entry.rs
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 21), (.r15, .ptr 2 0), (.r14, .ptr 3 0),
    (.rbx, .var Reg64.rcx.idx), (.r12, .var Reg64.rdx.idx), (.r13, .var 20)]
  words := pushW ++ tabW
  ro := entry.ro
  labels := entry.labels
  dirty := [(0, 0, 112), (3, 0, 24)]

/-- The walks' cuts. -/
def cuts : List Nat := [17, 52, 55, 91, 127, 132, 154, 145, 160, 167]

end

end ProverAsm.Bus.X64.BalanceCallees.PushTerms.Push
