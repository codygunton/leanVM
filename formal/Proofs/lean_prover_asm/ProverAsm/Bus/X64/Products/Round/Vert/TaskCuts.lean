module

public import ProverAsm.Bus.X64.Products.Round.Vert.Cuts

/-!
# The vertical fold: the list of the tasks, its code

| template | directive | from there |
|---|---|---|
| `first` | 7429 | room for the first tasks is asked for |
| `firstGot` | 7500 | `__rust_alloc` returned; the first task is written |
| `turn u` | 7526 | the last task written is one of the tree `u` |
| `push` | 7559 | the next task: it is written, or the list grows first |
| `grown` | 7597 | `__rust_realloc` returned |
| `noGrow` | 9319 | it refused |
-/

namespace ProverAsm.Bus.X64.Products.Vert

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Kit
open ProverAsm.Bus.X64.Products.Build (staysB)
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- **The start.** Ghosts: 20 to 22 the numbers of the groups, 23 to 25 the buffers' addresses. -/
def first : Cut2 where
  i := 7429
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.r14, .var 20), (.r13, .var 21), (.rbx, .var 22), (.r12, .var 23), (.rcx, .var 24), (.rax, .var 25), (.rsi, .lit 9223372036854775808)]
  words := []
  ret := 7500

/-- **The first list is allocated.** Ghosts: 20 the answer, 21 the capacity, 22 the tasks left of the tree `0`. Region 1 is the list's first task. -/
def firstGot : Cut2 where
  i := 7500
  rs := [(17, frameSize), (20, 16)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 20), (.r13, .lit 0), (.r12, .lit 1), (.rbx, .var 22), (.r14, .var 21)]
  words := []
  ret := 8897

/-- **Or it is not.** -/
def firstNil : Cut2 where
  i := 7500
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.rax, .lit 0)]
  words := [fw 128 (.lit 8)]
  ret := 8897

/-- The registers of the list. Ghosts: 20 its address, 21 its capacity, 22 its length, 23 where the next task goes, 24 the tasks that are left of the last task's tree, 25 the first group of its next one. -/
def listR : List (Reg64 × Sym) := [(.rax, .var 20), (.rdi, .var 20), (.r14, .var 21), (.r8, .var 22), (.r9, .var 23), (.rbx, .var 24), (.rdx, .var 25)]

/-- **The head of the loop**, where the last task is of the tree `u`. Ghosts: 26 to 28 the numbers of the groups, 29 and 30 the first tree's runs. -/
def turn (u : Nat) : Cut2 where
  i := 7526
  rs := [(17, frameSize)]
  regs := (.rsp, .ptr 0 8) :: (.r13, .lit u) :: (.r12, .lit (u + 1)) :: listR
  words := [fw 1416 (.var 26), fw 1424 (.var 27), fw 1432 (.var 28), fw 1240 (.var 29), fw 1248 (.var 30)]

/-- **The next task is known**: of the tree 26, the one after it 27. -/
def push : Cut2 where
  i := 7559
  rs := [(17, frameSize)]
  regs := (.rsp, .ptr 0 8) :: (.r13, .var 26) :: (.r12, .var 27) :: listR
  words := [fw 160 (.lit 1152921504606846975), fw 224 (.lit 9223372036854775800)]
  ret := 7597

/-- **The list has room.** Region 1 is the next task's place. -/
def store : Cut2 where
  i := 7520
  rs := [(17, frameSize), (28, 16)]
  regs := (.rsp, .ptr 0 8) :: (.r13, .var 26) :: (.r12, .var 27) :: listR
  words := []
  aliases := [(.bin .add .W64 (.var 20) (.var 23), 1, 8)]

/-- **The list has grown.** Ghosts: 20 the answer, 21 the new capacity. -/
def grown : Cut2 where
  i := 7597
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 20), (.rbx, .var 21), (.r12, .var 22), (.r13, .var 23)]
  words := [fw 40 (.var 24), fw 56 (.var 25), fw 48 (.var 26), fw 96 (.var 27)]

/-- **Or it has not.** -/
def noGrow : Cut2 where
  i := 9319
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8)]
  words := []
  ret := 8907

end

end ProverAsm.Bus.X64.Products.Vert
