module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafAddTerm

/-!
# `leaf::add_term`'s cuts

`add_term(terms, t)` (`lean_vm_core::leaf`) of the pinned `x86v3clmul` tier, as the ingested code
`ProverX64V3Clmul.Bus.LeafAddTerm.code`: the `Vec<(Source, F192)>` at RDI (region 1: its capacity,
buffer and length), the term's 48 bytes at RSI (region 2, read-only: the source's tag at 0, its
fields at 8 and 16, the coefficient's limbs at 24, 32, 40).

The frame (region 0) is the three pushes and the callee's return slot: 32 bytes below the return
address. The code finds the term of the same source by one of three loops, by the source's kind
(`Index` at directive 25, `Prod` at 62, `Col` at 80), each reading the element at the buffer plus
`48 j` (region 3, born: the buffer is the function's outer memory); a found term's coefficient is
summed (`found`, 85), and a zero sum removed by `swap_remove` (`zl`, `ze` at 98: the last element
elsewhere, or the found one itself); an absent source is pushed (`push`, 32), through `grow_one`
when the `Vec` is full (`grown`, 111), into the slot after the elements (`slot`, 35).

Ghosts: 18 the buffer, 19 the length, 20 the capacity; 21, 22, 23 the coefficient's limbs; 24 the
source's first field, 25 its second; 26 the index `j`, 27 its byte offset `48 j`, 28 the element's
address; 29 `48 · len`; 30, 31 the capacity and buffer after `grow_one`; 32 the slot's address, 33
the last element's.
-/

namespace ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.LeafAddTerm

set_option Elab.async false

@[expose] public section

/-- The entry: the frame (32 bytes), region 1 the `Vec` (RDI), region 2 the term (RSI, read-only);
`grow_one` returns to directive 111. -/
def entry : Cut2 := Cut2.entry 32 [(5, 24), (4, 48)] [] [] 111 [2]

/-- The pushed callee-saved registers and the return address. -/
def pushW : List Write :=
  [⟨0, 32, 8, .var 16⟩, ⟨0, 24, 8, .var Reg64.r15.idx⟩, ⟨0, 16, 8, .var Reg64.r14.idx⟩,
    ⟨0, 8, 8, .var Reg64.rbx.idx⟩]

/-- The callee-saved registers the code never writes, kept for the return. -/
def keptRegs : List (Reg64 × Sym) :=
  [(.rbp, .var Reg64.rbp.idx), (.r12, .var Reg64.r12.idx), (.r13, .var Reg64.r13.idx)]

/-- The frame, the `Vec`, the term. -/
def baseRs : List (Nat × Nat) := [(17, 40), (5, 24), (4, 48)]

/-- The element at the buffer plus the offset ghost 27. -/
def eltA : Sym := .bin .add .W64 (.var 18) (.var 27)

/-- `48 x`, as `leaq (x,x,2); shlq $4` forms it. -/
def times48 (x : Sym) : Sym := .bin .shl .W64 (.bin .add .W64 x (.bin .mul .W64 x (.lit 2))) (.lit 4)

/-- The registers every loop keeps: the coefficient's limbs, the buffer, the length, its bytes. -/
def loopRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rdi, .ptr 1 0), (.rsi, .ptr 2 0), (.rax, .var 18), (.r14, .var 19),
    (.r9, .var 29), (.rdx, .var 21), (.rcx, .var 22), (.r8, .var 23), (.r10, .var 26)] ++ keptRegs

/-- A loop's head at directive `i`, its other registers `rs`. -/
def loop (i : Nat) (rs : List (Reg64 × Sym)) : Cut2 where
  i := i
  rs := baseRs ++ [(28, 48)]
  regs := loopRegs ++ rs
  words := pushW
  aliases := [(eltA, 3, 0)]
  dirty := [(0, 0, 32)]
  born := [3]
  ro := [2]

/-- The `Index` loop's head (25): R11 the offset. -/
def li : Cut2 := loop 25 [(.r11, .var 27), (.rbx, .var Reg64.rbx.idx), (.r15, .var Reg64.r15.idx)]

/-- The `Prod` loop's head (62): R15 the offset, R11 and RBX the fields. -/
def lp : Cut2 := loop 62 [(.r15, .var 27), (.r11, .var 24), (.rbx, .var 25)]

/-- The `Col` loop's head (80): RBX the offset, R11 the field. -/
def lc : Cut2 := loop 80 [(.rbx, .var 27), (.r11, .var 24), (.r15, .var Reg64.r15.idx)]

/-- No term of the source (32): RAX the buffer, R14 the length; `grow_one` returns to 111. -/
def push : Cut2 where
  i := 32
  rs := baseRs
  regs := [(.rsp, .ptr 0 8), (.rdi, .ptr 1 0), (.rsi, .ptr 2 0), (.rax, .var 18), (.r14, .var 19)] ++
    keptRegs
  words := pushW
  dirty := [(0, 0, 32)]
  ro := [2]
  ret := 111

/-- After `grow_one` (111): RBX the `Vec`, R15 the term; its new capacity and buffer (30, 31). -/
def grown : Cut2 where
  i := 111
  rs := baseRs
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r15, .ptr 2 0), (.r14, .var 19)] ++ keptRegs
  words := pushW ++ [⟨1, 0, 8, .var 30⟩, ⟨1, 8, 8, .var 31⟩]
  dirty := [(0, 0, 32), (1, 0, 16)]
  ro := [2]

/-- The slot after the elements (35): region 3 at the buffer plus `48 · len`, born. -/
def slot : Cut2 where
  i := 35
  rs := baseRs ++ [(32, 48)]
  regs := [(.rsp, .ptr 0 8), (.rdi, .ptr 1 0), (.rsi, .ptr 2 0), (.rax, .var 18), (.r14, .var 19)] ++
    keptRegs
  words := pushW
  aliases := [(.bin .add .W64 (.var 18) (times48 (.var 19)), 3, 0)]
  dirty := [(0, 0, 32), (1, 0, 16)]
  born := [3]
  ro := [2]

/-- The term of the source found (85): R10 its index, region 3 the element, born. -/
def found : Cut2 where
  i := 85
  rs := baseRs ++ [(28, 48)]
  regs := [(.rsp, .ptr 0 8), (.rdi, .ptr 1 0), (.rax, .var 18), (.r14, .var 19), (.rdx, .var 21),
    (.rcx, .var 22), (.r8, .var 23), (.r10, .var 26)] ++ keptRegs
  words := pushW
  aliases := [(.bin .add .W64 (.var 18) (times48 (.var 26)), 3, 0)]
  dirty := [(0, 0, 32)]
  born := [3]
  ro := [2]

/-- The registers at the removal (98): RSI the element's offset. -/
def zRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rdi, .ptr 1 0), (.rax, .var 18), (.r14, .var 19), (.rsi, times48 (.var 26))] ++
    keptRegs

/-- The last element's address, as the code forms it after `decq %r14`. -/
def lastA : Sym := .bin .add .W64 (.var 18) (times48 (.bin .sub .W64 (.var 19) (.lit 1)))

/-- The found element's address, `addq %rax, %rsi`. -/
def eltZ : Sym := .bin .add .W64 (.var 18) (times48 (.var 26))

/-- The removal of a zero sum (98), the last element elsewhere (region 4, born). -/
def zl : Cut2 where
  i := 98
  rs := baseRs ++ [(28, 48), (33, 48)]
  regs := zRegs
  words := pushW
  aliases := [(eltZ, 3, 0), (lastA, 4, 0)]
  dirty := [(0, 0, 32), (3, 0, 48)]
  born := [3, 4]
  ro := [2]

/-- The removal of a zero sum (98), the found element the last. -/
def ze : Cut2 where
  i := 98
  rs := baseRs ++ [(28, 48)]
  regs := zRegs
  words := pushW
  aliases := [(eltZ, 3, 0), (lastA, 3, 0)]
  dirty := [(0, 0, 32), (3, 0, 48)]
  born := [3]
  ro := [2]

/-- The walks' cuts. -/
def cuts : List Nat := [25, 32, 35, 62, 80, 85, 98]

end

end ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm
