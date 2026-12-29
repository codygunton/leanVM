module

public import Elf.X64.Sym.Cfg.Got
public meta import Elf.X64.Sym.Cfg.Got
public import ProverAsm.Contract.Whir.ExtendTable
public meta import ProverAsm.Contract.Whir.ExtendTable
public import ProverAsm.Whir.X64.FoldRows.Body
public meta import ProverAsm.Whir.X64.FoldRows.Body
public import Bridge.ProverX64V3Clmul.Code.Whir.BasisExtendTable
public meta import Bridge.ProverX64V3Clmul.Code.Whir.BasisExtendTable

/-!
# `extend_table`'s cuts

The entry, the return from `do_reserve_and_handle` (`cR`), the store of the first `1` (`cS`), the factors' loop head
(`hO`),
the zero fill of the buffer's new half (`z8`, `z1`, `zD`), and the three loops that split the entries: `Eq` (`e1`, cut
at each table lookup: `e2`, `e3`), `Fixed(true)` (`tH`) and `Fixed(false)` (`fH`); then the next factor (`nx`).

Ghosts: 20 the length at the entry `s`, 21 the block, 22 its capacity, 23 the entries with `i` factors done, 40 factor
`i`,
41 to 44 the loops' constants, 45 `2^i`, 46 and 47 the factor's first two bytes, 50 to 52 its point, 53 the bound that
the
code checks, 54 to 58 the split's indices and addresses, 60 and 61 the two entries that a step splits, 70 on its
product.
-/

namespace ProverAsm.Whir.X64.Basis.ExtendTable

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Field.Lanes ProverAsm.Contract.Whir
open ProverAsm.Whir.X64.FoldRows (xo cl ch shr60 zS nibS)
open ProverX64V3Clmul.Whir.BasisExtendTable

set_option Elab.async false

@[expose] public section

/-- The label regions: `F192::ONE` and the shuffle. -/
def labs : List (Label × Nat) := [(f192OneLabel, 24), (".LCPI656_0", 16)]

/-- The label regions' words. -/
def labW : List Write :=
  [⟨2, 0, 8, .lit 1⟩, ⟨2, 8, 8, .lit 0⟩, ⟨2, 16, 8, .lit 0⟩, ⟨3, 0, 8, .lit tab0⟩, ⟨3, 8, 8, .lit tab1⟩]

/-- The entry: the frame of 128 bytes, the `Vec` (RDI, 24 bytes); `do_reserve_and_handle` returns to 287. -/
def entry : Cut2 := Cut2.entry 128 [(5, 24)] labs labW 287 [2, 3] [alignFact 3 16]

/-- The pushed callee-saved registers and the return address, in the frame. -/
def pushW : List Write :=
  [⟨0, 128, 8, .var 16⟩, ⟨0, 120, 8, .var 7⟩, ⟨0, 112, 8, .var 15⟩, ⟨0, 104, 8, .var 14⟩, ⟨0, 96, 8, .var 13⟩,
    ⟨0, 88, 8, .var 12⟩, ⟨0, 80, 8, .var 1⟩]

/-- The regions that every cut has. -/
def rs0 : List (Nat × Nat) := [(17, 136), (5, 24), (18, 24), (19, 16)]

/-- The label regions' places. -/
def labsAt : List (Label × Nat) := [(f192OneLabel, 2), (".LCPI656_0", 3)]

/-- The table's index register at the store of the first `1`: `3 s`, scaled by 8. -/
def addr1 : Sym :=
  .bin .add .W64 (.var 21) (.bin .mul .W64 (.bin .add .W64 (.var 20) (.bin .mul .W64 (.var 20) (.lit 2))) (.lit 8))

/-- After `do_reserve_and_handle`: R14 the `Vec`, R15 the factors, R12 their number. -/
def cR : Cut2 where
  i := 287
  rs := rs0
  regs := [(.rsp, .ptr 0 8), (.r14, .ptr 1 0), (.r15, .var 4), (.r12, .var 3)]
  words := pushW ++ labW ++ [⟨0, 8, 8, .var 20⟩, ⟨1, 0, 8, .var 22⟩, ⟨1, 8, 8, .var 21⟩, ⟨1, 16, 8, .var 20⟩]
  dirty := [(0, 0, 128), (1, 0, 24)]
  labels := labsAt
  ro := [2, 3]
  bounds := [alignFact 3 16]

/-- Room for the table: the first `1` goes to region 4. -/
def cS : Cut2 where
  i := 20
  rs := rs0 ++ [(30, 24)]
  born := [4]
  regs := [(.rsp, .ptr 0 8), (.rdi, .ptr 1 0), (.rsi, .var 4), (.rbx, .var 20), (.r12, .var 3)]
  words := pushW ++ labW ++ [⟨0, 8, 8, .var 20⟩, ⟨1, 0, 8, .var 22⟩, ⟨1, 8, 8, .var 21⟩]
  dirty := [(0, 0, 128), (1, 0, 24)]
  labels := labsAt
  ro := [2, 3]
  bounds := [alignFact 3 16]
  aliases := [(addr1, 4, 0)]

/-- The words of the loops, the `Vec`'s length `len`. -/
def loc (len : Nat) : List Write :=
  [⟨0, 8, 8, .var 20⟩, ⟨0, 32, 8, .var 42⟩, ⟨0, 40, 8, .var 43⟩, ⟨0, 48, 8, .var 44⟩, ⟨1, 0, 8, .var 22⟩,
    ⟨1, 8, 8, .var 21⟩, ⟨1, 16, 8, .var len⟩]

/-- XMM8 zero, XMM9 the shuffle. -/
def v89 : List (RegMm × List Sym) := [(.mm8, [.lit 0, .lit 0]), (.mm9, tabV)]

/-- The factors' loop head: factor `i` in region 4. -/
def hO : Cut2 where
  i := 50
  rs := rs0 ++ [(40, 32)]
  regs := [(.rsp, .ptr 0 8), (.rdi, .ptr 1 0), (.rsi, .var 40), (.rbx, .var 23), (.rbp, .var 41)]
  vregs := v89
  words := pushW ++ labW ++ loc 23
  dirty := [(0, 0, 128), (1, 0, 24)]
  labels := labsAt
  ro := [2, 3, 4]
  aliases := [(.var 40, 4, 0)]

/-- The zero fill's registers. -/
def zR (rbx rax : Sym) : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rdi, .ptr 1 0), (.rsi, .var 40), (.rbp, .var 41), (.r15, .var 23), (.r12, .var 45),
    (.r13, .var 46), (.r10, .var 47), (.rdx, .var 52), (.rbx, rbx), (.rax, rax)]

/-- A zero fill's head, the next `n` bytes at RAX in region 4. -/
def zC (pc n : Nat) (rbx : Sym) (rs : List (Reg64 × Sym)) : Cut2 where
  i := pc
  rs := rs0 ++ [(31, n)]
  born := [4]
  regs := zR rbx (.var 31) ++ rs
  vregs := v89 ++ [(.mm10, [.var 50, .var 51])]
  words := pushW ++ labW ++ loc 23
  dirty := [(0, 0, 128), (1, 0, 24)]
  labels := labsAt
  ro := [2, 3]
  aliases := [(.var 31, 4, 0)]

/-- Eight entries at once, R8 (48) left; RCX (49) single ones after them. -/
def z8 : Cut2 := zC 84 192 (.var 23) [(.r8, .var 48), (.rcx, .var 49)]

/-- Single entries, RCX (49) left. -/
def z1 : Cut2 := zC 107 24 (.var 23) [(.rcx, .var 49)]

/-- The last entry. -/
def zD : Cut2 := zC 116 24 (.var 32) []

/-- A split's regions: entry `j` before the split (60) and its place in the new half (61). -/
def rsE : List (Nat × Nat) := rs0 ++ [(60, 24), (61, 24)]

/-- The entries' addresses as the code computes them, `o` past R8's. -/
def alE (o : Int) : List (Sym × Nat × Int) :=
  [(.bin .add .W64 (.var 57) (.var 41), 4, o), (.bin .add .W64 (.var 57) (.var 58), 5, o)]

/-- A split loop's registers and words. -/
def spl (pc : Nat) (rs : List (Reg64 × Sym)) (vs : List (RegMm × List Sym)) (al : List (Sym × Nat × Int)) : Cut2 where
  i := pc
  rs := rsE
  born := [4, 5]
  regs := [(.rsp, .ptr 0 8), (.rdi, .ptr 1 0), (.rsi, .var 40), (.rbp, .var 41)] ++ rs
  vregs := v89 ++ vs
  words := pushW ++ labW ++ loc 55
  dirty := [(0, 0, 128), (1, 0, 24)]
  labels := labsAt
  ro := [2, 3]
  aliases := al

/-- The point and its Karatsuba operands. -/
def vP : List (RegMm × List Sym) :=
  [(.mm10, [.var 50, .var 51]), (.mm0, [.var 52, .bin .xor .W64 (.var 51) (.var 50)]),
    (.mm1, [.bin .xor .W64 (.var 50) (.var 52), .bin .xor .W64 (.var 51) (.var 52)])]

/-- `Eq`'s loop head. -/
def e1 : Cut2 :=
  spl 143 [(.r8, .var 57), (.r10, .var 58), (.rcx, .var 54), (.rax, .var 56), (.rbx, .var 55), (.rdx, .var 53),
    (.r15, .var 23)] vP (alE 16)

/-- `RAX + 1`. -/
def inc56 : Sym := .bin .add .W64 (.var 56) (.lit 1)

/-- Before the first lookup: the entry (70 to 72, XMM2 and R11), its sums (XMM3), its products with the point's low
limbs (73 to 76, XMM4 and XMM6), limb 2's product (R13 77, its high word 78) and the nibble of 78 (XMM5). -/
def e2 : Cut2 :=
  spl 168 [(.r8, .var 57), (.r10, .var 58), (.rcx, .var 54), (.rax, inc56), (.r15, .var 55), (.rdx, .var 53),
    (.r9, .var 23), (.r11, .var 72), (.r13, .var 77), (.rbx, zS (.var 78)), (.r14, .bin .mul .W64 (zS (.var 78)) (.lit 8))]
    (vP ++ [(.mm2, [.var 70, .var 71]), (.mm3, [xo (.var 72) (.var 70), xo (.var 72) (.var 71)]),
      (.mm4, [.var 73, .var 74]), (.mm6, [.var 75, .var 76]), (.mm5, [nibS (.var 78), nibS (.var 78)])]) (alE 16)

/-- Before the second: limb 2 of the product (R12, 79), the words of limbs 0 and 1 (XMM5, 80 and 81, high words 82 and
83, XMM3) and the nibbles of the high ones (XMM4). -/
def e3 : Cut2 :=
  spl 188 [(.r8, .var 57), (.r10, .var 58), (.rcx, .var 54), (.rax, inc56), (.rbx, .var 55), (.rdx, .var 53),
    (.r15, .var 23), (.r9, .var 23), (.r11, .var 72), (.r12, .var 79)]
    (vP ++ [(.mm2, [.var 70, .var 71]), (.mm5, [.var 80, .var 81]), (.mm3, [.var 82, .var 83]),
      (.mm4, [shr60 (.var 82), shr60 (.var 83)])]) (alE 16)

/-- `Fixed(true)`'s loop head. -/
def tH : Cut2 :=
  spl 220 [(.r8, .var 57), (.r10, .var 58), (.rcx, .var 54), (.rax, .var 56), (.rbx, .var 55), (.r9, .var 53),
    (.r15, .var 23)] [] (alE 0)

/-- `Fixed(false)`'s loop head: no entry changes. -/
def fH : Cut2 where
  i := 243
  rs := rs0
  regs := [(.rsp, .ptr 0 8), (.rdi, .ptr 1 0), (.rsi, .var 40), (.rbp, .var 41), (.rcx, .var 56), (.rax, .var 53),
    (.r15, .var 23), (.rbx, .var 55)]
  vregs := v89
  words := pushW ++ labW ++ loc 55
  dirty := [(0, 0, 128), (1, 0, 24)]
  labels := labsAt
  ro := [2, 3]

/-- The next factor. -/
def nx : Cut2 where
  i := 46
  rs := rs0
  regs := [(.rsp, .ptr 0 8), (.rdi, .ptr 1 0), (.rsi, .var 40), (.rbp, .var 41), (.rbx, .var 23)]
  vregs := v89
  words := pushW ++ labW ++ loc 23
  dirty := [(0, 0, 128), (1, 0, 24)]
  labels := labsAt
  ro := [2, 3]

end

end ProverAsm.Whir.X64.Basis.ExtendTable
