module

public import ProverAsm.Whir.Open.Target.Walks
public meta import ProverAsm.Whir.Open.Target.Walks

/-!
# The ring claim is finished: the loops' walks (x86-64)

Three loops run over the coordinates of the ring claim, and one over the other claims.

- 1754 to 1791 transposes the 64 slices, bit by bit, into 192 words at 11864; 1798 to 1832 adds up their products with the coordinate weights. What they compute goes into the target alone, which has no name here.
- 1842 to 1890 multiplies each coordinate weight, at 13400, by the first power, into 640.
- 2067 to 2123 adds up the other claims' values, each times its power. This goes into the target too.

Each step has the one or two places that it reads and writes as regions of their own, placed by an alias of their address, and the frame below them as region 0.
-/

namespace ProverAsm.Whir.Open.Target

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Rec.Kit
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked (code)

set_option Elab.async false

@[expose] public section

/-- A sum of 64-bit words. -/
def ad (x y : Sym) : Sym := .bin .add .W64 x y

/-- The registers that the transposition keeps: R12 to R15 and RBP. Ghosts 30 to 33. -/
def keepT : List (Reg64 × Sym) := [(.r12, .lit 1), (.r13, .var 30), (.r14, .var 31), (.rbp, .var 32), (.r15, .lit 1)]

/-- A place of the transposition. Region 0 is the frame's first 16 bytes, from the return slot on. Ghosts: 20 and 21 RAX and RCX, 22 to 25 R8, RDI, RDX, RSI, 34 and 35 XMM5. -/
def tr (i : Nat) (regs : List (Reg64 × Sym)) (rs : List (Nat × Nat)) (al : List (Sym × Nat × Int)) : Cut2 where
  i := i
  rs := (17, 16) :: rs
  regs := (.rsp, .ptr 0 8) :: (.rax, .var 20) :: (.rcx, .var 21) :: keepT ++ regs
  vregs := [(.mm5, [.var 34, .var 35])]
  words := []
  aliases := al

/-- **1760**: slice RCX, at 24 RCX = RAX, is region 1. -/
def l0 : Cut2 := tr 1760 [] [(18, 24)] [(ad (.ptr 0 8) (.var 20), 1, -10304)]

/-- **1768**: a bit of the slice's first limb. Region 1 is the word of this bit. -/
def l1 : Cut2 := tr 1768 [(.r8, .var 22), (.rdi, .var 23), (.rdx, .var 24), (.rsi, .var 25)] [(18, 8)] [(ad (.ptr 0 8) (.bin .mul .W64 (.un .ctz .W64 (.var 22)) (.lit 8)), 1, -11864)]

/-- **1773**: the first limb is done. -/
def l2 : Cut2 := tr 1773 [(.rdi, .var 23), (.rdx, .var 24), (.rsi, .var 25)] [] []

/-- **1777**: a bit of the second limb. -/
def l3 : Cut2 := tr 1777 [(.rdi, .var 23), (.rdx, .var 24), (.rsi, .var 25)] [(18, 8)] [(ad (.ptr 0 8) (.bin .mul .W64 (.un .ctz .W64 (.var 23)) (.lit 8)), 1, -12376)]

/-- **1782**: the second limb is done. -/
def l4 : Cut2 := tr 1782 [(.rdx, .var 24), (.rsi, .var 25)] [] []

/-- **1786**: a bit of the third limb. -/
def l5 : Cut2 := tr 1786 [(.rdx, .var 24), (.rsi, .var 25)] [(18, 8)] [(ad (.ptr 0 8) (.bin .mul .W64 (.un .ctz .W64 (.var 24)) (.lit 8)), 1, -12888)]

/-- **1755**: the slice is done. -/
def l6 : Cut2 := tr 1755 [] [] []

/-- **1793**: before the sum. -/
def l7 : Cut2 := tr 1793 [] [] []

/-- **1798**: one coordinate of the sum: its weight is region 1, its word region 2. Ghosts: 20 the coordinate, 22 and 36, 37 the sum. -/
def l8 : Cut2 where
  i := 1798
  rs := [(17, 16), (18, 24), (19, 8)]
  regs := (.rsp, .ptr 0 8) :: (.rcx, .ptr 1 16) :: (.rdx, .var 20) :: (.rax, .var 22) :: keepT
  vregs := [(.mm5, [.var 34, .var 35]), (.mm0, [.var 36, .var 37])]
  words := []
  aliases := [(ad (.ptr 0 8) (.bin .mul .W64 (.var 20) (.lit 8)), 2, -11864)]
  ro := [1, 2]

/-- **1833**: the first power, 20, 21 and 30, for the products. -/
def l9 : Cut2 where
  i := 1833
  rs := [(17, 18072)]
  regs := (.rsp, .ptr 0 8) :: (.rax, .var 22) :: keepT
  vregs := [(.mm5, [.var 34, .var 35]), (.mm0, [.var 36, .var 37])]
  words := [fw 192 (.var 20), fw 200 (.var 21)]
  bounds := [al 192]

/-- **1842**: one weight, region 2, is multiplied into region 3. Region 1 is the reduction's table. Ghosts: 20 the offset; 24 to 26 the weight; 40 to 45 the first power's words in XMM10, XMM1 and XMM2; 46 and 47 the table. -/
def l10 : Cut2 where
  i := 1842
  rs := [(17, 16), (18, 16), (19, 24), (23, 24)]
  regs := (.rsp, .ptr 0 8) :: (.rcx, .var 20) :: (.rax, .var 22) :: keepT
  vregs := [(.mm0, [.var 36, .var 37]), (.mm10, [.var 40, .var 41]), (.mm1, [.var 42, .var 43]), (.mm2, [.var 44, .var 45])]
  words := [⟨1, 0, 8, .var 46⟩, ⟨1, 8, 8, .var 47⟩, ⟨2, 0, 8, .var 24⟩, ⟨2, 8, 8, .var 25⟩, ⟨2, 16, 8, .var 26⟩]
  labels := [(".LCPI648_0", 1)]
  aliases := [(13400, 2, 0), (13408, 2, 8), (13416, 2, 16), (640, 3, 0), (648, 3, 8), (656, 3, 16)].map fun (x : Nat × Nat × Int) ↦ (ad (ad (.ptr 0 8) (.var 20)) (.lit x.1), x.2)
  bounds := [alignFact 1 16]
  ro := [1, 2]

/-- **2067**: one claim's value, region 1, and its power, region 2. Ghosts: 20 the claim's offset, 21 the claims, 22 and 23 the target, 24 the claims' bytes. -/
def l11 : Cut2 where
  i := 2067
  rs := [(17, 16), (18, 24), (19, 24)]
  regs := [(.rsp, .ptr 0 8), (.rdx, .ptr 2 16), (.rbx, .var 21), (.rdi, .var 20), (.rcx, .var 22), (.rax, .var 23), (.rsi, .var 24), (.r12, .lit 1), (.r13, .lit 4656), (.r14, .var 31)]
  vregs := [(.mm0, [.var 36, .var 37]), (.mm1, [.var 38, .var 39]), (.mm10, [.var 40, .var 41])]
  words := []
  aliases := [(ad (.var 21) (.var 20), 1, -32)]
  ro := [1, 2]

sym_walk v0 := run code jt cuts l0.i l0.S
sym_walk v1 := run code jt cuts l1.i l1.S
sym_walk v2 := run code jt cuts l2.i l2.S
sym_walk v3 := run code jt cuts l3.i l3.S
sym_walk v4 := run code jt cuts l4.i l4.S
sym_walk v5 := run code jt cuts l5.i l5.S
sym_walk v6 := run code jt cuts l6.i l6.S
sym_walk v7 := run code jt cuts l7.i l7.S
sym_walk v8 := run code jt cuts l8.i l8.S
sym_walk v9 := run code jt cuts l9.i l9.S
sym_walk v10 := run code jt cuts l10.i l10.S
sym_walk v11 := run code jt cuts l11.i l11.S

end

end ProverAsm.Whir.Open.Target
