module

public import ProverAsm.Whir.Rec.Kit.Frame
public import ProverAsm.Bus.X64.Products.FoldWord
public import Elf.X64.Got

/-!
# The bytecode's share in `leaf::prove_balance`: the templates of its walks (x86-64)

`tmpl`: a template at a directive, its first region the frame. Ghosts from `18` on are given by a list at each use.

- `table`: region 1 is `.LCPI332_6`, the reduction's nibble table, which the code reads with `vmovdqa`.
- `elem r g`: region `r` has a field element in each 24 bytes, its limbs the ghosts from `g` on.
- `slotAt o`: the code's `o(%rsp)` is a multiple of 16.
-/

namespace ProverAsm.Bus.X64.Balance.Share

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Rec.Kit ProverAsm.Field.Lanes

@[expose] public section

/-- A template of this stretch at directive `i`. -/
def tmpl (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (rs : List (Nat × Nat) := []) (al : List (Sym × Nat × Int) := []) (labels : List (Label × Nat) := []) (bd : List (Sym × Nat) := [])
    (vregs : List (RegMm × List Sym) := []) (ro : List Nat := []) (ret : Nat := 0) : Cut2 where
  i := i
  rs := (17, 2536) :: rs
  regs := (.rsp, .ptr 0 8) :: regs
  words := words
  aliases := al
  labels := labels
  bounds := bd
  vregs := vregs
  ro := ro
  ret := ret

def addS (x y : Sym) : Sym := .bin .add .W64 x y

/-- The nibble table's two words, in region 1. -/
def tableW : List Write := [⟨1, 0, 8, .lit tab0⟩, ⟨1, 8, 8, .lit tab1⟩]

/-- The limbs of the element at byte `o` of region `r`: ghosts `g`, `g + 1`, `g + 2`. -/
def elem (r o g : Nat) : List Write := [⟨r, o, 8, .var g⟩, ⟨r, o + 8, 8, .var (g + 1)⟩, ⟨r, o + 16, 8, .var (g + 2)⟩]

/-- The code's `o(%rsp)` is a multiple of 16. -/
def slotAt (o : Nat) : Sym × Nat := alignFactAt 0 (o + 8) 16

/-! ## A round -/

/-- **A round's head** (5576): R15 and RBX the tables, R12 and RBP their sizes. -/
def atH : Cut2 := tmpl 5576 [(.r15, .var 18), (.rbx, .var 19), (.r12, .var 20), (.rbp, .var 21)] []

/-- The registers of a loop over the pairs: the tables, the pairs' number. -/
def pairR : List (Reg64 × Sym) := [(.r15, .var 21), (.rbx, .var 22)]

/-- The pairs: region 2 the weights', region 3 the slots', `o` bytes before the tables' addresses plus ghost 24. -/
def pairA (o : Int) : List (Sym × Nat × Int) := [(addS (.var 21) (.var 24), 2, o), (addS (.var 22) (.var 24), 3, o)]

/-- A template of a loop over the pairs. -/
def pairT (i : Nat) (o : Int) (regs : List (Reg64 × Sym)) (vregs : List (RegMm × List Sym)) : Cut2 :=
  tmpl i (pairR ++ regs) (tableW ++ (elem 2 0 30 ++ elem 2 24 33) ++ (elem 3 0 36 ++ elem 3 24 39)) [(18, 16), (19, 48), (20, 48)] (pairA o) [(".LCPI332_6", 1)] [alignFact 1 16] vregs [1, 2, 3]

/-- **A pair of the first sum** (5589): RDX the offset, RSI the pairs left, the sum in XMM0 and RAX. -/
def atP0 : Cut2 := pairT 5589 16 [(.r12, .var 23), (.rdx, .var 24), (.rsi, .var 25), (.rax, .var 28)] [(.mm0, [.var 26, .var 27])]

/-- **A pair of the second sum** (5646): R8 the offset, R9 the pairs left, the sum in RDI, RSI, RDX. -/
def atP1 : Cut2 := pairT 5646 40 [(.r12, .var 23), (.r8, .var 24), (.r9, .var 25), (.rax, .var 28), (.rdi, .var 42), (.rsi, .var 43), (.rdx, .var 44)] [(.mm0, [.var 26, .var 27])]

/-- **A pair of the third sum** (5713), which is not sent: R9 the offset, R12 the pairs left. -/
def atP2 : Cut2 := pairT 5713 40 [(.r9, .var 24), (.r12, .var 25), (.rax, .var 28), (.rdi, .var 42), (.rsi, .var 43), (.rdx, .var 44), (.r8, .var 47)] [(.mm0, [.var 26, .var 27]), (.mm1, [.var 45, .var 46])]

/-- **The three sums' stores** (5827). -/
def atC : Cut2 := tmpl 5827 [(.r15, .var 21), (.rbx, .var 22), (.rax, .var 28), (.rdi, .var 42), (.rsi, .var 43), (.rdx, .var 44), (.r8, .var 47)] [] [] [] [] [slotAt 272]
  [(.mm0, [.var 26, .var 27]), (.mm1, [.var 45, .var 46])]

/-- **The weights' fold is called** (5856). -/
def atF0 : Cut2 := tmpl 5856 [(.r15, .var 21), (.rbx, .var 22)] [fw 32 (.var 23)] [] [] [] [] [] [] 5868

/-- **The slots' fold is called** (5868). -/
def atF1 : Cut2 := tmpl 5868 [(.r15, .var 21), (.rbx, .var 22)] [fw 56 (.var 23)] [] [] [] [] [] [] 5879

/-- **The new tables' headers are read and the old weights freed** (5879): region 1 the GOT slot of `free`. -/
def atG0 : Cut2 := tmpl 5879 [(.r15, .var 21), (.rbx, .var 22)] [⟨1, 0, 8, .label "free"⟩, fw 736 (.var 30), fw 744 (.var 31), fw 752 (.var 32), fw 976 (.var 33), fw 984 (.var 34), fw 992 (.var 35), fw 208 (.var 23)]
  [(18, 8)] [] [(gotLabel "free", 1)] [] [] [1] 5891

/-- **The old slots are freed** (5891). -/
def atG1 : Cut2 := tmpl 5891 [(.rbx, .var 22), (.r13, .var 31), (.r12, .var 32), (.r14, .var 33), (.rbp, .var 35)] [⟨1, 0, 8, .label "free"⟩, fw 16 (.var 23)] [(18, 8)] [] [(gotLabel "free", 1)] [] [] [1] 5896

/-- **The edge of the loop** (5896). -/
def atN : Cut2 := tmpl 5896 [(.r13, .var 31), (.r12, .var 32), (.r14, .var 33), (.rbp, .var 35)] [fw 64 (.var 23), fw 56 (.var 34), fw 32 (.var 30)]

/-! ## The slots and the share -/

/-- **The push side's blocks** (5321). -/
def atB : Cut2 := tmpl 5321 [] [fw 56 (.var 18), fw 728 (.var 19), fw 208 (.var 20), fw 1400 (.var 21), fw 1408 (.var 22)]

/-- The words of a push block, region 1: its coordinates' buffer and number, `κ`. -/
def blkW : List Write := [⟨1, 8, 8, .var 25⟩, ⟨1, 16, 8, .var 26⟩, ⟨1, 24, 8, .var 27⟩]

/-- **A push block** (5328). -/
def atB0 : Cut2 := tmpl 5328 [(.rbx, .var 21), (.rdx, .var 22)] (fw 208 (.ptr 1 0) :: fw 728 (.var 19) :: blkW) [(18, 40)] [] [] [] [] [1]

/-- The registers of the scan of a block's coordinates: RSI the offset. -/
def scanR : List (Reg64 × Sym) := [(.rbx, .var 21), (.rdx, .var 22), (.rax, .var 18), (.r14, .var 25), (.r13, .var 26), (.rcx, .var 23), (.rsi, .var 24)]

/-- **The end of a block's scan** (5337). -/
def atS0 : Cut2 := tmpl 5337 scanR [fw 208 (.var 20), fw 728 (.var 19)]

/-- **A coordinate of the scan** (5340): region 1 its tag. -/
def atS1 : Cut2 := tmpl 5340 scanR [⟨1, 0, 8, .var 28⟩] [(19, 8)] [(addS (.var 25) (.var 24), 1, 0)] [] [] [] [1]

/-- **The bytecode's block is found** (5435): `κ`, and `malloc(384)` of the slots. Region 2 is the GOT slot. -/
def atK : Cut2 := tmpl 5435 [(.rbx, .var 21), (.rdx, .var 22), (.rax, .ptr 1 0), (.r14, .var 25), (.r13, .var 26)] (⟨2, 0, 8, .label "malloc"⟩ :: blkW) [(18, 40), (19, 8)] [] [(gotLabel "malloc", 2)] [] [] [1, 2] 5442

/-- **After `malloc`** (5442). -/
def atM : Cut2 := tmpl 5442 [(.rbx, .var 21), (.rax, .var 28), (.r15, .var 27), (.r14, .var 25), (.r13, .var 26)] []

/-- The registers of the slots' loop: R12 the slot, R14 its coordinate past the tag, RBP its place. -/
def slotR : List (Reg64 × Sym) := [(.rbx, .var 21), (.r15, .var 27), (.r13, .var 26), (.r12, .var 29), (.r14, .ptr 1 8), (.rbp, .var 30)]

/-- **A slot that is zero** (5448): region 1 the coordinate's tag. -/
def atZ : Cut2 := tmpl 5448 slotR [⟨1, 0, 8, .var 28⟩] [(18, 8)] [] [] [slotAt 272] [] [1]

/-- **A slot of a column of the bytecode** (5448): region 1 the coordinate, region 2 the column's address and length. -/
def atQ : Cut2 := tmpl 5448 slotR [⟨1, 0, 8, .lit 5⟩, ⟨1, 8, 8, .var 31⟩, ⟨2, 0, 8, .var 32⟩, ⟨2, 8, 8, .var 33⟩, fw 600 (.var 34), fw 1096 (.var 35)] [(18, 16), (19, 16)]
  [(addS (.var 34) (.bin .shl .W64 (.var 31) (.lit 4)), 2, 0)] [] [] [] [1, 2] 5464

/-- **After the call for a slot** (5464). -/
def atR : Cut2 := tmpl 5464 [(.rbx, .var 21), (.r15, .var 27), (.r13, .var 26), (.r12, .var 29), (.r14, .var 28), (.rbp, .var 30)] []

/-- **The slot's value is stored** (5469): region 1 the slot. -/
def atV : Cut2 := tmpl 5469 [(.rbx, .var 21), (.r15, .var 27), (.r13, .var 26), (.r12, .var 29), (.r14, .var 28), (.rbp, .ptr 1 0)] [fw 272 (.var 31), fw 280 (.var 32), fw 288 (.var 33)] [(18, 24)] [] [] [slotAt 272] [] [] 5482

/-- **After `__rust_alloc(384)`** (5482): `memcpy` of `w`. Region 1 is the GOT slot. -/
def atA : Cut2 := tmpl 5482 [(.rax, .var 19)] [⟨1, 0, 8, .label "memcpy"⟩, fw 592 (.var 20)] [(18, 8)] [] [(gotLabel "memcpy", 1)] [] [] [1] 5489

/-- **The share's sum starts** (5489). -/
def atT0 : Cut2 := tmpl 5489 [(.r13, .var 19)] [] [] [] [] [slotAt 208]

/-- **A term of the share** (5493): regions 2 and 3 the weight and the slot, RAX the offset, the sum at `208` and in RBX. -/
def atT : Cut2 := tmpl 5493 [(.r13, .var 21), (.rax, .var 24), (.rbx, .var 28)] (tableW ++ elem 2 0 30 ++ elem 3 0 36 ++ [fw 56 (.var 22), fw 208 (.var 26), fw 216 (.var 27)]) [(18, 16), (19, 24), (20, 24)] (pairA 16)
  [(".LCPI332_6", 1)] [alignFact 1 16, slotAt 208] [] [1, 2, 3]

/-- **A refused allocation**: of the slots (5988), of the weights' copy (5998). -/
def atX (i ret : Nat) : Cut2 := tmpl i [] [] [] [] [] [] [] [] ret

/-- **The loop over the rounds is set up** (5568). -/
def atE : Cut2 := tmpl 5568 [(.r13, .var 19)] [fw 56 (.var 20)]

end

end ProverAsm.Bus.X64.Balance.Share
