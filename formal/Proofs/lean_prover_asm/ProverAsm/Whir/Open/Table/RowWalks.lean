module

public import ProverAsm.Whir.Open.Table.Walks
public meta import ProverAsm.Whir.Open.Table.Walks
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Whir.StackOpenOpenBatchMixedWhirStacked

/-!
# The table of the basis: the walks of its loops (x86-64)

Directives 3658 to 3542.

- `pA`: a row starts. `pB`: an element of a claim. `pC`: the ring's factor of the row, 0 or not. `pH`: the row ends.
- `pD0`, `pD1`, `pD2`: the ring's element `w`, whose bit is in the first, second or third word: the product of the basis element and the factor. `pE`, `pF`: its second and its third word. `pG`: the element is stored.
- `pU`, `pV`, `pW`: one set bit of the product's first, second or third word; its weight is added.
-/

namespace ProverAsm.Whir.Open.Table

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open.RingTerms
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked (code)

set_option Elab.async false

@[expose] public section

/-- The jumps of the loops. -/
def jr : List (Nat × Nat) := [(3657, 3542), (3660, 3680), (3669, 4272), (3679, 3664), (3684, 3646), (3686, 3695), (3694, 3646), (3702, 4272), (3712, 3688), (3718, 3847), (3721, 3851), (3736, 3748), (3747, 3688), (3788, 3798), (3797, 3790), (3802, 3812), (3811, 3804), (3828, 3738), (3839, 3832), (3840, 3740)]

def cutr : List Nat := [3542, 3658, 3664, 3680, 3688, 3740, 3748, 3790, 3798, 3804, 3812, 3832, 3847, 3851, 4272]

/-- The address of element `x`, of 24 bytes, of the buffer `p`. -/
def elemOf (p x : Sym) : Sym := .bin .add .W64 p (.bin .mul .W64 (.bin .add .W64 x (.bin .mul .W64 x (.lit 2))) (.lit 8))

/-- **3658**: a row starts. -/
def pA : Cut2 := { tmpl 3658 [(.rax, .var 18)] [] with vregs := [(.mm0, [.lit 0, .lit 0])] }

/-- **3664**: claim 21 of the row 25. Region 1 is the lanes' factor, region 2 the element. -/
def pB : Cut2 := { tmpl 3664 [(.rax, .var 20), (.rcx, .var 21), (.r8, .var 22), (.r9, .var 23), (.r10, .var 24), (.r11, .var 25), (.r14, .var 26)]
  [fw 192 (.lit 6), ⟨1, 0, 8, .var 27⟩, ⟨1, 8, 8, .var 28⟩, ⟨1, 16, 8, .var 29⟩] [(18, 24), (19, 24)] 0 [] [1] with
  aliases := [(elemOf (.var 24) (.bin .add .W64 (.var 25) (.bin .shl .W64 (.var 21) (.lit 6))), 1, 0), (.bin .add .W64 (.var 26) (.var 20), 2, 0)]
  vregs := [(.mm0, [.lit 0, .lit 0])] }

/-- **3680**: the claims of the row are done. Region 1 is the ring's factor, region 2 the ring. -/
def pC : Cut2 := { tmpl 3680 [(.rbx, .var 20), (.r9, .var 21), (.r10, .var 22), (.r11, .var 23), (.r14, .var 24)]
  [fw 24 (.lit 1), fw 192 (.lit 6), fw 18064 (.var 25), fw 64 (.var 26), fw 96 (.var 27), fw 40 (.var 28), ⟨1, 0, 8, .var 29⟩, ⟨1, 8, 8, .var 30⟩, ⟨1, 16, 8, .var 31⟩, ⟨2, 112, 8, .var 32⟩] [(18, 24), (19, 120)] 0 [] [1, 2] with
  aliases := [(elemOf (.var 22) (.bin .add .W64 (.var 23) (.bin .shl .W64 (.var 25) (.lit 6))), 1, 0), (.var 26, 2, 0)]
  vregs := [(.mm0, [.lit 0, .lit 0])] }

/-- **3748**: element 20 of the ring, its bit in word `j`. Region 1 is the reduction's table. -/
def pD (j : Nat) : Cut2 := { tmpl 3748 [(.rax, .var 19), (.rcx, .var 20), (.rdi, .var 21), (.r8, .var 22), (.r11, .var 23), (.r12, .lit 1)] [⟨1, 0, 8, .var 24⟩, ⟨1, 8, 8, .var 25⟩] [] 0 [(".LCPI648_0", 1)] [1] with
  rs := [(17, 18072), (18, 16)]
  vregs := [(.mm0, [.lit 0, .lit 0]), (.mm1, [.var 26, .var 27]), (.mm2, [.var 28, .bin .xor .W64 (.var 27) (.var 26)]), (.mm3, [.bin .xor .W64 (.var 28) (.var 26), .bin .xor .W64 (.var 28) (.var 27)])]
  aliases := [(.bin .add .W64 (.ptr 0 8) (.bin .mul .W64 (.bin .shr .W64 (.var 20) (.lit 6)) (.lit 8)), 0, 8 + 8 * (j : Int))]
  bounds := [alignFactAt 0 648 16, alignFactAt 1 0 16] }

/-- **3790**, **3804**, **3832**: a set bit of the word 19. Region 1 is its weight, at `d` from the word's weights. -/
def pBit (i : Nat) (d : Int) : Cut2 := { tmpl i [(.r10, .var 19), (.r11, .var 20), (.rdx, .var 21), (.r9, .var 22), (.r14, .var 23)] [⟨1, 0, 8, .var 24⟩, ⟨1, 8, 8, .var 25⟩, ⟨1, 16, 8, .var 26⟩] [(18, 24)] 0 [] [1] with
  aliases := [(elemOf (.var 20) (.un .ctz .W64 (.var 19)), 1, d)]
  vregs := [(.mm0, [.var 27, .var 28]), (.mm1, [.var 29, .var 30]), (.mm2, [.var 31, .var 32]), (.mm3, [.var 33, .var 34]), (.mm4, [.var 35, .var 36]), (.mm5, [.var 37, .var 38]), (.mm6, [.var 39, .var 40]), (.mm7, [.var 41, .var 42])] }
def pU : Cut2 := pBit 3790 0
def pV : Cut2 := pBit 3804 (-1536)
def pW : Cut2 := pBit 3832 (-3072)

/-- **3798**: the first word is done. -/
def pE : Cut2 := { tmpl 3798 [] [⟨1, 0, 8, .var 19⟩, ⟨1, 8, 8, .var 20⟩] [] 0 [(".LCPI648_0", 1)] [1] with
  rs := [(17, 18072), (18, 16)]
  vregs := [(.mm7, [.var 21, .var 22]), (.mm0, [.var 23, .var 24]), (.mm1, [.var 25, .var 26]), (.mm2, [.var 27, .var 28]), (.mm3, [.var 29, .var 30]), (.mm4, [.var 31, .var 32]), (.mm5, [.var 33, .var 34]), (.mm6, [.var 35, .var 36])]
  bounds := [alignFactAt 1 0 16] }

/-- **3812**: the second word is done. -/
def pF : Cut2 := { tmpl 3812 [] [fw 16 (.var 18)] with
  vregs := [(.mm3, [.var 19, .var 20]), (.mm4, [.var 21, .var 22]), (.mm5, [.var 23, .var 24]), (.mm6, [.var 25, .var 26]), (.mm7, [.var 27, .var 28]), (.mm0, [.var 29, .var 30]), (.mm1, [.var 31, .var 32]), (.mm2, [.var 33, .var 34])] }

/-- **3740**: the element is stored, in region 1. -/
def pG : Cut2 := { tmpl 3740 [(.rax, .var 19), (.rcx, .var 20), (.rdi, .var 21), (.rdx, .var 22), (.r9, .var 23), (.r14, .var 24)] [] [(18, 24)] with
  aliases := [(.bin .add .W64 (.var 21) (.var 19), 1, 0)]
  vregs := [(.mm0, [.var 25, .var 26]), (.mm1, [.var 27, .var 28]), (.mm2, [.var 29, .var 30]), (.mm3, [.var 31, .var 32])] }

/-- **3688**: the row ends. -/
def pH : Cut2 := { tmpl 3688 [(.rbp, .lit 0), (.r8, .var 18)]
  [fw 24 (.lit 1), fw 32 (.var 19), fw 56 (.var 20), fw 128 (.var 21), fw 168 (.var 22), fw 96 (.var 23), fw 88 (.var 24), fw 72 (.var 25), fw 18064 (.var 26), fw 152 (.var 27)] with
  vregs := [(.mm0, [.lit 0, .lit 0])] }

sym_walk tA := run code jr cutr pA.i pA.S
sym_walk tB := run code jr cutr pB.i pB.S
sym_walk tC := run code jr cutr pC.i pC.S
sym_walk tD0 := run code jr cutr (pD 0).i (pD 0).S
sym_walk tD1 := run code jr cutr (pD 1).i (pD 1).S
sym_walk tD2 := run code jr cutr (pD 2).i (pD 2).S
sym_walk tU := run code jr cutr pU.i pU.S
sym_walk tV := run code jr cutr pV.i pV.S
sym_walk tW := run code jr cutr pW.i pW.S
sym_walk tE := run code jr cutr pE.i pE.S
sym_walk tF := run code jr cutr pF.i pF.S
sym_walk tG := run code jr cutr pG.i pG.S
sym_walk tH := run code jr cutr pH.i pH.S

end

end ProverAsm.Whir.Open.Table
