module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Verifier.KeccakWeightsOf

/-!
# `verifier::keccak::weights_of`: its cuts
-/

namespace ProverAsm.Verifier.X64.WeightsOf

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.KeccakWeightsOf (code)

set_option Elab.async false

@[expose] public section

/-- The frame below the return address. -/
abbrev fsz : Nat := 624

/-- The label regions: `malloc`'s GOT slot and the constants. -/
def labs : List (Label × Nat) :=
  [(gotLabel "malloc", 8), (".LCPI1159_0", 16), (".LCPI1159_1", 16), (".LCPI1159_2", 16), (".LCPI1159_3", 16), (".LCPI1159_4", 16),
    (".LCPI1159_5", 16), (".LCPI1159_6", 16), (".LCPI1159_7", 32), (".LCPI1159_8", 32), (".LCPI1159_9", 16)]

def w2 (r a b : Nat) : List Write := [⟨r, 0, 8, .lit a⟩, ⟨r, 8, 8, .lit b⟩]

def m1 : Nat := 0x1111111111111111
def m2 : Nat := 0x2222222222222222
def m4 : Nat := 0x4444444444444444
def m8 : Nat := 0x8888888888888888

/-- The label regions' words. -/
def labW : List Write := [⟨2, 0, 8, .label "malloc"⟩] ++ w2 3 m2 m1 ++ w2 4 0x0001020304050607 0x08090a0b0c0d0e0f ++ w2 5 0x0f0f0f0f0f0f0f0f 0x0f0f0f0f0f0f0f0f ++
  w2 6 0xe060a020c0408000 0xf070b030d0509010 ++ w2 7 0x0e060a020c040800 0x0f070b030d050901 ++ w2 8 m8 m2 ++ w2 9 m1 m4 ++
  w2 10 m4 m8 ++ [⟨10, 16, 8, .lit m2⟩, ⟨10, 24, 8, .lit m1⟩] ++ w2 11 m1 m2 ++ [⟨11, 16, 8, .lit m8⟩, ⟨11, 24, 8, .lit m4⟩] ++ w2 12 m8 m8

/-- The alignments that the code's loads need. -/
def alignW : List (Sym × Nat) := [alignFactAt 0 72 16, alignFactAt 3 0 16, alignFactAt 4 0 16, alignFactAt 5 0 16, alignFactAt 6 0 16, alignFactAt 7 0 16, alignFactAt 11 0 32]

/-- The read-only regions. -/
def roL : List Nat := (List.range 11).map (2 + ·)

def entry : Cut2 := Cut2.entry fsz [(5, 24)] labs labW 17 roL alignW

/-- The pushed callee-saved registers and the return address, in the frame. -/
def pushW : List Write :=
  [⟨0, 624, 8, .var 16⟩, ⟨0, 616, 8, .var 7⟩, ⟨0, 608, 8, .var 15⟩, ⟨0, 600, 8, .var 14⟩, ⟨0, 592, 8, .var 13⟩,
    ⟨0, 584, 8, .var 12⟩, ⟨0, 576, 8, .var 1⟩]

def rs0 : List (Nat × Nat) := [(17, 632), (5, 24)] ++ (List.range 11).map fun j ↦ (18 + j, ((labs[j]?).map (·.2)).getD 0)

def labsAt : List (Label × Nat) := labs.mapIdx fun j q ↦ (q.1, 2 + j)

def dirt : List (Nat × Nat × Nat) := [(0, 0, 624), (1, 0, 24)]

/-- The word at `o(%rsp)`. -/
abbrev fw (o : Nat) (v : Sym) : Write := ⟨0, o + 8, 8, v⟩

/-- A cut with the further regions `rs`, those of `ro` read-only and those of `born` in the new block. -/
def cut (i ret : Nat) (rs : List (Nat × Nat)) (ro born : List Nat) (regs : List (Reg64 × Sym)) (words : List Write) (vregs : List (RegMm × List Sym) := [])
    (al : List (Sym × Nat × Int) := []) : Cut2 where
  i := i
  rs := rs0 ++ rs
  regs := (.rsp, .ptr 0 8) :: regs
  vregs := vregs
  words := words ++ pushW ++ labW
  dirty := dirt
  labels := labsAt
  ro := roL ++ ro
  born := born
  bounds := alignW
  aliases := al
  ret := ret

/-- After `malloc`. -/
def pm : Cut2 := cut 17 726 [] [] [] [(.rax, .var 29), (.rbx, .ptr 1 0), (.r14, .var 8), (.rbp, .var 2), (.r12, .var 3)] [fw 136 (.var 4)]

/-- The zeros, eight scalars at a time. -/
def z8 : Cut2 := cut 26 0 [(41, 192)] [] [13] [(.rax, .ptr 13 0), (.rbx, .ptr 1 0), (.r13, .var 29), (.r14, .var 8), (.rbp, .var 2), (.r12, .var 3), (.rcx, .var 31), (.rdx, .var 32)]
  [fw 136 (.var 4)] [(.mm0, [.lit 0, .lit 0])]

/-- The zeros, one at a time. -/
def z1 : Cut2 := cut 54 0 [(41, 24)] [] [13] [(.rax, .var 33), (.r13, .var 29), (.r14, .var 8), (.rbp, .var 2), (.r12, .var 3), (.rcx, .var 31), (.rdx, .var 32)]
  [fw 136 (.var 4), fw 120 (.ptr 1 0)] [(.mm0, [.lit 0, .lit 0])] [(.bin .add .W64 (.var 33) (.var 31), 13, 0)]

/-- The last zero. -/
def tl : Cut2 := cut 61 0 [(41, 24)] [] [13] [(.rax, .ptr 13 0), (.r13, .var 29), (.r14, .var 8), (.rbp, .var 2), (.r12, .var 3)]
  [fw 136 (.var 4), fw 120 (.ptr 1 0)]

/-- The words that every later cut has. -/
def outerW : List Write := [fw 136 (.var 4), fw 120 (.ptr 1 0), fw 128 (.var 36), fw 176 (.var 29), fw 168 (.var 8)]

/-- The next word of `words`, at region 13. -/
def hd : Cut2 := cut 81 89 [(40, 24)] [13] [] [(.r12, .ptr 13 0), (.rdi, .var 35), (.r14, .var 8), (.r13, .var 29)] outerW

/-- The words of a scalar's stage. -/
def wordW : List Write := outerW ++ [fw 144 (.var 35), fw 152 (.var 40)]

/-- After the call of the window function. -/
def ac : Cut2 := cut 89 0 [] [] [] [(.rax, .var 43), (.rdx, .var 44), (.rbx, .var 34), (.r14, .var 8), (.r13, .var 29)] (wordW ++ [fw 64 (.var 30), fw 72 (.var 31)])

/-- To the next scalar. -/
def nx : Cut2 := cut 74 0 [] [] [] [(.r14, .var 8), (.r13, .var 29)] wordW

/-! ## A scalar and its windows -/

/-- `v & n`. -/
def an (v n : Nat) : Sym := .bin .and .W64 (.var v) (.lit n)

/-- The four lanes `a b c d` at `o(%rsp)`. -/
def yw (o : Nat) (a b c d : Sym) : List Write := [fw o a, fw (o + 8) b, fw (o + 16) c, fw (o + 24) d]

/-- After the reversal of the scalar's first two limbs: XMM0. -/
def rv : Cut2 := cut 119 0 [] [] [] [(.rbx, .var 34), (.r14, .var 8), (.r13, .var 29), (.rbp, .lit m4), (.r9, .lit m8)]
  (wordW ++ [fw 8 (.var 43), fw 160 (.var 45), fw 40 (an 30 m4), fw 16 (an 30 m8)] ++ yw 528 (an 30 m2) (an 30 m1) (an 30 m1) (an 30 m2))
  [(.mm0, [.var 50, .var 51]), (.mm6, [.var 30, .var 31]), (.mm5, [an 30 m2, an 30 m1]), (.mm2, [.lit m2, .lit m1])]

/-- The words of a scalar's windows: its limbs and their reversals, masked. -/
def winW : List Write :=
  wordW ++ [fw 160 (.var 45)] ++ yw 528 (an 30 m2) (an 30 m1) (an 30 m1) (an 30 m2) ++ yw 496 (an 55 m2) (an 55 m1) (an 55 m1) (an 55 m2) ++
    yw 464 (an 55 m1) (an 55 m2) (an 55 m2) (an 55 m1) ++ yw 432 (an 31 m4) (an 31 m4) (an 31 m4) (an 31 m4) ++ yw 400 (an 31 m8) (an 31 m8) (an 31 m8) (an 31 m8) ++
    yw 368 (an 30 m1) (an 30 m2) (an 30 m2) (an 30 m1) ++ yw 336 (an 30 m4) (an 30 m4) (an 30 m4) (an 30 m4) ++
    [fw 56 (an 50 m1), fw 48 (an 50 m2), fw 104 (an 50 m4), fw 112 (an 50 m8), fw 96 (an 51 m1), fw 88 (an 51 m2), fw 208 (an 51 m4), fw 256 (an 51 m8),
      fw 248 (an 34 m1), fw 240 (an 34 m2), fw 232 (an 34 m4), fw 224 (an 34 m8), fw 200 (an 52 m1), fw 192 (an 52 m2), fw 184 (an 52 m4), fw 216 (an 52 m8)]

def mm7V : RegMm × List Sym := (.mm7, [an 30 m8, an 30 m8, an 30 m8, an 30 m8])

/-- The next window, at region 13. -/
def wh : Cut2 := cut 220 0 [(42, 32)] [13] [] [(.r14, .var 8), (.r13, .var 29)] (winW ++ [fw 8 (.ptr 13 0)]) [mm7V]

/-- The words of a window's bits. -/
def bitW : List Write := winW ++ [fw 8 (.ptr 13 0), fw 264 (.var 47)]

/-- The next bit `z` (RCX) of the window. -/
def bh : Cut2 := cut 228 721 [(42, 32)] [13] [] [(.r14, .var 8), (.rcx, .var 46)] bitW [mm7V]

/-- The bit's power of `x` in RAX, its index in RDI. -/
def mt : Cut2 := cut 242 0 [(42, 32)] [13] [] [(.rax, .var 48), (.rdi, .var 49)] (bitW ++ [fw 40 (.var 54)]) [mm7V]

/-- The power reversed in R14. -/
def rt : Cut2 := cut 263 0 [(42, 32)] [13] [] [(.r14, .var 53), (.rdi, .var 49)] (bitW ++ [fw 40 (.var 54)]) [mm7V, (.mm0, [.var 48, .lit 0])]

/-- The words of a bit's products. -/
def prodWs : List Write :=
  bitW ++ [fw 40 (.var 54), fw 328 (.var 49), fw 320 (.var 72), fw 312 (.bin .or .W64 (an 73 m2) (an 77 m1)), fw 64 (.var 74), fw 280 (an 53 m1), fw 16 (an 53 m1), fw 288 (an 53 m2),
    fw 24 (an 53 m2), fw 32 (an 53 m2), fw 296 (an 53 m2), fw 304 (an 53 m8)]

def prodR : List (Reg64 × Sym) := [(.r14, an 53 m4), (.r9, an 53 m1), (.r11, an 53 m1), (.r15, .var 29)]

def lowV : List (RegMm × List Sym) := [mm7V, (.mm0, [an 64 m1, an 65 m2, an 66 m8, an 67 m4]), (.mm1, [an 68 m1, an 69 m2, an 70 m8, an 71 m4])]

/-- The products done, before the reversal of two high words. -/
def md : Cut2 := cut 553 0 [(42, 32)] [13] [] prodR prodWs
  (lowV ++ [(.mm3, [.var 60, .var 61]), (.mm2, [.var 62, .var 63]), (.mm4, [.lit 0x0001020304050607, .lit 0x08090a0b0c0d0e0f])])

/-- Their bytes swapped. -/
def sb : Cut2 := cut 557 0 [(42, 32)] [13] [] prodR prodWs (lowV ++ [(.mm2, [.var 75, .var 76])])

/-- The address of the output scalar. -/
def outS : Sym := .bin .add .W64 (.var 29) (.bin .mul .W64 (.bin .add .W64 (.var 49) (.bin .mul .W64 (.var 49) (.lit 2))) (.lit 8))

/-- Reversed. -/
def rd : Cut2 := cut 566 0 [(42, 32), (41, 24)] [13] [14] prodR prodWs (lowV ++ [(.mm2, [.var 80, .var 81]), (.mm3, [.var 82, .var 83])]) [(outS, 14, 0)]

def cuts : List Nat := [17, 26, 54, 61, 74, 81, 89, 119, 220, 228, 242, 263, 553, 557, 566]

end

end ProverAsm.Verifier.X64.WeightsOf
