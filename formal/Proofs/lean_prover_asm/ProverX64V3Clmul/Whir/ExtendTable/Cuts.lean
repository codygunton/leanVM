module

public import ProverX64V3Clmul.Whir.Open.HeapWalk.Kit
public import Bridge.ProverX64V3Clmul.Code.Whir.BasisExtendTable
public import ProverAsm.Field.F192Lanes
public meta import ProverX64V3Clmul.Whir.Open.HeapWalk.Kit
public meta import Bridge.ProverX64V3Clmul.Code.Whir.BasisExtendTable
public meta import ProverAsm.Field.F192Lanes

/-!
# `stack_open::basis::extend_table`: the cuts

The frame (region `0`) has 128 bytes: the callee's return slot, the code's 72 bytes from `8` on, the six saved registers from `80` on. Regions `1` and `2` are the reduction's table and the element
one. Then the factor (read only, at the loop's head), the `Vec`, and the elements that are written.

Ghosts: `5` the `Vec`, `4` the factors, `3` their number; `18`, `34` the constants' places; `20` to `22` the `Vec`'s capacity, buffer and first length. In the loop over the factors: `24` the length,
`25` the first length in bytes, `26` to `28` the spilled words, `30` the factor's place, `31`, `32` its two first bytes, `33`, `35`, `36` its limbs. `40` the place of a zero, `41` a length, `42`, `43`
counts. In a loop over the elements: `45` to `49` its registers, `50`, `51` the places of the two elements; `60` to `62` the element's limbs, `63` to `68` the product's coefficients, `69` its last limb.

The cuts: `c0` the entry, `c287` after the reservation, `c20` there is room; `c50` a factor, `c84`, `c107`, `c116` the zeros, `c120` the longer list; `c143`, `c159`, `c187` an element by an `eq`
factor, `c220` by a set bit, `c243` by a clear bit; `c46` the next factor, `c271` the end. `250`, `295`, `303`, `308`, `310` are not reached.
-/

namespace ProverX64V3Clmul.Whir.ExtendTable

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverAsm.Field.Lanes (tab0 tab1 tabV)

set_option Elab.async false

@[expose] public section

/-- The constants' words, and the return address. -/
def tabW : List Write := [⟨0, 128, 8, .var 16⟩, ⟨1, 0, 8, .lit tab0⟩, ⟨1, 8, 8, .lit tab1⟩, ⟨2, 0, 8, .lit 1⟩, ⟨2, 8, 8, .lit 0⟩]

def L0 : Lay where
  F := 128
  ro := [(18, 16), (34, 16)]
  labs := [(".LCPI656_0", 1), (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.51", 2)]
  words := tabW

/-- From the pushes on: the saved registers. -/
def L : Lay where
  F := 128
  ro := [(18, 16), (34, 16)]
  labs := [(".LCPI656_0", 1), (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.51", 2)]
  words := tabW ++ [⟨0, 120, 8, .var 7⟩, ⟨0, 112, 8, .var 15⟩, ⟨0, 104, 8, .var 14⟩, ⟨0, 96, 8, .var 13⟩, ⟨0, 88, 8, .var 12⟩, ⟨0, 80, 8, .var 1⟩]

/-- The `Vec`'s capacity and buffer, in region `r`. -/
def vW (r : Nat) : List Write := [⟨r, 0, 8, .var 20⟩, ⟨r, 8, 8, .var 21⟩]

def c0 : Cut2 := L0.cut 0 [] [] [(5, 24)] [(.rsp, .ptr 0 128), (.rdx, .var 3), (.rsi, .var 4), (.rdi, .var 5), (.rbx, .var 1), (.rbp, .var 7), (.r12, .var 12), (.r13, .var 13), (.r14, .var 14),
  (.r15, .var 15)] (⟨3, 16, 8, .var 22⟩ :: vW 3) (aliases := [(.var 5, 3, 0)]) (ret := 287)

def c287 : Cut2 := L.cut 287 [] [] [(5, 24)] [(.rsp, .ptr 0 8), (.r14, .var 5), (.r15, .var 4), (.r12, .var 3)] (⟨3, 16, 8, .var 22⟩ :: ⟨0, 8, 8, .var 22⟩ :: vW 3) (aliases := [(.var 5, 3, 0)])

/-- The place of element `22`. -/
def place (n : Nat) : Sym := .bin .add .W64 (.var 21) (.bin .mul .W64 (.bin .add .W64 (.var n) (.bin .mul .W64 (.var n) (.lit 2))) (.lit 8))

def c20 : Cut2 := L.cut 20 [] [] [(5, 24), (40, 24)] [(.rsp, .ptr 0 8), (.rdi, .var 5), (.rsi, .var 4), (.r12, .var 3), (.rbx, .var 22)] (⟨0, 8, 8, .var 22⟩ :: vW 3)
  (aliases := [(.var 5, 3, 0), (place 22, 4, 0)])

/-- The frame's words in the loop over the factors. -/
def fW : List Write := [⟨0, 8, 8, .var 22⟩, ⟨0, 48, 8, .var 26⟩, ⟨0, 40, 8, .var 27⟩, ⟨0, 32, 8, .var 28⟩]

def zV : List (RegMm × List Sym) := [(.mm8, [.lit 0, .lit 0]), (.mm9, tabV)]

def regsF : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rdi, .var 5), (.rsi, .var 30), (.rbp, .var 25)]

/-- **A factor.** -/
def c50 : Cut2 := L.cut 50 [(30, 32)] [] [(5, 24)] (regsF ++ [(.rbx, .var 24)]) (fW ++ vW 4) zV (aliases := [(.var 5, 4, 0), (.var 30, 3, 0)])

/-- The factor, too. -/
def regsP : List (Reg64 × Sym) := regsF ++ [(.r15, .var 24), (.r13, .var 31), (.r10, .var 32), (.rdx, .var 36)]
def pV : List (RegMm × List Sym) := zV ++ [(.mm10, [.var 33, .var 35])]

/-- **Eight zeros.** -/
def c84 : Cut2 := L.cut 84 [] [] [(5, 24), (40, 192)] (regsP ++ [(.rbx, .var 24), (.r12, .var 44), (.rax, .var 40), (.r8, .var 42), (.rcx, .var 43)]) (fW ++ vW 3) pV
  (aliases := [(.var 5, 3, 0), (.var 40, 4, 0)])

/-- **One zero.** -/
def c107 : Cut2 := L.cut 107 [] [] [(5, 24), (40, 24)] (regsP ++ [(.rbx, .var 24), (.r12, .var 44), (.rax, .var 40), (.rcx, .var 43)]) (fW ++ vW 3) pV
  (aliases := [(.var 5, 3, 0), (.var 40, 4, 0)])

/-- **The last zero.** -/
def c116 : Cut2 := L.cut 116 [] [] [(5, 24), (40, 24)] (regsP ++ [(.rbx, .var 41), (.rax, .var 40)]) (fW ++ vW 3) pV (aliases := [(.var 5, 3, 0), (.var 40, 4, 0)])

/-- **The list has twice the table.** -/
def c120 : Cut2 := L.cut 120 [] [] [(5, 24)] (regsP ++ [(.rbx, .var 41)]) (fW ++ vW 3) pV (aliases := [(.var 5, 3, 0)])

/-- The new length. -/
def lW : List Write := [⟨3, 16, 8, .var 41⟩]

/-- The registers of a loop over the elements. -/
def regsE : List (Reg64 × Sym) := regsF ++ [(.r15, .var 24), (.rbx, .var 41)]

def xo (a b : Sym) : Sym := .bin .xor .W64 a b

/-- `p`'s sums. -/
def sumV : List (RegMm × List Sym) :=
  [(.mm0, [.var 36, xo (.var 35) (.var 33)]), (.mm1, [xo (.var 33) (.var 36), xo (.var 35) (.var 36)])]

def key (a b : Nat) : Sym := .bin .add .W64 (.var a) (.var b)

/-- The two elements' places, `o` bytes before the loop's. -/
def elA (o : Nat) : List (Sym × Nat × Int) := [(.var 5, 3, 0), (key 45 25, 4, o), (key 45 46, 5, o)]

/-- **An element by an `eq` factor.** -/
def c143 : Cut2 := L.cut 143 [] [] [(5, 24), (50, 24), (51, 24)] (regsE ++ [(.r8, .var 45), (.r10, .var 46), (.rcx, .var 47), (.rax, .var 48), (.rdx, .var 49)]) (lW ++ fW ++ vW 3) (pV ++ sumV) (elA 16)

/-- The element's limbs and the third coefficient. -/
def regsM : List (Reg64 × Sym) := [(.r8, .var 45), (.r10, .var 46), (.rcx, .var 47), (.rax, .bin .add .W64 (.var 48) (.lit 1)), (.rdx, .var 49), (.r11, .var 62)]

def cl (a b : Nat) : Sym := .bin .clmul .W64 (.var a) (.var b)
def ch (a b : Nat) : Sym := .bin .clmulhi .W64 (.var a) (.var b)

/-- The third coefficient is made. -/
def c159 : Cut2 := L.cut 159 [] [] [(5, 24), (50, 24), (51, 24)] (regsE ++ regsM) (lW ++ fW ++ vW 3)
  (pV ++ sumV ++ [(.mm2, [.var 60, .var 61]), (.mm3, [xo (.var 62) (.var 60), xo (.var 62) (.var 61)]), (.mm4, [cl 60 33, ch 60 33]), (.mm6, [cl 61 35, ch 61 35]), (.mm5, [.var 63, .var 64])]) (elA 16)

/-- The element's first limb is still in its place. -/
def c159' : Cut2 := { c159 with words := ⟨4, 0, 8, .var 60⟩ :: c159.words }

/-- All coefficients are made. -/
def c187 : Cut2 := L.cut 187 [] [] [(5, 24), (50, 24), (51, 24)] (regsE ++ regsM ++ [(.r9, .var 24), (.r12, .var 69)]) (lW ++ fW ++ vW 3)
  (pV ++ sumV ++ [(.mm2, [.var 60, .var 61]), (.mm5, [.var 65, .var 66]), (.mm3, [.var 67, .var 68])]) (elA 16)

/-- **An element by a set bit.** -/
def c220 : Cut2 := L.cut 220 [] [] [(5, 24), (50, 24), (51, 24)] (regsE ++ [(.r8, .var 45), (.r10, .var 46), (.rcx, .var 47), (.rax, .var 48), (.r9, .var 49)]) (lW ++ fW ++ vW 3) zV (elA 0)

/-- **An element by a clear bit.** -/
def c243 : Cut2 := L.cut 243 [] [] [(5, 24)] (regsE ++ [(.rcx, .var 48), (.rax, .var 49)]) (lW ++ fW ++ vW 3) zV [(.var 5, 3, 0)]

/-- **The next factor.** -/
def c46 : Cut2 := L.cut 46 [] [] [(5, 24)] (regsF ++ [(.rbx, .var 41)]) (lW ++ fW ++ vW 3) zV [(.var 5, 3, 0)]

def c271 : Cut2 := L.cut 271 [] [] [(5, 24)] [(.rsp, .ptr 0 8)] (lW ++ vW 3)

/-- The aligned load of the reduction's table. -/
def c20' : Cut2 := { c20 with bounds := [alignFact 1 16] }

def cuts : List Nat := [20, 46, 50, 84, 107, 116, 120, 143, 159, 187, 220, 243, 250, 271, 295, 303, 308, 310]

end

end ProverX64V3Clmul.Whir.ExtendTable
