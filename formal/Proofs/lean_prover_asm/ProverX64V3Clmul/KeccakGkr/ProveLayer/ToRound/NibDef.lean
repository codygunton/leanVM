module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.MatDef
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.Addb

/-!
# The nibbles' tables of `RowMaps` in `prove_layer`, what its walks come to (x86-64)

From the matrices (`4427`) to the two calls of `free` (`4604`). Turn `t` of `32` copies the `24` matrices of the input byte `t` to `2432`, makes for each the images of the `32` nibbles at `49856`, and copies these
`768` bytes by way of `3008` to `11456 + 768 t`.

- `toRA`: the loop's head (`4439`); `toRB`: the copy; `toRC`: a matrix in RSI; `toRD`: its images in YMM0; `toRE`: they are stored; `toRF`, `toRG`: the two calls of `memcpy`; `toRH`: the next turn.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open Round

set_option Elab.async false

@[expose] public section

def raC : List Ct := [(".LCPI228_22", [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 0, 16, 32, 48, 64, 80, 96, 112, 128, 144, 160, 176, 192, 208, 224, 240]),
  (".LCPI228_23", [0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4, 0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4]), (".LCPI228_35", [1]), (".LCPI228_36", [2]), (".LCPI228_37", [4]), (".LCPI228_38", [8])]

/-- Eight times the byte `b`. -/
def by8 (b : Nat) : Nat := b * 0x0101010101010101

/-- The nibbles, low ones and then high ones, and the numbers of bits. -/
def nibW : List Nat := [0x0706050403020100, 0x0f0e0d0c0b0a0908, 0x7060504030201000, 0xf0e0d0c0b0a09080]
def popW : List Nat := [0x0302020102010100, 0x0403030203020201, 0x0302020102010100, 0x0403030203020201]

/-- The masks in registers. -/
def rR : List (RegMm × List Nat) := [(.mm9, nibW), (.mm10, [0x0706050403020100, 0x0f0e0d0c0b0a0908, 0, 0]), (.mm11, popW), (.mm12, List.replicate 4 (by8 1)), (.mm13, List.replicate 4 (by8 2)), (.mm14, List.replicate 4 (by8 4)),
  (.mm15, List.replicate 4 (by8 8))]

/-- … and the nibbles' mask. -/
def rR8 : List (RegMm × List Nat) := (.mm8, List.replicate 4 (by8 15)) :: rR

def rRM (l : List (RegMm × List Nat)) (S : SState) : Bool := l.all fun p ↦ (List.range 4).all fun j ↦ laneIs S p.1 j (· = .lit (p.2.getD j 0))
def rRV (l : List (RegMm × List Nat)) : List (RegMm × List Sym) := l.map fun p ↦ lnR p.1 (p.2.map .lit)

def toRA : To where
  stop := .at 4439
  regs := [(.r12, .lit 0), (.r13, .ptr 0 5328)]
  words := (0, 80, .reg .rax) :: (List.range 4).map fun j ↦ (0, 48 + 8 * j, .lit ([0x0706050403020100, 0x0f0e0d0c0b0a0908, 0, 0].getD j 0))
  fr := [(80, 88), (48, 80)]
  more := rRM rR

/-- The places of a turn's matrices. -/
def rbL : List Nat := [2448, 2480, 2512, 2544, 2576, 2608]

def sRB (t : Nat) : SState := sS (ctFx [(".LCPI228_39", [15])]) [] [] [(.r12, .lit t), (.r13, .ptr 0 (5328 + 192 * t))] [] [] (rRV rR) (ctW 1 [(".LCPI228_39", [15])]) (alF rbL)

def toRB (t : Nat) : To where
  stop := .at 4455
  regs := [(.r12, .lit t), (.r13, .ptr 0 (5328 + 192 * t)), (.rax, .lit 0)]
  words := (List.range 24).map fun o ↦ (0, 2448 + 8 * o, fL (5312 + 192 * t + 8 * o))
  fr := [(2448, 2640)]
  more := rRM rR8

def toRC (j : Nat) : To where
  stop := .at 4457
  regs := [(.rsi, fL (2432 + 8 * j)), (.rax, .lit (8 * j))] ++ same [.r12, .r13]
  more := rRM rR8

/-- The places of `vpaddb` in the net. -/
def netA : List Nat := [4487, 4494, 4501, 4508, 4522, 4529, 4543, 4554, 4559]

def rdC : List Ct := [(".LCPI228_29", List.replicate 32 16), (".LCPI228_30", List.replicate 32 32), (".LCPI228_31", List.replicate 32 64), (".LCPI228_32", List.replicate 32 128)]

/-- **The net**, from the matrix in RSI. -/
def sRD : SState := sS (ctFx rdC) [] [] [] [] [] (rRV rR8) (ctW 1 rdC) []

def toRD (ok : Nat → Sym → Bool) : To where
  stop := .at 4564
  regs := same [.rax, .r12, .r13]
  more S := rRM rR8 S && (List.range 4).all fun l ↦ laneIs S .mm0 l (ok l)

def sRE (j : Nat) : SState := sS [] [] [] [(.rax, .lit (8 * j))] [] [.mm0] (rRV rR8) [] []

def toRE (j : Nat) : To where
  stop := .at (if j = 23 then 4568 else 4455)
  regs := [(.rax, .lit (8 * (j + 1)))] ++ same [.r12, .r13]
  words := (List.range 4).map fun l ↦ (0, 49872 + 32 * j + 8 * l, .vreg .mm0 l)
  fr := [(49872 + 32 * j, 49872 + 32 * j + 32)]
  more := rRM rR8

def toRF (t : Nat) : To where
  stop := .call "memcpy" 4576
  rsp := 8
  regs := [(.rdi, .ptr 0 3024), (.rsi, .ptr 0 49872), (.rdx, .lit 768), (.r12, .lit t), (.r13, .ptr 0 (5328 + 192 * (t + 1))), (.r15, .ptr 0 3024), (.rbx, .label "memcpy")]

def toRG (t : Nat) : To where
  stop := .call "memcpy" 4583
  rsp := 8
  regs := [(.rdi, .ptr 0 (11472 + 768 * t)), (.rsi, .ptr 0 3024), (.rdx, .lit 768), (.r12, .lit t), (.r13, .ptr 0 (5328 + 192 * (t + 1)))]

def toRH (t : Nat) : To where
  stop := .at (if t = 31 then 4593 else 4439)
  regs := [(.r12, .lit (t + 1)), (.r13, .ptr 0 (5328 + 192 * (t + 1)))]
  more := rRM rR

/-- The third `memcpy`. -/
def toRI : To where
  stop := .call "memcpy" 4599
  rsp := 8
  regs := [(.rdi, .ptr 0 49872), (.rsi, .ptr 0 11472), (.rdx, .lit 24576), (.r12, .ptr 0 49872)]

def toRJ : To where
  stop := .call "free" 4602
  rsp := 8
  regs := [(.rdi, fL 64), (.rbx, .label "free"), (.r12, .reg .r12)]

def toRK : To where
  stop := .call "free" 4604
  rsp := 8
  regs := [(.rdi, fL 232), (.r12, .reg .r12)]

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound
