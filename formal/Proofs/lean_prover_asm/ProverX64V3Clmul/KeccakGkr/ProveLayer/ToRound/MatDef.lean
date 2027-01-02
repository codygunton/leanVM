module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.ImgWalk
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.Net

/-!
# The matrices of `RowMaps` in `prove_layer`, what its walks come to (x86-64)

From the reduced images (`4054`) to the nibbles' tables (`4427`). Turn `t` of `32` makes the `24` matrices of the input byte `t`, `8` bytes each, at `11456`, and copies them to `5312 + 192 t`.

- `toQA`: the loop's head (`4081`), its masks in the frame and in registers; `sQB`, `toQB`: the matrices of one input byte; `sQC`, `toQC`: their copy.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open Round

set_option Elab.async false

@[expose] public section

def b8 (n : Nat) : List UInt8 := UInt8.ofNat n :: List.replicate 7 0

/-- The masks that the loop's head reads. -/
def qaC : List Ct := [(".LCPI228_5", b8 3), (".LCPI228_6", b8 56), (".LCPI228_7", b8 6), (".LCPI228_8", b8 64), (".LCPI228_1", b8 5), (".LCPI228_9", b8 32), (".LCPI228_10", b8 4), (".LCPI228_11", b8 16),
  (".LCPI228_2", b8 8), (".LCPI228_12", b8 2), (".LCPI228_13", b8 1), (".LCPI228_20", b8 7)]

/-- The masks in the frame: a place, and the word that is there four times. -/
def qM : List (Nat × Nat) := [(928, 3), (864, 6), (1216, 5), (32, 4), (384, 16), (1472, 7), (896, 56), (96, 8), (352, 64), (192, 32), (64, 1), (160, 2)]

/-- The masks in registers. -/
def qR : List (RegMm × Nat) := [(.mm7, 56), (.mm6, 64), (.mm8, 32), (.mm10, 8), (.mm14, 2), (.mm12, 1)]

/-- The places of the masks, and those that a turn and its copy move. -/
def qaL : List Nat := [48, 80, 112, 176, 208, 368, 400, 880, 912, 944, 1232, 1488]
def qbL : List Nat := [272, 496, 528, 624, 720, 752] ++ qaL
def qcL : List Nat := [49904, 49936, 49968, 50000, 50032]

def qRM (S : SState) : Bool := qR.all fun p ↦ (List.range 4).all fun j ↦ laneIs S p.1 j (· = .lit p.2)

/-- The words of the masks in the frame. -/
def qW : List (Nat × Nat) := qM.flatMap fun p ↦ (List.range 4).map fun j ↦ (p.1 + 16 + 8 * j, p.2)

def toQA : To where
  stop := .at 4081
  regs := [(.r9, .lit 0)] ++ same [.rax, .r8, .r14]
  words := (0, 248, .reg .r15) :: qW.map fun p ↦ (0, p.1, .lit p.2)
  fr := (248, 256) :: qM.map fun p ↦ (p.1 + 16, p.1 + 48)
  more := qRM

/-- The masks that a turn reads. -/
def qbC : List Ct := [(".LCPI228_0", b8 0 ++ b8 1 ++ b8 2 ++ b8 3), (".LCPI228_14", (List.replicate 4 [0, 0, 0, 0, 0, 0, 255, 0]).flatten), (".LCPI228_15", (List.replicate 4 [0, 0, 0, 0, 0, 255, 0, 0]).flatten),
  (".LCPI228_16", (List.replicate 4 [0, 0, 0, 0, 255, 0, 0, 0]).flatten), (".LCPI228_17", (List.replicate 4 [0, 0, 0, 255, 0, 0, 0, 0]).flatten), (".LCPI228_18", (List.replicate 4 [0, 0, 255, 0, 0, 0, 0, 0]).flatten),
  (".LCPI228_19", (List.replicate 4 [0, 255, 0, 0, 0, 0, 0, 0]).flatten), (".LCPI228_34", b8 255)]

/-- **An input byte.** Region `9` is the images from the byte's first on. -/
def sQB : SState := sS (ctFx qbC) [] [4160] [(.r8, .ptr 0 11472)] [(sA (.reg .rax) (.bin .shl .W64 (.reg .r9) (.lit 6)), 9, 0)] [] (qR.map fun p ↦ lnR p.1 (List.replicate 4 (.lit p.2)))
  (ctW 1 qbC ++ qW.map fun p ↦ ⟨0, p.1, 8, .lit p.2⟩) (alF qbL ++ [alignFact 1 32])

/-- Bit `b` of matrix `o`, as a bit of an image's word. -/
def qbF (o b : Nat) : SlotSlices.Bit := (.load 9 (2048 * ((8 * o + (7 - b / 8)) / 64) + 8 * (b % 8)) 8, (8 * o + (7 - b / 8)) % 64)

def toQB : To where
  stop := .at 4405
  regs := [(.r8, .ptr 0 11472)] ++ same [.rax, .r9, .r14]
  fr := [(272, 304), (496, 560), (624, 656), (720, 784), (11472, 11664)]
  more S := qRM S && (List.range 24).all fun o ↦ bitsAt S 0 (11472 + 8 * o) (qbF o)

/-- **The copy of input byte `t`'s matrices.** -/
def sQC (t : Nat) : SState := sS [] [] [] [(.r9, .lit t)] [] [] (qR.map fun p ↦ lnR p.1 (List.replicate 4 (.lit p.2))) [] (alF qcL)

def toQC (t : Nat) : To where
  stop := .at (if t = 31 then 4427 else 4081)
  regs := [(.r9, .lit (t + 1))] ++ same [.rax, .r8, .r14]
  words := (List.range 24).map fun o ↦ (0, 5328 + 192 * t + 8 * o, fL (11456 + 8 * o))
  fr := [(5328 + 192 * t, 5328 + 192 * t + 192), (49904, 50064)]
  more := qRM

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound
