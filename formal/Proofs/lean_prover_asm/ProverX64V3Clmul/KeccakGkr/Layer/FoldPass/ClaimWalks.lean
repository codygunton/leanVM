module

public import ProverX64V3Clmul.KeccakGkr.Layer.FoldPass.Contract
public import ProverX64V3Clmul.KeccakGkr.SlotSlices.Bits
public import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.Contract
import ProverAsm.Heavy

/-!
# `Round::fold`'s pass closure: the states of its walks (x86-64)

Region 0 of each walk is the locals, `1472` bytes from the place of a call's return address, so `8` is RSP; the prologue's has the saved registers too. The walks are cut at
the calls, at each `div`, at the heads of the task, row and copy loops, and where `fold_row` starts.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.FoldPass

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.ProverSumsClosure12

@[expose] public section

def jt : List (Nat × Nat) := jumpTable code

/-- The cuts of the claim's body. -/
def cuts : List Nat := [33, 61, 72, 73, 79, 80, 81, 132, 137, 146, 147, 187, 188, 169, 170, 207, 208, 223, 224, 246, 247, 263, 264, 275, 430, 431, 450, 451, 467, 468, 482,
  829, 838, 859, 895, 896, 926, 927, 948, 1007, 1019, 1059, 46,
  -- the panics' blocks
  1034, 1068, 1074, 1080, 1086, 1092, 1098, 1104, 1110, 1117, 1119, 1125, 1130, 1135, 1138, 1142, 1147, 1150, 1155]

def ad (a b : Sym) : Sym := .bin .add .W64 a b
def fr (rs : List Nat) (ro : List Nat) (kn : List (Reg64 × Sym)) (lb : List (Label × Nat)) (al : List (Sym × Nat × Int)) : SState :=
  initRo ro (1472 :: rs) ((.rsp, .ptr 0 8) :: kn) lb [] al

/-- The entry: region 1 the environment. -/
def s0 : SState := initRo [1] [1528, 16] [(.rsp, .ptr 0 1520), (.rdi, .ptr 1 0)]

/-- The worker's slot. -/
def slotT : Sym := ad (.load 2 0 8) (.bin .shl .W64 (ad (.bin .mul .W64 (.load 3 0 8) (.load 2 8 8)) (.bin .mul .W64 (.bin .mul .W64 (.load 3 0 8) (.load 2 8 8)) (.lit 4))) (.lit 7))

def s14 : SState := fr [16, 24, 8, 24, 640] [1, 2, 3, 4] [(.rbx, .ptr 1 0), (.r14, .ptr 2 0)] [] [(ad (.reg .rax) (.label workerIdDtpoffLabel), 3, 0), (.load 1 8 8, 4, 0), (slotT, 5, 0)]
def s1019 : SState := fr [24, 16, 8, 8, 640] [1, 2, 3, 4] [(.rcx, .ptr 1 0), (.r14, .ptr 5 0)] [("calloc@GOTPCREL", 4)] [(.load 1 0 8, 2, 0), (.load 2 8 8, 3, 0)]
def s1041 : SState := fr [8, 640] [1] [(.r14, .ptr 2 0)] [("memset@GOTPCREL", 1)] []
def frS : SState := fr [] [] [] [] []
def s33 : SState := fr [80, 640] [1] [(.r14, .ptr 2 0), (.rbp, .ptr 1 0)] [] []
def s61 : SState := fr [8] [1] [] [] [(.load 0 192 8, 1, 0)]
def s81 : SState := fr [80, 8, 8, 64, 16, 24, 8] [1, 2, 3, 4, 5, 6, 7] [(.rbp, .ptr 1 0)] []
  [(.load 1 8 8, 2, 0), (.load 1 16 8, 3, 0), (.load 1 24 8, 4, 0), (.load 4 16 8, 5, 0), (.load 4 8 8, 6, 0), (.load 4 0 8, 7, 0)]
def s137 : SState := frS
def sEq : SState := fr [24] [1] [] [] [(.load 0 144 8, 1, 0)]
def s829 : SState := fr [8] [1] [] [] [(.load 0 136 8, 1, 0)]
def s838 : SState := fr [80] [1] [(.rbp, .ptr 1 0)] [] []
/-- The index of a task's weight, in bytes: three words an entry. -/
def eqIx : Sym := .bin .mul .W64 (ad (ad (.load 0 208 8) (.bin .mul .W64 (.load 3 0 8) (.reg .rbx))) (.bin .mul .W64 (ad (.load 0 208 8) (.bin .mul .W64 (.load 3 0 8) (.reg .rbx))) (.lit 2))) (.lit 8)
def s948 : SState := { fr [80, 24, 8, 24] [1, 2, 3, 4] [(.rbp, .ptr 1 0)] [] [(.load 1 56 8, 2, 0), (.load 1 64 8, 3, 0), (ad (.load 2 8 8) eqIx, 4, 0)] with
  bounds := [alignFactAt 0 600 16] }
def s978 : SState := fr [80, 8, 8, 8, 8] [1, 2, 3, 4, 5] [(.rbp, .ptr 1 0)] [("memcpy@GOTPCREL", 5)] [(.load 1 72 8, 2, 0), (.load 0 200 8, 3, 0), (.load 0 136 8, 4, 0)]
def s46 : SState := fr [8] [1] [] [("memcpy@GOTPCREL", 1)] []
def s1059 : SState := initRo [0] [56] [(.rsp, .ptr 0 (-1464))]

end

end ProverX64V3Clmul.KeccakGkr.Layer.FoldPass
