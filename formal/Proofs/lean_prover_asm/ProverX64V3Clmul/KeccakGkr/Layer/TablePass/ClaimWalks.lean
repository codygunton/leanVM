module

public import ProverX64V3Clmul.KeccakGkr.Layer.TablePass.Contract
public import ProverX64V3Clmul.KeccakGkr.SlotSlices.Bits
public import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.Contract
import ProverAsm.Heavy

/-!
# `Layer::table`'s pass closure: the states of its walks (x86-64)

Region 0 of each walk is the locals, `1416` bytes from the place of a call's return address, so `8` is RSP. The entry's first walk has the saved registers alone, as the code
then aligns RSP. The walks are cut at the calls, at each `div`, at the heads of the task, block, extent and copy loops, where `RowMaps::rows` starts and ends, and at the
panics' blocks.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.TablePass

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

@[expose] public section

def claimJt : List (Nat × Nat) := jumpTable ProverSumsClosure1.code

/-- The cuts of the claim's body. -/
def cuts : List Nat := [8, 10, 37, 64, 76, 77, 84, 85, 87, 100, 123, 140, 164, 177, 189, 191, 469, 478, 498, 534, 535, 565, 566, 587, 616, 637, 645, 59, 48, 657, 669, 700, 704, 719, 723,
  -- the panics' blocks
  690, 732, 738, 744, 750, 756, 762, 768, 775, 777, 783, 789, 794, 797, 801, 806, 811, 815]

def add2 (a b : Sym) : Sym := .bin .add .W64 a b
def fr (rs : List Nat) (ro : List Nat) (kn : List (Reg64 × Sym)) (lb : List (Label × Nat)) (al : List (Sym × Nat × Int)) : SState :=
  initRo ro (1416 :: rs) ((.rsp, .ptr 0 8) :: kn) lb [] al

def frS : SState := fr [] [] [] [] []

/-- The entry, and the alignment of RSP. -/
def s0 : SState := initRo [] [56] [(.rsp, .ptr 0 48)]
def s8 : SState := initRo [] []
def s10 : SState := fr [16] [1] [(.rdi, .ptr 1 0)] [] []

/-- The worker's slot. -/
def slotT : Sym := add2 (.load 2 0 8) (.bin .shl .W64 (add2 (.bin .mul .W64 (.load 3 0 8) (.load 2 8 8)) (.bin .mul .W64 (.bin .mul .W64 (.load 3 0 8) (.load 2 8 8)) (.lit 4))) (.lit 7))
def s16 : SState := fr [16, 24, 8, 24, 640] [1, 2, 3, 4] [(.rbx, .ptr 1 0), (.r14, .ptr 2 0)] []
  [(add2 (.reg .rax) (.label workerIdDtpoffLabel), 3, 0), (.load 1 8 8, 4, 0), (slotT, 5, 0)]
/-- An empty slot, and the slot once its block is there. -/
def s657 : SState := fr [24, 16, 8, 8, 1, 8, 640] [1, 2, 3, 4, 5, 6] [(.rcx, .ptr 1 0), (.r14, .ptr 7 0)] []
  [(.load 1 0 8, 2, 0), (.load 2 0 8, 3, 0), (.load 2 8 8, 4, 0), (.load 3 0 8, 5, 0), (.label "calloc@GOTPCREL", 6, 0)]
def s700 : SState := fr [8, 640] [1] [(.r14, .ptr 2 0)] [] [(.label "memset@GOTPCREL", 1, 0)]
def s37 : SState := fr [80, 640] [1] [(.rbx, .ptr 1 0), (.r14, .ptr 2 0)] [] []
def s64 : SState := fr [8] [1] [] [] [(.load 0 112 8, 1, 0)]
def s87 : SState := fr [80, 8, 8] [1, 2, 3] [(.rbx, .ptr 1 0)] [] [(.load 1 8 8, 2, 0), (.load 1 16 8, 3, 0)]
def s100 : SState := fr [80, 16] [1, 2] [(.rbx, .ptr 1 0)] [] [(.load 1 24 8, 2, 0)]
def s123 : SState := fr [32, 8, 88] [1, 2, 3] [(.rcx, .ptr 1 0)] [] [(add2 (.load 1 8 8) (.bin .mul .W64 (.reg .r15) (.lit 8)), 2, 0), (.load 1 24 8, 3, 0)]
def s140 : SState := fr [40] [1] [] [] [(.reg .rax, 1, -40), (add2 (.lit 40) (.reg .rax), 1, 0)]
def s164 : SState := fr [88] [1] [(.rdi, .ptr 1 0)] [] []
def s177 : SState := fr [8, 8] [1, 2] [] [("memset@GOTPCREL", 2)] [(.load 0 160 8, 1, 0)]
def s469 : SState := fr [8] [1] [] [] [(.load 0 56 8, 1, 0)]
/-- The index of the task's weight, `groups · segment + t`, and the offset of its three words. -/
def ixT : Sym := add2 (.load 0 120 8) (.bin .mul .W64 (.load 3 0 8) (.reg .r15))
def eqIx : Sym := .bin .mul .W64 (add2 ixT (.bin .mul .W64 ixT (.lit 2))) (.lit 8)
def s587 : SState := { fr [80, 24, 8, 24] [1, 2, 3, 4] [(.rbx, .ptr 1 0)] [] [(.load 1 56 8, 2, 0), (.load 1 64 8, 3, 0), (add2 (.load 2 8 8) eqIx, 4, 0)] with
  bounds := [alignFactAt 0 232 16] }

/-- The start of the copy, with `memcpy`'s GOT slot. -/
def s616 : SState := fr [80, 8, 8, 8, 8] [1, 2, 3, 4, 5] [(.rbx, .ptr 1 0)] []
  [(.load 1 72 8, 2, 0), (.load 0 128 8, 3, 0), (.load 0 56 8, 4, 0), (.label "memcpy@GOTPCREL", 5, 0)]
/-- A turn of the copy's loop: region 1 in the table, region 2 in the buffer. -/
def s645 : SState := { fr [64, 64] [] [] [] [(add2 (.reg .rcx) (.reg .rsi), 1, 0), (add2 (.reg .rdx) (.reg .rsi), 2, 0), (add2 (.lit 32) (add2 (.reg .rcx) (.reg .rsi)), 1, 32)] with
  bounds := [alignFactAt 1 0 32, alignFactAt 1 32 32] }
def s48 : SState := fr [8] [1] [] [] [(.label "memcpy@GOTPCREL", 1, 0)]
def s723 : SState := initRo [0] [56] [(.rbp, .ptr 0 40)]
def s478 : SState := fr [80] [1] [(.rbx, .ptr 1 0)] [] []

end

end ProverX64V3Clmul.KeccakGkr.Layer.TablePass
