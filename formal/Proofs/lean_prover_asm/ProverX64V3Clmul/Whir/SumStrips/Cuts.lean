module

public import Bridge.ProverX64V3Clmul.Code.Whir.TransposeForwardNttSparseExtClosure3
public import ProverX64V3Clmul.Whir.FnWalk.Kit

/-!
# The sparse transform's second pass: the cuts of the closure

The frame has `368` bytes with the slot of a call's return address. RSP after the prologue is at byte `8`.

Ghosts: `18` to `20` the GOT slots of `malloc`, `free`, `memcpy`; `21` the closure's environment; `22` to `31` its ten addresses, in its order; `32` to `34` the
constants of the overlap test; `35` the rows, `36` the strip, `37` the replicas, `38` the address of `kept`, `39` the window.
-/

namespace ProverX64V3Clmul.Whir.SumStrips

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Whir.FnWalk

@[expose] public section

def L : Lay where
  F := 368
  ro := [(21, 80), (22, 8), (23, 8), (29, 8), (30, 8), (31, 8), (32, 32), (33, 32), (34, 8), (18, 8), (19, 8), (20, 8)]
  labs := [(".LCPI689_0", 7), (".LCPI689_1", 8), (".LCPI689_2", 9), (gotLabel "malloc", 10), (gotLabel "free", 11), (gotLabel "memcpy", 12)]
  words := [⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .var 24⟩, ⟨1, 24, 8, .var 25⟩, ⟨1, 32, 8, .var 26⟩, ⟨1, 40, 8, .var 27⟩,
    ⟨1, 48, 8, .var 28⟩, ⟨1, 56, 8, .ptr 4 0⟩, ⟨1, 64, 8, .ptr 5 0⟩, ⟨1, 72, 8, .ptr 6 0⟩, ⟨2, 0, 8, .var 35⟩, ⟨3, 0, 8, .var 36⟩, ⟨4, 0, 8, .var 37⟩, ⟨5, 0, 8, .var 38⟩,
    ⟨6, 0, 8, .var 39⟩, ⟨10, 0, 8, .label "malloc"⟩, ⟨11, 0, 8, .label "free"⟩, ⟨12, 0, 8, .label "memcpy"⟩]
  N := 40

/-- The caller's registers and the return address, in the frame. -/
def pushW : List Write :=
  [⟨0, 368, 8, .var 16⟩, ⟨0, 360, 8, .var 7⟩, ⟨0, 352, 8, .var 15⟩, ⟨0, 344, 8, .var 14⟩, ⟨0, 336, 8, .var 13⟩, ⟨0, 328, 8, .var 12⟩, ⟨0, 320, 8, .var 1⟩]

def cuts : List Nat := [15, 28, 49, 73, 80, 92, 96, 105, 116, 139, 163, 177, 190, 194, 268, 269, 270, 271, 311, 330, 343, 350, 362, 385, 395, 406, 418, 419, 424, 425, 443, 460, 461, 468, 497, 498, 522,
  534, 541, 547, 557, 565, 569]

/-- **The entry**, with RDI as the environment's place. -/
def cE : Cut2 := { L.entry [] [] with regs := (entryRegs 368).map fun p ↦ if p.1 == .rdi then (p.1, .ptr 1 0) else p, ret := 28 }

/-- The elements of a buffer. -/
def nS : Sym := .bin .mul .W64 (.var 36) (.var 35)
def frW : List Write := pushW ++ [⟨0, 64, 8, .ptr 3 0⟩, ⟨0, 32, 8, .var 4⟩]

/-- **After the first `malloc`**, `40` its result. -/
def cA : Cut2 :=
  L.cut 28 [] [] [(.rsp, .ptr 0 8), (.rax, .var 40), (.rbx, .ptr 2 0), (.r14, .ptr 1 0), (.r13, nS), (.rbp, .var 3), (.r12, .lit 384307168202282325)] [] frW

/-- The registers and words of the first buffer's zero loops. -/
def zA : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbx, .var 40), (.r14, .ptr 1 0), (.r10, .ptr 2 0), (.r13, nS), (.rbp, .var 3), (.r12, .lit 384307168202282325), (.r15, nS)]
def fA : List Write := frW ++ [⟨0, 48, 8, nS⟩]

/-- **The first buffer's zero loops**: eight elements at a turn, `51` the place, `52` the elements left; then one at a turn. -/
def cA8 : Cut2 := L.cut 49 [] [(51, 192)] (zA ++ [(.rcx, .var 51), (.rdi, .var 52), (.rax, sevenS)]) [(.mm0, [.lit 0, .lit 0])] fA [(.var 51, 13, 0)]
where sevenS : Sym := .bin .and .W32 (.un .trunc .W32 (.bin .add .W64 nS (.lit (2 ^ 64 - 1)))) (.lit 7)
def cA7 : Cut2 := L.cut 73 [] [(51, 24)] (zA ++ [(.rcx, .var 51), (.rax, .var 52)]) [(.mm0, [.lit 0, .lit 0])] fA [(.var 51, 13, 0)]
/-- **The first buffer's last element**, at `51`, and after it. -/
def cA1 : Cut2 := L.cut 92 [] [(51, 24)] (zA ++ [(.rcx, .var 51)]) [] fA [(.var 51, 13, 0)]
def cA2 : Cut2 := { L.cut 96 [] [] zA [] fA with ret := 116 }

/-- **After the second `malloc`**, `41` its result. -/
def cB : Cut2 :=
  L.cut 116 [] [] [(.rsp, .ptr 0 8), (.rax, .var 41), (.rbx, .var 40), (.r14, .ptr 1 0), (.r13, nS), (.rbp, .var 3), (.r12, .ptr 2 0)] []
    (fA ++ [⟨0, 40, 8, nS⟩])

/-- The same for the second buffer. -/
def zB : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbx, .var 40), (.r13, .var 41), (.r14, .ptr 1 0), (.r10, .ptr 2 0), (.rbp, .var 3), (.rsi, .var 4), (.rdx, nS)]
def fB : List Write := fA ++ [⟨0, 40, 8, nS⟩, ⟨0, 56, 8, nS⟩, ⟨0, 24, 8, nS⟩]
def cB8 : Cut2 := L.cut 139 [] [(51, 192)] (zB ++ [(.rcx, .var 51), (.rdi, .var 52), (.rax, cA8.sevenS)]) [(.mm0, [.lit 0, .lit 0])] fB [(.var 51, 13, 0)]
def cB7 : Cut2 := L.cut 163 [] [(51, 24)] (zB ++ [(.rcx, .var 51), (.rax, .var 52)]) [(.mm0, [.lit 0, .lit 0])] fB [(.var 51, 13, 0)]
def cB1 : Cut2 := L.cut 190 [] [(51, 24)] (zB ++ [(.rcx, .var 51)]) [] fB [(.var 51, 13, 0)]

/-- **Both buffers are there.** -/
def cC : Cut2 := L.cut 194 [] [] zB [] fB

/-- The places of the frame that the code writes with an aligned store. -/
def al16 : List (Sym × Nat) := [alignFactAt 0 280 16, alignFactAt 0 296 16]

/-- **Around the two vector operations that the executor does not have**: what the walk needs later. -/
def cV (i : Nat) (vt : List (RegMm × Nat)) : Cut2 :=
  L.cut i [] [] (zB ++ [(.r15, nS)]) (vt.map fun p ↦ (p.1, [.var p.2, .var (p.2 + 1), .var (p.2 + 2), .var (p.2 + 3)])) fB [] al16
def vt1 : List (RegMm × Nat) := [(.mm2, 80), (.mm9, 84), (.mm6, 88), (.mm0, 92), (.mm7, 96), (.mm1, 100)]

/-- The words of the loop over the strips. -/
def fD : List Write := pushW ++ [⟨0, 64, 8, .ptr 3 0⟩, ⟨0, 48, 8, nS⟩, ⟨0, 40, 8, nS⟩, ⟨0, 56, 8, nS⟩, ⟨0, 24, 8, nS⟩, ⟨0, 168, 8, .var 24⟩, ⟨0, 296, 8, .var 25⟩,
  ⟨0, 304, 8, .var 26⟩, ⟨0, 280, 8, .var 27⟩, ⟨0, 288, 8, .var 28⟩, ⟨0, 160, 8, .ptr 4 0⟩, ⟨0, 184, 8, .ptr 5 0⟩, ⟨0, 176, 8, .ptr 6 0⟩, ⟨0, 72, 8, nS⟩,
  ⟨0, 96, 8, .bin .and .W64 (.lit 576460752303423484) nS⟩, ⟨0, 152, 8, .var 3⟩, ⟨0, 144, 8, .ptr 2 0⟩]

/-- **A strip's start**, `53` its number. -/
def cD : Cut2 := { L.cut 311 [] [] [(.rsp, .ptr 0 8), (.rbx, .var 40), (.r13, .var 41), (.rsi, .var 53), (.r10, .ptr 2 0), (.rdx, nS)] [] fD [] al16 with ret := 330 }

/-- The closure's environment for `run_replica`, and the strip's word, on the frame. -/
def envW : List Write := [⟨0, 32, 8, .var 53⟩, ⟨0, 136, 8, .var 53⟩, ⟨0, 216, 8, .ptr 3 0⟩, ⟨0, 224, 8, .var 24⟩, ⟨0, 232, 8, .ptr 2 0⟩, ⟨0, 240, 8, .var 25⟩,
  ⟨0, 248, 8, .var 26⟩, ⟨0, 256, 8, .ptr 0 136⟩, ⟨0, 264, 8, .var 27⟩, ⟨0, 272, 8, .var 28⟩]
def rD : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbx, .var 40), (.r13, .var 41)]

/-- **After the first replica.** -/
def cF : Cut2 := L.cut 330 [] [] rD [] (fD ++ envW)
/-- **Before replica `56`**, and after it. -/
def cG : Cut2 := { L.cut 343 [] [] (rD ++ [(.r12, .var 56), (.r15, .var 37)]) [] (fD ++ envW) with ret := 350 }
def cH : Cut2 := L.cut 350 [] [] (rD ++ [(.r12, .var 56), (.r15, .var 37)]) [] (fD ++ envW)

/-- **Adding a replica's buffer**: `57` and `58` the places, `59` the bytes done, `60` the elements left; twelve words at a turn, or three. -/
def cP4 : Cut2 := L.cut 362 [] [(57, 96), (58, 96)] (rD ++ [(.r12, .var 56), (.r15, .var 37), (.rax, .var 59), (.rcx, .var 60)]) [] (fD ++ envW)
  [(.bin .add .W64 (.var 40) (.var 59), 13, 0), (.bin .add .W64 (.var 41) (.var 59), 14, 0)]
def cP1 : Cut2 := L.cut 385 [] [(57, 24), (58, 24)] (rD ++ [(.r12, .var 56), (.r15, .var 37), (.rax, .var 59), (.rcx, .var 60)]) [] (fD ++ envW)
  [(.bin .add .W64 (.var 40) (.var 59), 13, 16), (.bin .add .W64 (.var 41) (.var 59), 14, 16)]

/-- **The sum is there.** -/
def cS : Cut2 := L.cut 406 [] [] rD [] (fD ++ envW)
def cS32 : Cut2 := L.cut 424 [] [] (rD ++ [(.rcx, nS), (.rsi, .var 36), (.rax, .un .trunc .W32 nS), (.rdx, .lit 0)]) [] (fD ++ envW)
def cS64 : Cut2 := L.cut 418 [] [] (rD ++ [(.rcx, nS), (.rsi, .var 36), (.rax, nS), (.rdx, .lit 0)]) [] (fD ++ envW)
def cT (i : Nat) : Cut2 := L.cut i [] [] (rD ++ [(.rcx, nS), (.rsi, .var 36), (.rdx, .var 61)]) [] (fD ++ envW)

/-- The bytes of a row's strip. -/
def rowS : Sym := .bin .add .W64 (.bin .mul .W64 (.var 36) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.var 36) (.lit 8)) (.lit 2))
/-- **The rows of the sum**: `62` the row, `63` its place in the sum, `64` the elements left, `65` `24` bytes for each row, `78` `32` bytes after
`63`. -/
def rowW : List Write := fD ++ envW ++ [⟨0, 120, 8, rowS⟩, ⟨0, 104, 8, .var 78⟩, ⟨0, 112, 8, .var 65⟩, ⟨0, 128, 8, .var 64⟩, ⟨0, 88, 8, .var 36⟩]
def cR : Cut2 :=
  L.cut 468 [] [] (rD ++ [(.rdx, rowS), (.rsi, .var 63), (.r14, .var 62), (.r15, .label "memcpy")]) [] rowW

/-- The row's strip in `kept`, the bytes up to a multiple of `64`, and the bytes after them. -/
def dstS : Sym := .bin .add .W64 (.bin .add .W64 (.var 38) (.bin .mul .W64 (tri (.bin .mul .W64 (.var 39) (.var 62))) (.lit 8)))
  (.bin .mul .W64 (tri (.bin .mul .W64 (.var 36) (.var 53))) (.lit 8))
where tri (q : Sym) : Sym := .bin .add .W64 q (.bin .mul .W64 q (.lit 2))
def gapS : Sym := .bin .sub .W64 (.bin .and .W64 (.bin .add .W64 (.lit 63) dstS) (.lit (2 ^ 64 - 64))) dstS
def headS : Sym := .ite (.cmp .ult .W64 rowS gapS) rowS gapS
/-- The same numbers, as the code computes them again after the first copy. -/
def dst2S : Sym := .bin .add .W64 (.bin .mul .W64 (.var 39) (.var 65)) (.bin .add .W64 (.var 38) (dstS.tri (.bin .shl .W64 (.var 69) (.lit 3))))
def gap2S : Sym := .bin .sub .W64 (.bin .and .W64 (.bin .add .W64 (.lit 63) dst2S) (.lit (2 ^ 64 - 64))) dst2S
def head2S : Sym := .ite (.cmp .ult .W64 rowS gap2S) rowS gap2S
/-- The words of a row: `66` its strip in `kept`, `67` the bytes of the first copy, `68` the bytes after them, `69` the strip's first element in a row. -/
def cpW : List Write := rowW ++ [⟨0, 192, 8, .var 63⟩, ⟨0, 200, 8, .var 66⟩, ⟨0, 80, 8, .var 38⟩, ⟨0, 208, 8, .var 62⟩]
def cpR : List (Reg64 × Sym) := rD ++ [(.rbp, .var 67), (.r12, .var 68), (.r14, .var 69), (.r15, .var 39)]

/-- **At the first copy of a row, and after it.** -/
def cC1 : Cut2 := { L.cut 497 [] [(66, 384)] (cpR ++ [(.rdi, .var 66), (.rsi, .var 63), (.rdx, .var 67), (.r8, .label "memcpy")]) [] cpW with ret := 498 }
def cC2 : Cut2 := L.cut 498 [] [(66, 384)] cpR [] cpW
/-- **The streamed part**, `70` and `71` the places, `72` the bytes done, `73` the bytes of it. -/
def cN : Cut2 := L.cut 522 [] [(70, 64), (71, 64)] (rD ++ [(.rbp, .var 67), (.rdx, .var 68), (.rax, .var 73), (.rdi, .var 72), (.r15, .var 74), (.rcx, .var 75)]) [] cpW
  [(.bin .add .W64 (.var 74) (.var 72), 13, 0), (.bin .add .W64 (.lit 32) (.bin .add .W64 (.var 74) (.var 72)), 13, 32),
    (.bin .add .W64 (.var 75) (.var 72), 14, 32)] [alignFact 13 32]
/-- **After the streamed part.** -/
def cM : Cut2 := L.cut 443 [] [] (rD ++ [(.rbp, .var 67), (.rdx, .var 68), (.rax, .var 73)]) [] cpW
/-- **At the last copy, and after it**, `76` the bytes before it, `77` its bytes. -/
def cC3 : Cut2 := { L.cut 460 [] [(66, 384)] (rD ++ [(.rdi, .bin .add .W64 (.var 76) (.var 66)), (.rsi, .bin .add .W64 (.var 76) (.var 63)), (.rdx, .var 77),
  (.r15, .label "memcpy"), (.r14, .bin .add .W64 (.var 62) (.lit 1)), (.r12, .bin .sub .W64 (.var 64) (.var 36))]) [] (rowW ++ nextW) with ret := 461 }
where nextW : List Write := [⟨0, 80, 8, .bin .add .W64 (.var 63) (.bin .mul .W64 (dstS.tri (.var 36)) (.lit 8))⟩]
def cC4 : Cut2 := L.cut 461 [] [(66, 384)] (rD ++ [(.r15, .label "memcpy"), (.r14, .bin .add .W64 (.var 62) (.lit 1)), (.r12, .bin .sub .W64 (.var 64) (.var 36))]) []
  (rowW ++ cC3.nextW)
/-- **After the strips.** -/
def fX : List Write := pushW ++ [⟨0, 24, 8, nS⟩, ⟨0, 40, 8, nS⟩]
def cX : Cut2 := { L.cut 534 [] [] rD [] fX with ret := 541 }

/-- **After the first `free`, and after the second.** -/
def cX1 : Cut2 := { L.cut 541 [] [] rD [] fX with ret := 547 }
def cX2 : Cut2 := L.cut 547 [] [] rD [] pushW

/-- **On the way to `handle_error`**, after a failed allocation. -/
def cF1 : Cut2 := { L.cut 565 [] [] [(.rsp, .ptr 0 8)] [] pushW with ret := 569 }
def cF2 : Cut2 := L.cut 569 [] [] [(.rsp, .ptr 0 8)] [] pushW
def cF3 : Cut2 := { L.cut 105 [] [] [(.rsp, .ptr 0 8), (.rdi, .lit 8)] [] pushW with ret := 106 }

end

end ProverX64V3Clmul.Whir.SumStrips
