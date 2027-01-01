module

public import ProverX64V3Clmul.Whir.FnWalk.Copy
public import Bridge.ProverX64V3Clmul.Code.Whir.Closure3Closure0
public import Elf.X64.Sym.WalkCmd

/-!
# `run_replica`: the cuts, up to a step's head

`run_replica(tile, replica)` of `transpose_forward_ntt_sparse_ext`'s second pass fills `tile` with the replica's strip (`cW`, a row; `cZ`, its zeros; `cK`, after
its copy by `memcpy`), then runs the replica's planned butterflies (`cS`, then `cJ`, a step). Before them the code divides the tile's length by the strip's size
(`cD`, `cQ`). The code aligns RSP to `32` bytes: the layout `L pad` has the bytes that this skips, `8` or `24`.

Ghosts: `18`, `19` the product's table and `memcpy`'s GOT slot; `20` to `31` the closure's environment and the objects that it names; `32` to `35` the buffers of
`occupied`, `stage`, `plan` and `ends`; `38` the rows, `39` `k`, `40` the strip, `41` to `44` the four lengths, `46` `n_keep`; `48` RSP. The entry's registers stay
ghosts: `2` the replica, `3` the tile's length, `4` the tile.
-/

namespace ProverX64V3Clmul.Whir.RunReplica

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.FnWalk
open ProverAsm.Field.Lanes (tab0 tab1 tabV4)

@[expose] public section

/-- **What every cut has**, `pad` (`8` or `24`) what the alignment of RSP to `32` bytes skips. -/
def L (pad : Nat) : Lay where
  F := 600 + pad
  ro := [(20, 64), (21, 8), (22, 24), (23, 8), (24, 24), (25, 8), (26, 8), (27, 8), (28, 24), (29, 8), (30, 24), (31, 24), (18, 32), (19, 8)]
  labs := [(".LCPI695_0", 13), (gotLabel "memcpy", 14)]
  words := [⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 0⟩, ⟨1, 16, 8, .ptr 4 0⟩, ⟨1, 24, 8, .ptr 5 0⟩, ⟨1, 32, 8, .ptr 6 0⟩, ⟨1, 40, 8, .ptr 7 0⟩,
    ⟨1, 48, 8, .ptr 8 0⟩, ⟨1, 56, 8, .ptr 9 0⟩, ⟨2, 0, 8, .lit 16⟩, ⟨3, 8, 8, .var 32⟩, ⟨3, 16, 8, .var 41⟩, ⟨4, 0, 8, .var 38⟩, ⟨5, 8, 8, .var 33⟩,
    ⟨5, 16, 8, .var 42⟩, ⟨6, 0, 8, .var 46⟩, ⟨7, 0, 8, .var 40⟩, ⟨8, 0, 8, .var 39⟩, ⟨9, 0, 8, .ptr 10 0⟩, ⟨9, 8, 8, .ptr 11 0⟩, ⟨9, 16, 8, .ptr 12 0⟩,
    ⟨10, 0, 8, .var 39⟩, ⟨11, 8, 8, .var 34⟩, ⟨11, 16, 8, .var 43⟩, ⟨12, 8, 8, .var 35⟩, ⟨12, 16, 8, .var 44⟩, ⟨13, 0, 8, .lit tab0⟩,
    ⟨13, 8, 8, .lit tab1⟩, ⟨13, 16, 8, .lit tab0⟩, ⟨13, 24, 8, .lit tab1⟩, ⟨14, 0, 8, .label "memcpy"⟩]
  N := 47

/-- The caller's registers and the return address, in the frame. -/
def pushW (pad : Nat) : List Write :=
  [⟨0, 600 + pad, 8, .var 16⟩, ⟨0, 592 + pad, 8, .var 7⟩, ⟨0, 584 + pad, 8, .var 15⟩, ⟨0, 576 + pad, 8, .var 14⟩, ⟨0, 568 + pad, 8, .var 13⟩,
    ⟨0, 560 + pad, 8, .var 12⟩, ⟨0, 552 + pad, 8, .var 1⟩]

def cE (pad : Nat) : Cut2 :=
  (L pad).entry [] []

/-- RSP after the prologue: the ghost `48`, at byte `8` of the frame. -/
def rspS (pad : Nat) : Sym := .bin .sub .W64 (.bin .and .W64 (.ptr 0 (552 + pad)) (.lit (2 ^ 64 - 32))) (.lit 544)
def spR (pad : Nat) : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .ptr 0 (592 + pad))]

/-- **After the prologue**, as the walk leaves it (`cP0`), and with RSP and RDI as places (`cP`). -/
def cP0 (pad : Nat) : Cut2 :=
  (L pad).cut 10 [] [] [(.rsp, .var 48), (.rbp, .ptr 0 (592 + pad)), (.rcx, .var 2), (.rdx, .var 3), (.rsi, .var 4), (.rdi, .var 5)] [] (pushW pad)
def cP (pad : Nat) : Cut2 :=
  (L pad).cut 10 [] [] (spR pad ++ [(.rcx, .var 2), (.rdx, .var 3), (.rsi, .var 4), (.rdi, .ptr 1 0)]) [] (pushW pad)

/-- The words of the rows' part: the replica, the tile, its length, the environment. -/
def rowW (pad : Nat) : List Write := pushW pad ++ [⟨0, 72, 8, .var 2⟩, ⟨0, 120, 8, .var 4⟩, ⟨0, 16, 8, .ptr 1 0⟩]

/-- **Before the division** of the tile's length by the strip's size, of 64 or 32 bits, and after it. -/
def cD (b : Bool) (pad : Nat) : Cut2 :=
  (L pad).cut (if b then 33 else 24) [] [] (spR pad ++ [(.rbx, .var 3), (.rax, if b then .un .trunc .W32 (.var 3) else .var 3), (.rdx, .lit 0), (.r9, .lit 16)]) []
    (pushW pad ++ [⟨0, 72, 8, .var 2⟩, ⟨0, 120, 8, .var 4⟩, ⟨0, 16, 8, .ptr 1 0⟩])
def cQ (b : Bool) (pad : Nat) : Cut2 :=
  (L pad).cut (if b then 34 else 25) [] [] (spR pad ++ [(.rbx, .var 3), (.rax, .var 60), (.rdx, .var 61), (.r9, .lit 16)]) []
    (pushW pad ++ [⟨0, 72, 8, .var 2⟩, ⟨0, 120, 8, .var 4⟩, ⟨0, 16, 8, .ptr 1 0⟩])

/-- The words of the loop over the rows. -/
def rowsW (pad : Nat) : List Write :=
  pushW pad ++ [⟨0, 72, 8, .var 2⟩, ⟨0, 120, 8, .var 4⟩, ⟨0, 16, 8, .ptr 1 0⟩, ⟨0, 24, 8, .var 3⟩, ⟨0, 152, 8, .lit 384⟩, ⟨0, 160, 8, .ptr 3 0⟩, ⟨0, 104, 8, .var 41⟩,
    ⟨0, 200, 8, firstW⟩, ⟨0, 456, 8, .lit 0⟩, ⟨0, 88, 8, .lit 360⟩, ⟨0, 488, 8, .ptr 7 0⟩, ⟨0, 96, 8, .ptr 6 0⟩, ⟨0, 112, 8, .ptr 5 0⟩, ⟨0, 80, 8, .var 38⟩]
where
  /-- The replica's first window. -/
  firstW : Sym := .bin .mul .W64 (.var 38) (.var 2)

/-- The registers of the loop over the rows: `50` the row, `51` the elements left, `52` the row's place. -/
def rowsR (pad : Nat) : List (Reg64 × Sym) :=
  spR pad ++ [(.rbx, .var 51), (.r8, rowsW.firstW), (.r9, .lit 16), (.r10, .var 41), (.r11, .ptr 3 0), (.r12, .lit 384), (.r13, .lit 0), (.r14, .var 50),
    (.r15, .var 52)]

def zR : List (RegMm × List Sym) := [(.mm0, [.lit 0, .lit 0])]

/-- **A row's start** (`o = 556`), and its zeros (`612`, `z` bytes done): region `15` the window's byte of `occupied`, region `16` the row. -/
def cW (pad : Nat) : Cut2 :=
  (L pad).cut 556 [(57, 1)] [(52, 384)] (rowsR pad) zR (rowsW pad)
    [(.bin .add .W64 (.var 32) (.bin .add .W64 rowsW.firstW (.var 50)), 15, 0), (.var 52, 16, 0)]
def cZ (z pad : Nat) : Cut2 :=
  (L pad).cut 612 [(57, 1)] [(52, 384)] (rowsR pad ++ [(.rax, .bin .add .W64 (.var 52) (.lit z)), (.rcx, .bin .add .W64 (.var 52) (.lit 384))]) zR (rowsW pad)
    [(.var 52, 16, 0)]

/-- **After a row's copy.** -/
def cK (pad : Nat) : Cut2 :=
  (L pad).cut 587 [(57, 1)] [(52, 384)] (spR pad ++ [(.rbx, .var 51), (.r12, .lit 16), (.r13, .lit 0), (.r14, .var 50), (.r15, .var 52)]) [] (rowsW pad)
    [(.var 52, 16, 0)]

/-- The words of the steps' part. -/
def stepW (pad : Nat) : List Write := pushW pad ++ [⟨0, 72, 8, .var 2⟩, ⟨0, 120, 8, .var 4⟩, ⟨0, 16, 8, .ptr 1 0⟩, ⟨0, 24, 8, .var 3⟩]

/-- **After the rows.** -/
def cS (pad : Nat) : Cut2 := (L pad).cut 38 [] [] (spR pad) [] (stepW pad) [] [alignFact 13 32]

/-- The words of the loop over the steps, `rep k` the replica's first step. -/
def stepsW (pad : Nat) : List Write :=
  stepW pad ++ [⟨0, 320, 8, .var 39⟩, ⟨0, 280, 8, .var 39⟩, ⟨0, 168, 8, .ptr 11 0⟩, ⟨0, 304, 8, .var 35⟩, ⟨0, 128, 8, .var 44⟩, ⟨0, 312, 8, leftS⟩,
    ⟨0, 272, 8, .bin .sub .W64 (.var 4) (.lit 16)⟩, ⟨0, 176, 8, .bin .add .W64 (.var 4) (.lit 8)⟩, ⟨0, 264, 8, .bin .sub .W64 (.var 4) (.lit 8)⟩,
    ⟨0, 136, 8, .bin .add .W64 (.var 4) (.lit 16)⟩]
where
  /-- The steps from the replica's first to the last: `ends`' length less `rep k`. -/
  leftS : Sym := .ite (.cmp .ult .W64 (.var 44) firstS) (.lit 0) (.bin .sub .W64 (.var 44) firstS)
  firstS : Sym := .bin .mul .W64 (.var 39) (.var 2)

def tabR : List (RegMm × List Sym) := [(.mm4, [.lit 0, .lit 0]), (.mm5, tabV4)]

/-- **A step's start**: `50` the step, `51` its number among all replicas'; region `15` its two words of `ends`. -/
def cJ (pad : Nat) : Cut2 :=
  (L pad).cut 85 [(57, 16)] [] (spR pad ++ [(.r8, .var 50), (.rdi, .var 51), (.r14, .var 3)]) tabR
    (stepsW pad ++ [⟨15, 0, 8, .var 54⟩, ⟨15, 8, 8, .var 55⟩])
    [(.bin .add .W64 (.var 35) (.bin .mul .W64 (.var 51) (.lit 8)), 15, 0),
      (.bin .add .W64 (.var 35) (.bin .mul .W64 (.bin .add .W64 (.var 51) (.lit 1)) (.lit 8)), 15, 8)] [alignFact 13 32]

def cuts : List Nat := [10, 633, 638, 644, 650, 655, 660, 665, 669, 674, 679, 686, 692, 24, 25, 33, 34, 38, 79, 85, 195, 199, 224, 252, 331, 333, 341, 467, 486, 494, 505, 515, 556, 587, 612]

end

end ProverX64V3Clmul.Whir.RunReplica
