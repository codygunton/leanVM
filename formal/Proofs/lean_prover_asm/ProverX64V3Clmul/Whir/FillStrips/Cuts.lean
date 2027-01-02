module

public import Bridge.ProverX64V3Clmul.Code.Whir.TransposeForwardNttSparseExtClosure1
public import ProverX64V3Clmul.Whir.FnWalk.Call
public import ProverX64V3Clmul.Whir.RunReplica.Cuts

/-!
# The sparse transform's first pass: the cuts of the closure

RSP after the prologue is at byte `8` of the frame, `1120` or `1136` bytes with the slot of a call's return address: the code aligns RSP to `32` bytes, and the
layout `L pad` has the bytes that this skips, `8` or `24`.

Constant ghosts: `18` the closure's environment, `19` to `28` its ten addresses; `29` and `30` the tables, `31` to `35` the one-word constants; `36` to `38` the GOT
slots of `malloc`, `free`, `memcpy`; `39` to `43` the buffers of `occupied`, `nonzeros`, of the twiddles' two vectors, and `stage`; `44` and `45` the lengths of
`occupied` and `nonzeros`, `46` `log_d`, `47` the rows, `48` `n_keep`, `49` the length of the twiddles' first vector. The entry's registers stay ghosts: `3` the
claim's end, `4` its start.

The ghosts of a window: `50` to `52` the blocks `data`, `local` and `blocks`, `53` the window, `54` the number of its nonzeros, `55` the step.
-/

namespace ProverX64V3Clmul.Whir.FillStrips

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.FnWalk
open ProverAsm.Field.Lanes (tab0 tab1 tabV4)

@[expose] public section

/-- **What every cut has.** -/
def L (pad : Nat) : Lay where
  F := 1112 + pad
  ro := [(18, 80), (19, 8), (20, 24), (21, 24), (22, 8), (23, 48), (24, 8), (25, 8), (26, 8), (27, 8), (28, 8), (29, 32), (30, 32), (31, 8), (32, 8), (33, 8),
    (34, 8), (35, 8), (36, 8), (37, 8), (38, 8)]
  labs := [(".LCPI688_0", 12), (".LCPI688_6", 13), (".LCPI688_1", 14), (".LCPI688_2", 15), (".LCPI688_3", 16), (".LCPI688_4", 17), (".LCPI688_5", 18),
    (gotLabel "malloc", 19), (gotLabel "free", 20), (gotLabel "memcpy", 21)]
  words := ((List.range 10).map fun i ↦ ⟨1, 8 * i, 8, .ptr (2 + i) 0⟩) ++ [⟨2, 0, 8, .lit 1024⟩, ⟨3, 8, 8, .var 39⟩, ⟨3, 16, 8, .var 44⟩, ⟨4, 8, 8, .var 40⟩,
    ⟨4, 16, 8, .var 45⟩, ⟨5, 0, 8, .lit 10⟩, ⟨6, 8, 8, .var 41⟩, ⟨6, 16, 8, .var 49⟩, ⟨6, 32, 8, .var 42⟩, ⟨6, 40, 8, .var 46⟩, ⟨7, 0, 8, .var 46⟩,
    ⟨8, 0, 8, .var 47⟩, ⟨9, 0, 8, .lit 16⟩, ⟨10, 0, 8, .var 43⟩, ⟨11, 0, 8, .var 48⟩, ⟨12, 0, 8, .lit 0⟩, ⟨12, 8, 8, .lit 1⟩, ⟨12, 16, 8, .lit 2⟩,
    ⟨12, 24, 8, .lit 3⟩, ⟨13, 0, 8, .lit tab0⟩, ⟨13, 8, 8, .lit tab1⟩, ⟨13, 16, 8, .lit tab0⟩, ⟨13, 24, 8, .lit tab1⟩, ⟨14, 0, 8, .lit 4⟩, ⟨15, 0, 8, .lit 8⟩,
    ⟨16, 0, 8, .lit 12⟩, ⟨17, 0, 8, .lit 63⟩, ⟨18, 0, 8, .lit 16⟩, ⟨19, 0, 8, .label "malloc"⟩, ⟨20, 0, 8, .label "free"⟩, ⟨21, 0, 8, .label "memcpy"⟩]
  N := 50

/-- The word at `o(%rsp)`. -/
def sl (o : Nat) (v : Sym) : Write := ⟨0, o + 8, 8, v⟩

/-- `v + n`. -/
def pl (v : Sym) (n : Nat) : Sym := .bin .add .W64 (.lit n) v
/-- The same, as the code's `lea` gives it, and `v - n`. -/
def lp (v : Sym) (n : Nat) : Sym := .bin .add .W64 v (.lit n)
def mi (v : Sym) (n : Nat) : Sym := .bin .add .W64 v (.lit (2 ^ 64 - n))

/-- The caller's registers and the return address, in the frame. -/
def pushW (p : Nat) : List Write :=
  [⟨0, 1112 + p, 8, .var 16⟩, ⟨0, 1104 + p, 8, .var 7⟩, ⟨0, 1096 + p, 8, .var 15⟩, ⟨0, 1088 + p, 8, .var 14⟩, ⟨0, 1080 + p, 8, .var 13⟩,
    ⟨0, 1072 + p, 8, .var 12⟩, ⟨0, 1064 + p, 8, .var 1⟩]

def cE (p : Nat) : Cut2 := (L p).entry [] []

/-- RSP after the prologue: the ghost `63`, at byte `8` of the frame. -/
def rspS (p : Nat) : Sym := .bin .sub .W64 (.bin .and .W64 (.ptr 0 (1064 + p)) (.lit (2 ^ 64 - 32))) (.lit 1056)
def spR (p : Nat) : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .ptr 0 (1104 + p))]

/-- **After the prologue**, as the walk leaves it (`cP0`), and with RSP and RDI as places (`cP`). -/
def cP0 (p : Nat) : Cut2 :=
  (L p).cut 10 [] [] [(.rsp, .var 63), (.rbp, .ptr 0 (1104 + p)), (.rdx, .var 3), (.rsi, .var 4), (.rdi, .var 5)] [] (pushW p)
def cP (p : Nat) : Cut2 :=
  { (L p).cut 10 [] [] (spR p ++ [(.rdx, .var 3), (.rsi, .var 4), (.rdi, .ptr 1 0)]) [] (pushW p) with ret := 26 }

/-- **After the first `malloc`**, RAX its result. -/
def cA (p : Nat) : Cut2 :=
  (L p).cut 26 [] [] (spR p ++ [(.rax, .var 50), (.rbx, .ptr 1 0), (.r12, .lit 24576), (.r14, .lit 1024), (.r15, .var 3)]) [] (pushW p ++ [sl 592 (.var 4)])

/-- The words of the claim's start. -/
def w0 (p : Nat) : List Write := pushW p ++ [sl 592 (.var 4), sl 64 (.var 50), sl 904 (.var 3)]
def zR : List (RegMm × List Sym) := [(.mm0, [.lit 0, .lit 0])]
def aR (p : Nat) : List (Reg64 × Sym) := spR p ++ [(.rbx, .lit 1024), (.rdi, .ptr 1 0), (.r12, .lit 24576), (.r14, .lit 1024)]

/-- **The first zeros of `data`**: eight elements at a turn (`cA7`), then the last eight (`cA9`). -/
def cA7 (p : Nat) : Cut2 :=
  (L p).cut 46 [] [(57, 192)] (aR p ++ [(.rax, .lit 7), (.rcx, .ptr 22 0), (.rdx, .var 60)]) zR (w0 p)
def cA9 (p : Nat) : Cut2 :=
  (L p).cut 68 [] [(57, 192)] (aR p ++ [(.rax, .lit 7), (.rcx, .ptr 22 0)]) [] (w0 p)

/-- The words of the loop over the windows. -/
def winW (p : Nat) : List Write := pushW p ++ [sl 64 (.var 50), sl 904 (.var 3), sl 96 (.lit 1024), sl 896 (.ptr 3 0), sl 888 (.ptr 4 0), sl 584 (.ptr 5 0),
  sl 576 (.ptr 6 0), sl 880 (.ptr 7 0), sl 624 (.ptr 8 0), sl 632 (.ptr 9 0), sl 920 (.ptr 10 0), sl 912 (.ptr 11 0), sl 856 (lp (.var 50) 24576),
  sl 864 (.lit 24552), sl 872 (.lit 53), sl 440 (.lit 10), sl 848 (.lit 0), sl 616 (mi (.var 50) 16), sl 608 (lp (.var 50) 8), sl 600 (mi (.var 50) 8),
  sl 528 (lp (.var 50) 16)]

/-- **The next window**, `53`. -/
def cH (p : Nat) : Cut2 := (L p).cut 139 [] [] (spR p ++ [(.rbx, .lit 1024)]) [] (winW p ++ [sl 592 (.var 53)])

def scR (p : Nat) : List (Reg64 × Sym) :=
  spR p ++ [(.rbx, .lit 1024), (.r11, .var 53), (.rax, .var 56), (.rdx, .ptr 3 0), (.r12, .ptr 4 0), (.r13, .lit 1024)]
/-- **The test of a window**: whether it is the last one, `56`, and then its byte of `occupied`. -/
def cS (p : Nat) : Cut2 := { (L p).cut 149 [] [] (scR p) [] (winW p) with ret := 2063 }
def cS1 (p : Nat) : Cut2 := (L p).cut 153 [(57, 1)] [] (scR p ++ [(.rdi, .var 53)]) [] (winW p) [(.bin .add .W64 (.var 39) (.var 53), 22, 0)]

/-- The first position of the window, and of the next one. -/
def atS : Sym := .bin .shl .W64 (.var 53) (.lit 10)
def toS : Sym := .bin .shl .W64 (pl (.var 53) 1) (.lit 10)

/-- The place of the nonzero `i`, and half of `61`. -/
def nzS (i : Sym) : Sym := .bin .add .W64 (.var 40) (.bin .shl .W64 i (.lit 5))
def midS : Sym := .bin .add .W64 (.bin .shr .W64 (.var 61) (.lit 1)) (.var 62)

/-- The words of a window before its nonzeros are known. -/
def occW (p : Nat) : List Write := winW p ++ [sl 216 (.lit 1024), sl 568 (.var 53)]
def parR (p : Nat) : List (Reg64 × Sym) :=
  spR p ++ [(.rbx, .lit 1024), (.r11, pl (.var 53) 1), (.r12, .ptr 4 0), (.r13, .lit 1024), (.rdx, .var 45), (.rax, .var 40)]

/-- **One nonzero in all.** -/
def cB0 (p : Nat) : Cut2 := (L p).cut 172 [(57, 8)] [] (parR p ++ [(.rsi, atS), (.rcx, .lit 10)]) [] (occW p) [(.var 40, 22, 0)]
/-- **The search for the window's first nonzero**: `62` the base, `61` the size (`cB1`), and its end (`cB3`). -/
def cB1 (p : Nat) : Cut2 :=
  (L p).cut 193 [(57, 8)] [] (parR p ++ [(.r14, .var 62), (.rdi, .var 61), (.rsi, atS), (.rcx, .lit 10)]) [] (occW p) [(nzS midS, 22, 0)]
def cB3 (p : Nat) : Cut2 := (L p).cut 205 [(57, 8)] [] (parR p ++ [(.r14, .var 62), (.rsi, atS), (.rcx, .lit 10)]) [] (occW p) [(nzS (.var 62), 22, 0)]
/-- **The search for the first nonzero after the window**, `64` the window's first. -/
def cB2 (p : Nat) : Cut2 :=
  (L p).cut 213 [(57, 8)] [] (parR p ++ [(.r14, .var 64), (.rsi, .var 62), (.rdi, .var 61), (.rcx, toS)]) [] (occW p) [(nzS midS, 22, 0)]
def cB4 (p : Nat) : Cut2 := (L p).cut 225 [(57, 8)] [] (parR p ++ [(.r14, .var 64), (.rsi, .var 62), (.rcx, toS)]) [] (occW p) [(nzS (.var 62), 22, 0)]

/-- **The window's nonzeros are known**, from `64` to `65`; then the zeros of `data`, eight elements at a turn. -/
def cC (p : Nat) : Cut2 :=
  (L p).cut 232 [] [] (spR p ++ [(.rbx, .lit 1024), (.r11, pl (.var 53) 1), (.r12, .ptr 4 0), (.r13, .lit 1024), (.r14, .var 64), (.rsi, .var 65)]) [] (occW p)
def cF (p : Nat) : Cut2 :=
  (L p).cut 249 [] [(57, 192)] (spR p ++ [(.rbx, .lit 1024), (.r11, pl (.var 53) 1), (.r12, .ptr 4 0), (.r13, .lit 1024), (.r14, .var 64), (.rsi, .var 65),
    (.rax, .ptr 22 0), (.rcx, pl (.var 50) 24576)]) zR (occW p)
def cF0 (p : Nat) : Cut2 :=
  { (L p).cut 269 [] [] (spR p ++ [(.rbx, .lit 1024), (.r11, pl (.var 53) 1), (.r12, .ptr 4 0), (.r13, .lit 1024), (.r14, .var 64), (.rsi, .var 65)]) [] (occW p) with ret := 302 }

/-- The words of an occupied window. -/
def ownW (p : Nat) : List Write := occW p ++ [sl 544 atS, sl 112 (.var 46), sl 592 (pl (.var 53) 1)]

/-- **After the `malloc` of `local`**, as the walk leaves it (`cAl0`), and with `56`, the window's first nonzero in memory, and their number. -/
def cAl0 (p : Nat) : Cut2 :=
  (L p).cut 302 [] [] (spR p ++ [(.rax, .var 51), (.r13, .lit 1024), (.r14, nzS (.var 64)), (.r15, .bin .sub .W64 (.var 65) (.var 64))]) [] (ownW p)
def cAl (p : Nat) : Cut2 :=
  (L p).cut 302 [] [] (spR p ++ [(.rax, .var 51), (.r13, .lit 1024), (.r14, .var 56), (.r15, .var 54)]) [] (ownW p)

/-- **The loop over the window's nonzeros**, `60` the number, the nonzero at `57`, `56` their end. -/
def cG (p : Nat) : Cut2 :=
  (L p).cut 321 [(57, 32)] [] (spR p ++ [(.rax, .var 51), (.r14, .var 57), (.r15, .var 56), (.r12, .var 60), (.r13, .lit 1024)]) []
    (ownW p ++ [sl 192 (.var 54), sl 200 (.var 51), sl 208 (.var 60)]) [(.var 57, 22, 0)]
/-- Its position in the window is `62`, its element of `data` at `58`, its place in `local` at `59`. -/
def cGb (p : Nat) : Cut2 :=
  (L p).cut 326 [(57, 32)] [(58, 24), (59, 8)] (spR p ++ [(.rax, .var 51), (.r14, .var 57), (.r15, .var 56), (.r12, .var 60), (.r13, .lit 1024), (.rbx, .var 62)]) []
    (ownW p ++ [sl 192 (.var 54), sl 200 (.var 51), sl 208 (.var 60)])
    [(.var 57, 22, 0), (.bin .add .W64 (.var 50) (.bin .mul .W64 (.bin .add .W64 (.var 62) (.bin .mul .W64 (.var 62) (.lit 2))) (.lit 8)), 23, 0),
      (.bin .add .W64 (.var 51) (.bin .mul .W64 (.var 60) (.lit 8)), 24, 0)]
/-- After it: as the walk leaves it (`60` is the number), and with the number of the nonzeros. -/
def cGe (j p : Nat) : Cut2 :=
  { (L p).cut 338 [] [] (spR p ++ [(.r12, .var j), (.r13, .lit 1024)]) [] (ownW p ++ [sl 192 (.var 54), sl 200 (.var 51), sl 208 (.var j)]) with ret := 342 }

/-- The words of a window with its vector `local`. -/
def locW (p : Nat) : List Write := ownW p ++ [sl 192 (.var 54), sl 200 (.var 51), sl 208 (.var 54)]

/-- **After the `malloc` of `blocks`.** -/
def cAb (p : Nat) : Cut2 := (L p).cut 342 [] [] (spR p ++ [(.rax, .var 52), (.r12, .var 54), (.r13, .lit 1024)]) [] (locW p)

/-- The words of the sparse steps; `x400` is zero. -/
def spW (x400 : Sym) (p : Nat) : List Write := locW p ++ [sl 296 (.var 54), sl 304 (.var 52), sl 152 (.var 52), sl 400 x400, sl 144 (.var 49), sl 384 (.var 42),
  sl 248 (mi (.bin .mul .W64 (.var 46) (.lit 8)) 16), sl 392 (.var 41), sl 240 (lp (.var 41) 104), sl 128 (.var 46), sl 232 (.bin .mul .W64 (.var 46) (.lit 8))]

/-- **The sparse step `s`**; before the first one as the walk leaves it (`cT0`). -/
def cT0 (p : Nat) : Cut2 := (L p).cut 1037 [] [] (spR p ++ [(.r10, .lit 0), (.rcx, .var 46)]) [] (spW (.bin .sub .W64 (.var 46) (.var 46)) p)
def cT (s p : Nat) : Cut2 := (L p).cut 1037 [] [] (spR p ++ [(.r10, .lit s), (.rcx, .var 46)]) [] (spW (.lit 0) p)

/-- The words of a step `s`. -/
def stW (s p : Nat) : List Write := spW (.lit 0) p ++ [sl 104 (.lit s), sl 136 (.lit (s + 1))]
def stR (s p : Nat) : List (Reg64 × Sym) := spR p ++ [(.r15, .var 51), (.r14, .var 54), (.r13, .lit 1024), (.r12, .lit s)]

/-- **The blocks of the nonzeros**, the positions shifted by `s + 1`. Sixteen at a turn (`cR16`), then four (`cR4`), `60` done. -/
def cR16 (s p : Nat) : Cut2 :=
  (L p).cut 1720 [(57, 128)] [(58, 128)] (stR s p ++ [(.r10, .lit (s + 1)), (.rdi, .var 60), (.r8, .var 52), (.r9, .var 66), (.rax, .var 61), (.rsi, .var 61),
    (.rcx, .lit 0), (.rdx, .var 52)]) [(.mm0, [.lit (s + 1), .lit 0]), (.mm1, List.replicate 4 (.lit (s + 1)))] (stW s p)
    [(.bin .add .W64 (.var 51) (.bin .mul .W64 (.var 60) (.lit 8)), 22, 0), (.bin .add .W64 (.var 66) (.bin .mul .W64 (.var 60) (.lit 8)), 23, 96)]
def cR4 (s p : Nat) : Cut2 :=
  (L p).cut 1752 [(57, 32)] [(58, 32)] (stR s p ++ [(.r10, .lit (s + 1)), (.rdi, .var 52), (.rsi, .var 60), (.rax, .var 61), (.rcx, .var 61), (.rdx, .var 52)])
    [(.mm0, List.replicate 4 (.lit (s + 1)))] (stW s p)
    [(.bin .add .W64 (.var 51) (.bin .mul .W64 (.var 60) (.lit 8)), 22, 0), (.bin .add .W64 (.var 52) (.bin .mul .W64 (.var 60) (.lit 8)), 23, 0)]
/-- One at a turn: `61` less the turns done is `62`, from `63` on. -/
def cR1 (s p : Nat) : Cut2 :=
  (L p).cut 1073 [(57, 8)] [(58, 8)] (stR s p ++ [(.r10, .lit (s + 1)), (.r9, .var 52), (.r11, .ptr 22 0), (.rdx, .ptr 23 0), (.rcx, .var 61), (.rdi, .var 62),
    (.rsi, .var 63), (.rax, .var 63)]) [] (stW s p)
/-- Four at a turn, without the vector registers. -/
def cR2 (s p : Nat) : Cut2 :=
  (L p).cut 1109 [(57, 32)] [(58, 32)] (stR s p ++ [(.rdi, .var 52), (.rdx, .lit (s + 1)), (.rcx, .var 60), (.rbx, .var 61)]) [] (stW s p)
    [(.bin .add .W64 (.var 51) (.bin .mul .W64 (.var 60) (.lit 8)), 22, 0), (.bin .add .W64 (.var 52) (.bin .mul .W64 (.var 61) (.lit 8)), 23, -8)]

/-- **The blocks are computed**: their number `j` in RSI, one less in RBX. -/
def cK (j s p : Nat) : Cut2 :=
  { (L p).cut 1123 [] [] (spR p ++ [(.rsi, .var j), (.rbx, .var 60), (.rdi, .var 52), (.r13, .lit 1024), (.r12, .lit s)]) [] (stW s p) with ret := 1958 }

/-- **The blocks are sorted and distinct**: `62` of them. -/
def cU (s p : Nat) : Cut2 := (L p).cut 1132 [] [] (spR p ++ [(.r10, .lit (s + 1)), (.rsi, .var 62), (.rdi, .var 52)]) [] (stW s p)
/-! ## The dense steps -/

/-- **The dense steps start** at step `s`. -/
def cD (s p : Nat) : Cut2 := (L p).cut 350 [] [] (spR p ++ [(.r12, .lit s), (.r13, .lit 1024)]) [] (locW p ++ [sl 296 (.var 54), sl 304 (.var 52)])

def deW (x : Sym) (p : Nat) : List Write := locW p ++ [sl 296 (.var 54), sl 304 (.var 52), sl 640 x, sl 224 (.var 94), sl 104 (.var 93),
  sl 248 (.var 95), sl 240 (.var 96), sl 232 (.var 97), sl 768 (mi (.bin .mul .W64 (.var 46) (.lit 8)) 16), sl 128 (.var 46), sl 144 (.var 49), sl 776 (.var 42),
  sl 784 (.var 41), sl 800 (.bin .mul .W64 (.var 46) (.lit 8)), sl 808 (.bin .sub .W64 (.var 46) (.lit 10))]
/-- **The dense step `s`**. -/
def cL (s p : Nat) : Cut2 := (L p).cut 404 [] [] (spR p ++ [(.r13, .lit 1024), (.rcx, .var 46), (.rdx, .lit s)]) [] (deW (.var 98) p)
def cL1 (x : Sym) (s p : Nat) : Cut2 := (L p).cut 417 [] [] (spR p ++ [(.r13, .lit 1024), (.rax, x), (.rdx, .var 99), (.r9, .lit (s - 1))]) []
  (deW (.var 99) p ++ [sl 272 (.lit s), sl 672 (.var 98)])

/-! ## The blocks of a step

Both kinds of step butterfly a block by the same steps of code, in other registers: `b` is `true` for a dense one. Ghosts: `56` and `58` the block's halves, `69` its
number among the layer's, `78` its twiddle; `67` the place of its number in `blocks` with `68` their end (sparse), or its number in the window with `68` the
elements from it on (dense); `70` to `77`, `79`, `88` to `91` what the twiddle's loops need. -/

/-- `v + n`, as the code's `lea` gives it. -/
def lz (v : Sym) (n : Nat) : Sym := if n = 0 then v else lp v n

/-- The words of a step's blocks. -/
def bwW (b : Bool) (s p : Nat) : List Write :=
  let h := 2 ^ s
  if b then deW (.var 99) p ++ [sl 272 (.lit s), sl 672 (.var 98), sl 136 (.lit (48 * h)), sl 80 (.lit (2 * h)), sl 160 (.lit (3 * h / 4)), sl 48 (.var 88),
    sl 520 (.lit (3 * h % 4)), sl 488 (.lit (8 * (3 * h % 4))), sl 264 (.var 70), sl 256 (.lit (h / 4 * 4)), sl 88 (.lit h), sl 392 (.var 77), sl 384 (.var 76), sl 792 (.var 75),
    sl 824 (.var 79), sl 400 (.var 100), sl 832 (.var 74), sl 840 (.var 101), sl 408 (.var 102), sl 288 (.var 89), ⟨0, 184, 1, .var 91⟩, sl 168 (.var 73), sl 72 (.var 71),
    sl 552 (.lit (3 * h / 4)), sl 560 (.lit (3 * h / 4 + 1)), sl 40 (.lit (3 * h / 4 + 1)), sl 496 (.lit (3 * h / 4 * 4)), sl 504 (.lit h), sl 512 (.lit h), sl 992 (.var 72),
    sl 152 (.lit (48 * h)), sl 280 (lp (.var 50) (24 * h)), sl 416 (lp (.var 50) (24 * h + 16)), sl 424 (lp (.var 50) (48 * h - 8)), sl 432 (lp (.var 50) (24 * h + 8)),
    sl 448 (lp (.var 50) (48 * h - 16)), sl 456 (lp (.var 50) (24 * h)), sl 464 (lp (.var 50) (24 * h - 8)), sl 472 (lp (.var 50) (24 * h - 16)),
    sl 480 (lp (.var 50) (48 * h))]
  else stW s p ++ [sl 560 (.var 68), sl 80 (.var 86), sl 88 (.lit h), sl 168 (.var 71), sl 176 (.lit (3 * h / 4 + 1)), sl 40 (.lit (3 * h / 4)),
    sl 288 (.lit (8 * (3 * h % 4))), sl 704 (.lit (3 * h % 4)), sl 48 (.var 70), sl 56 (.var 72), sl 184 (.var 73), sl 416 (.var 74), sl 408 (.var 75), sl 424 (.var 76),
    sl 432 (.var 77), sl 256 (.var 79), sl 264 (.var 88), sl 520 (.var 89), sl 928 (.var 90), ⟨0, 968, 1, .var 91⟩, sl 552 (.lit (3 * h / 4 * 4)),
    sl 472 (lp (.var 50) (24 * h - 16)), sl 464 (lp (.var 50) (24 * h + 8)), sl 456 (lp (.var 50) (24 * h - 8)), sl 448 (lp (.var 50) (24 * h + 16)),
    sl 480 (lp (.var 50) (24 * h)), sl 536 (.lit s)]

/-- The registers that hold a step's numbers. -/
def bwR (b : Bool) (s p : Nat) : List (Reg64 × Sym) :=
  let h := 2 ^ s
  if b then spR p ++ [(.r14, .var 56), (.r12, .var 58), (.r8, .lit (3 * h / 4)), (.r9, .lit (3 * h / 4 + 1)), (.r10, .lit (2 * h)), (.r11, .var 68), (.rbx, .var 88), (.r15, .var 71)]
  else spR p ++ [(.r14, .lit (3 * h / 4)), (.r11, .lit (3 * h / 4 + 1)), (.r12, .var 86), (.r13, .var 71)]

/-- A block's halves, for the sparse steps, whose registers hold them only inside a block. -/
def hfR (b : Bool) (s : Nat) : List (Reg64 × Sym) := if b then [] else [(.rax, .var 56), (.r15, .var 58), (.rbx, .lit (2 ^ s)), (.rdx, .lit (2 * 2 ^ s)), (.rdi, .var 82)]
def hfR' (b : Bool) (s : Nat) : List (Reg64 × Sym) := if b then [] else [(.rax, .var 56), (.r15, .var 58), (.rbx, .lit (2 ^ s))]
def ixW (b : Bool) : List Write := sl 120 (.var 67) :: if b then [] else [sl 992 (.var 92)]

/-- The frame's slots of four words, each at a multiple of `32` from RSP, and the tables. -/
def fB : List (Sym × Nat) := [alignFact 13 32, alignFact 12 32] ++ [320, 640, 672, 704, 928, 960, 992].map fun o ↦ alignFactAt 0 (o + 8) 32

/-- **A block's start.** -/
def cB (b : Bool) (s p : Nat) : Cut2 :=
  if b then (L p).cut 583 [] [] (bwR true s p ++ [(.rcx, .var 67)]) [] (bwW true s p)
  else (L p).cut 1304 [] [(57, 8)] (bwR false s p ++ [(.r9, .var 67), (.r15, .lit (2 ^ s))]) [] (bwW false s p) [(.var 67, 22, 0)]
/-- **Its number in the layer is known**: as the walk leaves it (`cI0`), and with the sizes of its halves. -/
def cI0 (s p : Nat) : Cut2 :=
  (L p).cut 1326 [(83, 8), (84, 8), (85, 8)] [] (bwR false s p ++ [(.rax, .var 56), (.r15, .var 58), (.rbx, .var 81), (.rdx, .var 80), (.rdi, .var 82), (.rcx, .var 69), (.r9, .var 67)]) []
    (bwW false s p ++ [sl 992 (.var 92)])
def cI (b : Bool) (s p : Nat) : Cut2 :=
  (L p).cut (if b then 586 else 1326) [(83, 8), (84, 8), (85, 8)] [] (bwR b s p ++ hfR b s ++ if b then [(.rcx, .var 67), (.rax, .var 69)] else [(.rcx, .var 69), (.r9, .var 67)]) []
    (bwW b s p ++ if b then [] else [sl 992 (.var 92)])
    [(.bin .add .W64 (.var 73) (.bin .mul .W64 (.un (.zext .W8) .W32 (.var 69)) (.lit 8)), 22, 0),
      (.bin .add .W64 (.var 73) (.bin .mul .W64 (.un (.zext .W8) .W32 (.un (.bytes 1 1) .W64 (.var 69))) (.lit 8)), 23, -2048),
      (.bin .add .W64 (.var 73) (.bin .mul .W64 (.bin .shr .W64 (.var 69) (.lit 16)) (.lit 8)), 24, -4096)]
/-- **Its twiddle is known.** -/
def cW (b : Bool) (s p : Nat) : Cut2 :=
  { (L p).cut (if b then 599 else 1339) [] [] (bwR b s p ++ hfR b s ++ [(if b then .rcx else .r8, .var 78)]) [] (bwW b s p ++ ixW b) [] fB with ret := if b then 656 else 1399 }

def half2 (i : Sym) (o : Int) : List (Sym × Nat × Int) := [(.bin .add .W64 (.var 56) i, 22, o), (.bin .add .W64 (.var 58) i, 23, o)]
def tv4 : List Sym := List.replicate 4 (.var 78)

/-- **The product's loop**: `76` words of each half are done, in `60` turns. -/
def cM (b : Bool) (s p : Nat) : Cut2 :=
  let h := 2 ^ s
  { (L p).cut (if b then 611 else 1355) [] [(57, 32), (59, 32)] (bwR b s p ++ hfR' b s ++ (if b then [(.rcx, .var 60), (.rax, .var 61)] else [(.r8, .var 60), (.rdi, .var 61)]) ++
    [(.rdx, .lit (3 * h / 4 + 1)), (.rsi, .lit (3 * h / 4))] ++ if b then [] else [(.r9, .lit (3 * h / 4 * 4))]) [(.mm5, tv4)] (bwW b s p ++ ixW b)
    (half2 (.bin .mul .W64 (.var 61) (.lit 8)) 0) fB with ret := if b then 656 else 1399 }

/-- **The loop without a product**, an element of each half at a turn: `60` are left, `61` the turn's place. -/
def cX (b : Bool) (s p : Nat) : Cut2 :=
  if b then (L p).cut 735 [] [(57, 24), (59, 24)] (bwR true s p ++ [(.rcx, .var 60), (.rax, .var 61)]) [] (bwW true s p ++ ixW true) (half2 (.var 61) 0)
  else (L p).cut 1436 [] [(57, 24), (59, 24)] (bwR false s p ++ [(.rbx, .var 60), (.rax, .var 61)]) [] (bwW false s p ++ ixW false)
    [(.var 61, 22, 16), (.bin .add .W64 (.var 61) (.var 86), 23, 16)]
/-- **The overlap tests** before its vector form. -/
def cO (b : Bool) (s p : Nat) : Cut2 :=
  (L p).cut (if b then 752 else 1453) [] [] (bwR b s p ++ hfR b s) [] (bwW b s p ++ ixW b)
/-- **Its vector form**, four elements at a turn. -/
def cV (b : Bool) (s p : Nat) : Cut2 :=
  if b then (L p).cut 866 [] [(57, 96), (59, 96)] (bwR true s p ++ [(.rcx, .var 60), (.rax, .var 61)]) [] (bwW true s p ++ ixW true) (half2 (.var 61) 0)
  else (L p).cut 1575 [] [(57, 96), (59, 96)] (bwR false s p ++ [(.rbx, .lit (2 ^ s)), (.rcx, .lit (2 ^ s)), (.rdx, .var 60), (.rax, .var 61)]) [] (bwW false s p ++ ixW false)
    [(.var 61, 22, 0), (.bin .add .W64 (.var 61) (.var 86), 23, 0)]

/-- **After a block.** -/
def cZ (b : Bool) (s p : Nat) : Cut2 :=
  if b then (L p).cut 574 [] [] (bwR true s p) [] (bwW true s p ++ [sl 120 (.var 67)])
  else (L p).cut 1297 [] [] (bwR false s p) [] (bwW false s p ++ [sl 120 (.var 67)])

/-- **The block's number is `2^24` or more**: before the loops that sum the twiddle from the layer's row. -/
def cJ0 (b : Bool) (s p : Nat) : Cut2 :=
  (L p).cut (if b then 711 else 1403) [] [] (bwR b s p ++ hfR b s ++ if b then [(.rax, .var 69)] else [(.rcx, .var 69)]) [] (bwW b s p ++ ixW b)

/-- What a ghost stands for, where a domain of `2^D` positions fixes it: the layer has `n` entries, its row at `70`. -/
def rowG (b : Bool) (D s : Nat) : List (Nat × Sym) :=
  let n := D - 1 - s
  if b then [(70, .ptr 22 0), (71, .ptr 22 (8 * n)), (74, .ptr 22 96), (75, .ptr 22 (8 * (n / 16 * 16))), (76, .ptr 22 (8 * (n / 4 * 4))), (77, .lit (n / 4 * 4)),
    (79, .lit (n / 16 * 16)), (88, .lit n), (89, .lit (8 * n - 8)), (91, .lit 0), (99, .lit n), (100, .lit (n / 4 * 4)), (101, .lit (n / 16 * 16)), (102, .ptr 22 0)]
  else [(70, .ptr 22 0), (71, .ptr 22 (8 * n)), (74, .ptr 22 96), (75, .ptr 22 (8 * (n / 16 * 16))), (76, .ptr 22 (8 * (n / 4 * 4))), (77, .lit (n / 4 * 4)),
    (79, .lit (n / 16 * 16)), (88, .lit n), (89, .lit (8 * n - 8)), (90, .lit n), (91, .lit 0)]
/-- `v` with its ghost written out. -/
def inst (ρ : List (Nat × Sym)) : Sym → Sym
  | .var j => (ρ.lookup j).getD (.var j)
  | v => v
/-- The same state with the ghosts of `ρ` written out: the walk folds the loops. -/
def cJ (b : Bool) (D s p : Nat) : Cut2 :=
  (L p).cut (if b then 711 else 1403) [(70, 8 * (D - 1 - s))] []
    ((bwR b s p ++ hfR b s ++ ((if b then [(.rax, .var 69)] else [(.rcx, .var 69)] : List (Reg64 × Sym)))).map fun q ↦ (q.1, inst (rowG b D s) q.2)) []
    ((bwW b s p ++ ixW b).map fun w ↦ { w with v := inst (rowG b D s) w.v }) [] fB

/-! ### The last words of a half, where they are fewer than four

The code copies them to the frame (`cT1`, the upper half's; `cT2`, the lower half's), computes, and copies back (`cT3`, `cT4`). Ghosts: `84` the place of the lower
half's last words, `85` of the upper half's; `110` to `121` the words of the two halves and of their sum. -/

def tvW (b : Bool) : List Write := (List.range 4).map fun j ↦ sl ((if b then 960 else 992) + 8 * j) (.var 78)
def gs (i n : Nat) : List Sym := (List.range n).map fun j ↦ .var (i + j)
def w4 (o i : Nat) : List Write := (List.range 4).map fun j ↦ sl (o + 8 * j) (.var (i + j))
/-- The words of a step while its last words are in the frame. -/
def tlW (b : Bool) (s p : Nat) : List Write := bwW b s p ++ [sl 120 (.var 67)] ++ tvW b ++ if b then [sl 184 (.var 85), sl 56 (.var 68)] else []
def tlR (b : Bool) (s p : Nat) : List (Reg64 × Sym) :=
  let n := 8 * (3 * 2 ^ s % 4)
  if b then spR p ++ [(.r14, .var 56), (.r12, .var 58), (.r13, .lit n), (.r15, .label "memcpy")] else spR p ++ [(.r14, .var 85), (.r12, .lit n)]

def cT1 (b : Bool) (s p : Nat) : Cut2 :=
  { (L p).cut (if b then 656 else 1399) [] [] (tlR b s p ++ if b then [(.rbx, .lit (3 * 2 ^ s / 4 * 4))] else [(.r13, .lit (3 * 2 ^ s / 4 * 4)), (.rbx, .lit (2 ^ s)), (.r15, .var 58)]) []
    (tlW b s p) [] fB with ret := if b then 671 else 1261 }
def cT2 (b : Bool) (s p : Nat) : Cut2 :=
  { (L p).cut (if b then 671 else 1261) [] [] (tlR b s p ++ (.rbx, .var 84) :: if b then [] else [(.r13, .label "memcpy"), (.r15, .ptr 0 328)]) []
    (tlW b s p ++ w4 (if b then 704 else 672) 110) [] fB with ret := if b then 681 else 1271 }
def cT3 (b : Bool) (s p : Nat) : Cut2 :=
  { (L p).cut (if b then 681 else 1271) [] [] (tlR b s p ++ (.rbx, .var 84) :: if b then [] else [(.r13, .label "memcpy"), (.r15, .ptr 0 328)]) []
    (tlW b s p ++ w4 (if b then 704 else 672) 114 ++ w4 (if b then 928 else 640) 118) [] fB with ret := if b then 703 else 1293 }
def cT4 (b : Bool) (s p : Nat) : Cut2 :=
  (L p).cut (if b then 703 else 1293) [] [] (if b then spR p ++ [(.r14, .var 56), (.r12, .var 58)] else spR p) [] (tlW b s p)

/-! ## The sort of the blocks' numbers, and the distinct ones

`60` and `61` are numbers of words, `63` a word. -/

/-- The registers and the words of the sort. -/
def soR (s p : Nat) : List (Reg64 × Sym) := spR p ++ [(.rsi, .var 54), (.rbx, .var 65), (.r14, .var 52), (.r13, .lit 1024), (.r12, .lit s)]
def soW (s p : Nat) : List Write := stW s p ++ [sl 312 (.var 54)]
def w52 (i : Sym) : Sym := .bin .add .W64 (.var 52) (.bin .mul .W64 i (.lit 8))

/-- **Fewer than `21` blocks**: the parity of their number. -/
def cQ0 (s p : Nat) : Cut2 :=
  (L p).cut 1786 [] [(57, 16)] (spR p ++ [(.rsi, .var 54), (.rbx, .var 65), (.rdi, .var 52), (.r13, .lit 1024), (.r12, .lit s)]) [] (soW s p) [(.var 52, 22, 0)]
/-- **The insertion of the next two words**, `59` the place of the first. -/
def cQ1 (s p : Nat) : Cut2 :=
  (L p).cut 1865 [] [(57, 24)] (soR s p ++ [(.rax, .var 59), (.rdx, pl (.var 59) 8), (.rcx, .var 66)]) [] (soW s p) [(.var 59, 22, 8)]
/-- **The first of them**, `63`, goes down: the free place is `61`, and `64` the word to move there. `z`: the free place is the second word. -/
def insR (s p : Nat) : List (Reg64 × Sym) := soR s p ++ [(.r10, .var 63), (.rdi, .var 64), (.r9, .var 61), (.rcx, .var 66), (.rax, .var 59), (.rdx, pl (.var 59) 8)]
def insA (z : Bool) : List (Sym × Nat × Int) := if z then [(.var 52, 22, 0), (.var 61, 22, 8)] else [(.var 61, 22, 16)]
def cQ2 (z : Bool) (s p : Nat) : Cut2 := (L p).cut 1871 [] [(57, if z then 16 else 24)] (insR s p) [] (soW s p) (insA z)
/-- **The second of them.** -/
def cQ3 (s p : Nat) : Cut2 :=
  (L p).cut 1888 [] [(57, 16)] (soR s p ++ [(.rax, .var 59), (.rdx, pl (.var 59) 8), (.rcx, .var 66)]) [] (soW s p) [(.var 59, 22, 0)]
def cQ4 (z : Bool) (s p : Nat) : Cut2 := (L p).cut 1894 [] [(57, if z then 16 else 24)] (insR s p) [] (soW s p) (insA z)
def cQ5 (s p : Nat) : Cut2 := (L p).cut 1860 [] [] (soR s p ++ [(.rax, .var 59), (.rdx, pl (.var 59) 8), (.rcx, .var 66)]) [] (soW s p)

/-- **The blocks are sorted.** -/
def cR (s p : Nat) : Cut2 := (L p).cut 1819 [] [] (soR s p) [] (soW s p)
/-- After the call of the sort. -/
def cRs (s p : Nat) : Cut2 :=
  (L p).cut 1958 [] [] (spR p ++ [(.r15, .var 54), (.rbx, .var 60), (.r14, .var 52), (.r13, .lit 1024), (.r12, .lit s)]) [] (soW s p)
/-- **The search for the first equal pair**, at `60`. -/
def ddR (s p : Nat) : List (Reg64 × Sym) := spR p ++ [(.rsi, .var 54), (.rbx, .var 65), (.rdi, .var 52), (.rcx, .var 60), (.r13, .lit 1024), (.r12, .lit s)]
def cE1 (s p : Nat) : Cut2 := (L p).cut 1822 [] [(57, 16)] (ddR s p) [] (soW s p) [(w52 (.var 60), 22, 0)]
/-- **The first equal pair is found**: an odd number of words is left, or an even one. -/
def cE2 (s p : Nat) : Cut2 := (L p).cut 1831 [] [(57, 16)] (ddR s p) [] (stW s p)
def cE3 (s p : Nat) : Cut2 :=
  (L p).cut 1840 [] [(57, 24)] (spR p ++ [(.rbx, .var 65), (.rdi, .var 52), (.rcx, .var 60), (.rdx, .var 61)]) [] (stW s p) [(w52 (.var 60), 22, 0)]
/-- **The other words**, two at a turn: `61` are kept of the first `60`. -/
def keR (s p : Nat) : List (Reg64 × Sym) := spR p ++ [(.rbx, .var 66), (.rdi, .var 52), (.rax, .var 60), (.rsi, .var 61), (.r13, .lit 1024), (.r12, .lit s)]
def cE4 (s p : Nat) : Cut2 := (L p).cut 1935 [] [(57, 16), (59, 8)] (keR s p) [] (stW s p) [(w52 (.var 61), 22, 8), (w52 (.var 60), 23, 0)]
def cE5 (e : Bool) (s p : Nat) : Cut2 :=
  (L p).cut (if e then 1939 else 1946) [] [(57, 16), (59, 8)] (keR s p) [] (stW s p) [(w52 (.var 61), 22, 8), (w52 (.var 60), 23, -8)]
/-- **The number of the distinct blocks is known**, `62`. -/
def cU0 (s p : Nat) : Cut2 := (L p).cut 1920 [] [] (spR p ++ [(.rsi, .var 62), (.rdi, .var 52), (.r13, .lit 1024), (.r12, .lit s)]) [] (stW s p)

/-! ## The window's strips -/

/-- **After the steps**: the `free` of `blocks` (`cF2`), of `local` (`cF3`). -/
def cF1 (p : Nat) : Cut2 := { (L p).cut 1960 [] [] (spR p) [] (locW p ++ [sl 296 (.var 54), sl 304 (.var 52)]) with ret := 1967 }
def cF2 (p : Nat) : Cut2 := { (L p).cut 1967 [] [] (spR p ++ [(.r14, .label "free")]) [] (locW p) with ret := 1974 }
def cF3 (p : Nat) : Cut2 := (L p).cut 1974 [] [] (spR p ++ [(.rbx, .lit 1024)]) [] (ownW p)

/-- **Before the division** of the window's number by the rows, of 64 or 32 bits, and after it: `60` and `61`. -/
def cV1 (b : Bool) (p : Nat) : Cut2 :=
  (L p).cut (if b then 1990 else 1985) [] [] (spR p ++ [(.rbx, .lit 1024), (.rax, .var 53), (.rcx, .var 47), (.rdx, .lit 0)]) [] (ownW p)
def cV2 (b : Bool) (p : Nat) : Cut2 := (L p).cut (if b then 1991 else 1986) [] [] (spR p ++ [(.rbx, .lit 1024), (.rax, .var 60), (.rdx, .var 61)]) [] (ownW p)
/-- The words of the strips' loop: `104` the replica, `105` the row. -/
def stpW (p : Nat) : List Write := ownW p ++ [sl 88 (.var 104), sl 120 (.var 105)]
/-- **Before the division** of `1024` by the strip's size, and after it. -/
def cV3 (p : Nat) : Cut2 := (L p).cut 2013 [] [] (spR p ++ [(.rax, .lit 1024), (.r12, .lit 1024), (.r13, .lit 16), (.rdx, .lit 0)]) [] (stpW p)
def cV4 (p : Nat) : Cut2 := (L p).cut 2014 [] [] (spR p ++ [(.rax, .var 60), (.r12, .lit 1024), (.r13, .lit 16), (.rdx, .var 61)]) [] (stpW p)
/-- **The loop over the strips**: `107` the strip, `106` the elements left, `59` the strip's place in `data`. -/
def cG0 (p : Nat) : Cut2 :=
  { (L p).cut 2023 [] [] (spR p ++ [(.r15, .var 107), (.r12, .var 106), (.r13, .lit 16), (.r14, .var 59), (.rbx, .lit 384)]) [] (stpW p) with ret := 2048 }
def cG1 (p : Nat) : Cut2 :=
  (L p).cut 2048 [] [] (spR p ++ [(.r15, lp (.var 107) 1), (.r12, .bin .sub .W64 (.var 106) (.lit 16)), (.r13, .lit 16), (.r14, .var 59), (.rbx, .lit 384)]) [] (stpW p)
/-- **The return.** -/
def cX0 (p : Nat) : Cut2 := (L p).cut 2063 [] [] [(.rbp, .ptr 0 (1104 + p))] [] (pushW p)

/-- **After a refused allocation**: before the call of `handle_error`, which `r` follows. -/
def cNo (i r p : Nat) : Cut2 := { (L p).cut i [] [] [(.rsp, .ptr 0 8)] [] (pushW p) with ret := r }

def panics : List Nat := [335, 1767, 2073, 2077, 2081, 2084, 2088, 2092, 2103, 2109, 2115, 2122, 2127, 2133, 2139, 2145, 2150, 2157, 2163, 2170, 2176, 2180, 2185, 2190]
def cuts : List Nat := [1967, 153, 172, 269, 326, 338, 1985, 1990, 1986, 1991, 2013, 2014, 2023, 2048, 1786, 1865, 1871, 1888, 1894, 1860, 1819, 1822, 1831, 1840, 1935, 1939, 1946, 1920, 1974, 711, 1403, 583, 586, 599, 611, 735, 752, 866, 1326, 1339, 1355, 1436, 1453, 1575, 10, 46, 68, 139, 149, 193, 205, 213, 225, 232, 249, 321, 350, 404, 417, 574, 583, 1297, 1960, 1037, 1720, 1752, 1073, 1109, 1123, 1132, 1304] ++ panics

end

end ProverX64V3Clmul.Whir.FillStrips
