module

public import Elf.X64.Sym.Cfg.Got
public meta import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Whir.PcsOpen
public meta import Bridge.ProverX64V3Clmul.Code.Whir.PcsOpen

/-!
# `pcs::open`'s cuts

The frame (region 0) is 336 bytes below the entry's RSP and the return address: six pushes, 280 bytes and a callee's
return address. In the body RSP is 8 into it, so `x(%rsp)` is at `x + 8`. The opening's call pushes two arguments, so
its return address and its first argument are in the 16 bytes below the frame. They are a region of the cut before it.
Regions 1 and 2 are the `Committed` (RSI, 240 bytes) and the stack's `Vec` (RDX), regions 3 to 5 the GOT slots of
`malloc`, `memcpy` and `free`. The code only reads regions 1 to 5. A cut has its other regions after these.

The cuts, by directive:

- 42: the entry of `WHIR_QUERIES` (region 6, read-only); 45: the entry is read;
- 47, 59: `malloc`'s returns, the folds' and the rates' buffers; 49, 61: the buffer is a region;
- 73, 83, 112, 122: `grow_one`'s returns. The capacities are literal there, so the walks unroll the loop;
- 123: the ladder is built. Its length, capacities and buffers are ghosts;
- 169: the claims' buffer; 198: the claims' loop, claim `i` of the caller (region 6) and its copy (region 7);
  209 and 216: a point's buffer and its copy; 221: the loop's end;
- 229 and 239: the out-of-domain point's buffer and its copy, the last claim's slot (region 6);
- 266: the old point's block is free, the 16 bytes below the frame (region 6); 278: the opening's return;
- 290: the loop that frees the points, a claim (region 6); 295: `free`'s return;
- 296, 301, 306, 311: the claims' block, the rates' and the folds' are free.

Ghosts: 2, 5, 8, 9 the entry's RCX (claims), RDI (`ProverState`), R8 (their number), R9 (the `RingSwitchOpen`);
21 `μ`; 22 `ρ`; 23, 24 the counts' array and its length; 40, 41 the rates' and the folds' buffers; 42 the levels'
number; 43, 44 the two capacities; 45 the claims' buffer; 46 the claims' number plus one; 47 to 50 the old point's
capacity, buffer, length and offset.
-/

namespace ProverAsm.Whir.X64.PcsOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

set_option Elab.async false

@[expose] public section

/-! ## What the cuts share -/

/-- The functions called through GOT slots. -/
def gotSyms : List Label := ["malloc", "memcpy", "free"]

/-- The entry cut. -/
def entry : Cut2 := Cut2.entryGot 336 [(4, 240), (3, 24)] gotSyms

/-- The regions that every cut has. -/
def baseRs : List (Nat × Nat) := [(17, 344), (4, 240), (3, 24), (18, 8), (19, 8), (20, 8)]

/-- The word `v` at `x(%rsp)`. -/
abbrev fw (x : Nat) (v : Sym) : Write := ⟨0, x + 8, 8, v⟩

/-- The return address, the pushed registers and the GOT slots. -/
def keepW : List Write :=
  [⟨0, 336, 8, .var 16⟩, ⟨0, 328, 8, .var 7⟩, ⟨0, 320, 8, .var 15⟩, ⟨0, 312, 8, .var 14⟩, ⟨0, 304, 8, .var 13⟩,
    ⟨0, 296, 8, .var 12⟩, ⟨0, 288, 8, .var 1⟩, ⟨3, 0, 8, .label "malloc"⟩, ⟨4, 0, 8, .label "memcpy"⟩,
    ⟨5, 0, 8, .label "free"⟩]

/-- The arguments that the code stores first: the `Committed`, the stack's `Vec`, the claims and their number. -/
def argW : List Write := keepW ++ [fw 8 (.ptr 1 0), fw 192 (.ptr 2 0), fw 200 (.var 2), fw 40 (.var 8)]

/-- With the counts' length. -/
def lenW : List Write := argW ++ [fw 208 (.var 24)]

/-- With the counts' array, `μ` and the `ProverState`. -/
def cfgW : List Write := lenW ++ [fw 48 (.var 23), fw 72 (.var 21), fw 176 (.var 5)]

/-- A `Vec`'s capacity, pointer and length at `x(%rsp)`. -/
def vecW (x : Nat) (c p l : Sym) : List Write := [fw x c, fw (x + 8) p, fw (x + 16) l]

/-- The `usize`s `vs` from region `r`'s start. -/
def usW (r : Nat) (vs : List Sym) : List Write := vs.mapIdx fun i v => ⟨r, 8 * i, 8, v⟩

/-- The frame below the return address. -/
abbrev dF : Nat × Nat × Nat := (0, 0, 336)

/-- RSP in the body. -/
abbrev sp : Reg64 × Sym := (.rsp, .ptr 0 8)

/-- The GOT slots' regions. -/
def gotL : List (Label × Nat) := [(gotLabel "malloc", 3), (gotLabel "memcpy", 4), (gotLabel "free", 5)]

/-- The three slots that `vmovaps` writes, `144`, `208` and `256` from RSP, are aligned to 16. -/
def alB : List (Sym × Nat) := [alignFactAt 0 152 16, alignFactAt 0 216 16, alignFactAt 0 264 16]

/-- The cut before a call of a stop entry that would return to `j`, its block at `i`, with the registers `r`. -/
def stopC (i j : Nat) (r : List (Reg64 × Sym)) : Cut2 where
  i := i
  rs := [(17, 344)]
  regs := sp :: r
  words := []
  dirty := [dF]
  ret := j

/-! ## The configuration -/

/-- The entry of `WHIR_QUERIES`, at ghost 30 plus ghost 31. -/
def c42 : Cut2 where
  i := 42
  rs := baseRs ++ [(32, 16)]
  regs := [sp, (.rcx, .var 30), (.rax, .var 31), (.r14, .var 22), (.r13, .var 21), (.r15, .var 9), (.r12, .var 5)]
  words := argW
  dirty := [dF]
  labels := gotL
  bounds := alB
  aliases := [(mkAdd64 (.var 30) (.var 31), 6, 0)]
  ro := [1, 2, 3, 4, 5, 6]

/-- The registers across the two calls of `malloc`. -/
def cfgR : List (Reg64 × Sym) :=
  [sp, (.rbp, .var 23), (.r13, .var 21), (.r12, .var 5), (.r14, .var 22), (.r15, .var 9)]

/-- The entry is read: the counts' array (ghost 23) and its length (24). -/
def c45 : Cut2 where
  i := 45
  rs := baseRs
  regs := cfgR
  words := lenW
  dirty := [dF]
  labels := gotL
  bounds := alB
  ro := [1, 2, 3, 4, 5]
  ret := 47

/-- `malloc`'s return: the folds' buffer (ghost 25) or null. -/
def c47 : Cut2 where
  i := 47
  rs := baseRs
  regs := cfgR ++ [(.rax, .var 25)]
  words := lenW
  dirty := [dF]
  labels := gotL
  bounds := alB
  ro := [1, 2, 3, 4, 5]

/-- The folds' buffer is region 6. -/
def c49 : Cut2 where
  i := 49
  rs := baseRs ++ [(25, 8)]
  regs := cfgR ++ [(.rax, .ptr 6 0)]
  words := lenW
  dirty := [dF, (6, 0, 8)]
  labels := gotL
  bounds := alB
  born := [6]
  ro := [1, 2, 3, 4, 5]
  ret := 59

/-- `malloc`'s return: the rates' buffer (ghost 26) or null. -/
def c59 : Cut2 where
  i := 59
  rs := baseRs ++ [(25, 8)]
  regs := [sp, (.rbx, .ptr 6 0), (.r14, .var 22), (.r15, .var 9), (.rax, .var 26)]
  words := cfgW ++ vecW 16 (.lit 1) (.ptr 6 0) (.lit 1) ++ usW 6 [.lit 6]
  dirty := [dF, (6, 0, 8)]
  labels := gotL
  bounds := alB
  born := [6]
  ro := [1, 2, 3, 4, 5]

/-- The rates' buffer is region 7. -/
def c61 : Cut2 where
  i := 61
  rs := baseRs ++ [(25, 8), (26, 8)]
  regs := [sp, (.rbx, .ptr 6 0), (.r14, .var 22), (.r15, .var 9), (.rax, .ptr 7 0)]
  words := cfgW ++ vecW 16 (.lit 1) (.ptr 6 0) (.lit 1) ++ usW 6 [.lit 6]
  dirty := [dF, (6, 0, 8), (7, 0, 8)]
  labels := gotL
  bounds := alB
  born := [6, 7]
  ro := [1, 2, 3, 4, 5]
  ret := 73

/-- `grow_one`'s return: the rates' buffer (region 7, ghost 28) has the capacity `cap` and holds `rates`. -/
def c73 (cap : Sym) (rates : List Sym) : Cut2 where
  i := 73
  rs := baseRs ++ [(25, 8), (28, 32)]
  regs := [sp, (.r14, .var 22), (.rbx, .lit 6), (.r15, .var 9)]
  words := cfgW ++ vecW 16 (.lit 1) (.ptr 6 0) (.lit 1) ++ usW 6 [.lit 6] ++ vecW 80 cap (.ptr 7 0)
      (.lit 1) ++ usW 7 rates
  dirty := [dF, (6, 0, 8), (7, 0, 32)]
  labels := gotL
  bounds := alB
  born := [6, 7]
  ro := [1, 2, 3, 4, 5]
  ret := 83

/-- `grow_one`'s return: the folds' buffer (region 7, ghost 30) has the capacity `cap` and holds `folds`. The rates'
is region 6. -/
def c83 (cap : Sym) (folds : List Sym) : Cut2 where
  i := 83
  rs := baseRs ++ [(28, 32), (30, 32)]
  regs := [sp, (.rbp, .ptr 6 0), (.r15, .var 9)]
  words := cfgW ++ vecW 80 (.lit 4) (.ptr 6 0) (.lit 2) ++ usW 6 [.var 22, .var 35] ++ vecW 16 cap (.ptr 7 0)
      (.lit 1) ++
    usW 7 folds
  dirty := [dF, (6, 0, 32), (7, 0, 32)]
  labels := gotL
  bounds := alB
  born := [6, 7]
  ro := [1, 2, 3, 4, 5]
  ret := 112

/-- The words from the loop on, but the two `Vec`s. -/
def loopW : List Write := cfgW ++ [fw 248 (.var 9)]

/-- `grow_one`'s return at the fifth level: the rates' buffer (region 7, ghost 32). -/
def c112 (cap : Sym) (rates : List Sym) : Cut2 where
  i := 112
  rs := baseRs ++ [(30, 32), (32, 64)]
  regs := [sp, (.rbx, .var 33), (.r12, .lit 4), (.r14, .lit 5), (.r13, .var 34), (.r15, .lit 4)]
  words := loopW ++ vecW 16 (.lit 4) (.ptr 6 0) (.lit 4) ++ usW 6 [.lit 6, .lit 4, .lit 4, .lit 4] ++
    vecW 80 cap (.ptr 7 0) (.lit 4) ++ usW 7 rates
  dirty := [dF, (6, 0, 32), (7, 0, 64)]
  labels := gotL
  bounds := alB
  born := [6, 7]
  ro := [1, 2, 3, 4, 5]
  ret := 122

/-- The rates of the levels `2` to `4`, after the first (`ρ`). -/
def rates4 : List Sym := [.var 22, .var 35, .var 36, .var 34]

/-- `grow_one`'s return at the fifth level: the folds' buffer (region 7, ghost 38). -/
def c122 (cap : Sym) (folds : List Sym) : Cut2 where
  i := 122
  rs := baseRs ++ [(32, 64), (38, 64)]
  regs := [sp, (.rbx, .var 33), (.r14, .lit 5), (.rbp, .ptr 6 0)]
  words := loopW ++ vecW 80 (.lit 8) (.ptr 6 0) (.lit 5) ++ usW 6 (rates4 ++ [.var 37]) ++
    vecW 16 cap (.ptr 7 0) (.lit 4) ++ usW 7 folds
  dirty := [dF, (6, 0, 64), (7, 0, 64)]
  labels := gotL
  bounds := alB
  born := [6, 7]
  ro := [1, 2, 3, 4, 5]
  ret := 112

/-! ### Around `grow_one`

The block that `grow_one` moves is no region of the cuts at the call: `realloc` may unmap it. `d72` is the state at the
call, with the other block as region 6. `b73` is the return, and `n73` is `b73` with the new block as region 7. -/

/-- The dirty ranges of the blocks `rs`, the regions from `j` on. -/
def dirtyFrom (j : Nat) : List (Nat × Nat) → List (Nat × Nat × Nat)
  | [] => []
  | q :: qs => (j, 0, q.2) :: dirtyFrom (j + 1) qs

/-- A cut around a call of `grow_one`, the blocks `rs` its regions from 6 on. -/
def gCut (i : Nat) (rs : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (words : List Write) (ret : Nat) : Cut2 where
  i := i
  rs := baseRs ++ rs
  regs := regs
  words := words
  dirty := dF :: dirtyFrom 6 rs
  labels := gotL
  bounds := alB
  born := List.range' 6 rs.length
  ro := [1, 2, 3, 4, 5]
  ret := ret

/-- The registers at the call: RDI the `Vec` at `x(%rsp)`. -/
def callR (x : Nat) (rs : List (Reg64 × Sym)) : List (Reg64 × Sym) := [(.rsp, .ptr 0 0), (.rdi, .ptr 0 (x + 8 : Nat))]
    ++ rs

def r73 : List (Reg64 × Sym) := [(.r14, .var 22), (.rbx, .lit 6), (.r15, .var 9)]

/-- The words at the first call: the rates' `Vec` has the capacity `cap` and the block `p`. -/
def w73' (cap p : Sym) : List Write :=
  cfgW ++ vecW 16 (.lit 1) (.ptr 6 0) (.lit 1) ++ usW 6 [.lit 6] ++ vecW 80 cap p (.lit 1)

def d72 : Cut2 := gCut 72 [(25, 8)] (callR 80 r73) (w73' (.lit 1) (.var 27)) 73
def b73 : Cut2 := gCut 73 [(25, 8)] (sp :: r73) (w73' (.var 29) (.var 28)) 83
def n73 : Cut2 := gCut 73 [(25, 8), (28, 32)] (sp :: r73) (w73' (.var 29) (.ptr 7 0)) 83

def r83 : List (Reg64 × Sym) := [(.rbp, .ptr 6 0), (.r15, .var 9)]

/-- The words at the second call. -/
def w83' (cap p : Sym) : List Write :=
  cfgW ++ vecW 80 (.lit 4) (.ptr 6 0) (.lit 2) ++ usW 6 [.var 22, .var 35] ++ vecW 16 cap p (.lit 1)

def d82 : Cut2 := gCut 82 [(28, 32)] (callR 16 r83) (w83' (.lit 1) (.var 31)) 83
def b83 : Cut2 := gCut 83 [(28, 32)] (sp :: r83) (w83' (.var 29) (.var 30)) 112
def n83 : Cut2 := gCut 83 [(28, 32), (30, 32)] (sp :: r83) (w83' (.var 29) (.ptr 7 0)) 112

def r112 : List (Reg64 × Sym) :=
  [(.rbx, .var 33), (.r12, .lit 4), (.r14, .lit 5), (.r13, .var 34), (.r15, .lit 4)]

/-- The words at the third call. -/
def w112' (cap p : Sym) : List Write :=
  loopW ++ vecW 16 (.lit 4) (.ptr 6 0) (.lit 4) ++ usW 6 [.lit 6, .lit 4, .lit 4, .lit 4] ++ vecW 80 cap p (.lit 4)

def d111 : Cut2 := gCut 111 [(30, 32)] (callR 80 r112) (w112' (.lit 4) (.var 39)) 112
def b112 : Cut2 := gCut 112 [(30, 32)] (sp :: r112) (w112' (.var 31) (.var 32)) 122
def n112 : Cut2 := gCut 112 [(30, 32), (32, 64)] (sp :: r112) (w112' (.var 31) (.ptr 7 0)) 122

def r122 : List (Reg64 × Sym) := [(.rbx, .var 33), (.r14, .lit 5), (.rbp, .ptr 6 0)]

/-- The words at the fourth call. -/
def w122' (cap p : Sym) : List Write :=
  loopW ++ vecW 80 (.lit 8) (.ptr 6 0) (.lit 5) ++ usW 6 (rates4 ++ [.var 37]) ++ vecW 16 cap p (.lit 4)

def d121 : Cut2 := gCut 121 [(32, 64)] (callR 16 r122) (w122' (.lit 4) (.var 31)) 122
def b122 : Cut2 := gCut 122 [(32, 64)] (sp :: r122) (w122' (.var 39) (.var 38)) 112
def n122 : Cut2 := gCut 122 [(32, 64), (38, 64)] (sp :: r122) (w122' (.var 39) (.ptr 7 0)) 112

/-- The ladder is built. -/
def c123 : Cut2 where
  i := 123
  rs := baseRs
  regs := [sp, (.r14, .var 42)]
  words := loopW ++ vecW 80 (.var 43) (.var 40) (.var 42) ++ vecW 16 (.var 44) (.var 41) (.var 42)
  dirty := [dF]
  labels := gotL
  bounds := alB
  ro := [1, 2, 3, 4, 5]
  ret := 169

/-! ## The claims -/

/-- The words from the claims' buffer on: the `WhirConfig` at `80(%rsp)`, the two buffers to free. -/
def confW : List Write :=
  keepW ++ [fw 8 (.ptr 1 0), fw 192 (.ptr 2 0), fw 72 (.var 21), fw 176 (.var 5), fw 248 (.var 9)] ++
    vecW 80 (.var 43) (.var 40) (.var 42) ++ vecW 104 (.var 44) (.var 41) (.var 42) ++
    [fw 128 (.var 23), fw 136 (.var 24), fw 56 (.var 40)]

/-- With the caller's claims and the out-of-domain claim's point (`47` to `50`). -/
def oodW : List Write :=
  confW ++ [fw 200 (.var 2), fw 40 (.var 8), fw 184 (.var 47), fw 64 (.var 48), fw 256 (.var 49), fw 264 (.var 50),
    fw 240 (.var 49)]

/-- `malloc`'s return: the claims' buffer (ghost 45) or null. -/
def c169 : Cut2 where
  i := 169
  rs := baseRs
  regs := [sp, (.rax, .var 45), (.r15, .var 46), (.r13, .var 43), (.rbx, .var 61)]
  words := oodW
  dirty := [dF]
  labels := gotL
  bounds := alB
  ro := [1, 2, 3, 4, 5]

/-- With the claims' `Vec` at `16(%rsp)` and its parts. -/
def clW : List Write :=
  oodW ++ [fw 16 (.var 46), fw 24 (.var 45), fw 232 (.var 46), fw 168 (.var 43), fw 48 (.var 45)]

/-- The regions of claim `i`: the caller's, the copy. -/
def loopRs : List (Nat × Nat) := baseRs ++ [(53, 56), (54, 56)]

/-- The two claims at the code's addresses. -/
def loopAl : List (Sym × Nat × Int) := [(mkAdd64 (.var 2) (.var 51), 6, 32), (mkAdd64 (.var 45) (.var 51), 7, 32)]

/-- The loop's head: R12 is `56 · i + 32`, RBP `i`. -/
def c198 : Cut2 where
  i := 198
  rs := loopRs
  regs := [sp, (.r12, .var 51), (.rbp, .var 52), (.rcx, .var 8), (.rdx, .var 2), (.rax, .var 45)]
  words := clW
  dirty := [dF, (7, 0, 56)]
  labels := gotL
  bounds := alB
  born := [7]
  aliases := loopAl
  ro := [1, 2, 3, 4, 5, 6]
  ret := 209

/-- A point that is not empty: its length (58), its offset's word (59). -/
def ptW : List Write := clW ++ [fw 208 (.var 58), fw 216 (.var 59)]

/-- `malloc`'s return: the point's buffer (ghost 55) or null. RBX is its size, R13 the caller's point. -/
def c209 : Cut2 where
  i := 209
  rs := loopRs
  regs := [sp, (.r12, .var 51), (.rbp, .var 52), (.rax, .var 55), (.rbx, .var 56), (.r13, .var 57), (.r14, .var 58)]
  words := ptW
  dirty := [dF, (7, 0, 56)]
  labels := gotL
  bounds := alB
  born := [7]
  aliases := loopAl
  ro := [1, 2, 3, 4, 5, 6]
  ret := 216

/-- `memcpy`'s return. -/
def c216 : Cut2 where
  i := 216
  rs := loopRs
  regs := [sp, (.r12, .var 51), (.rbp, .var 52), (.r15, .var 55), (.r14, .var 58)]
  words := ptW
  dirty := [dF, (7, 0, 56)]
  labels := gotL
  bounds := alB
  born := [7]
  aliases := loopAl
  ro := [1, 2, 3, 4, 5, 6]

/-- The loop's end. -/
def c221 : Cut2 where
  i := 221
  rs := baseRs
  regs := [sp, (.rax, .var 45)]
  words := clW
  dirty := [dF]
  labels := gotL
  bounds := alB
  ro := [1, 2, 3, 4, 5]
  ret := 229

/-- `malloc`'s return: the out-of-domain point's buffer (ghost 60) or null. -/
def c229 : Cut2 where
  i := 229
  rs := baseRs
  regs := [sp, (.rax, .var 60), (.rbx, .var 61), (.rbp, .var 49)]
  words := clW
  dirty := [dF]
  labels := gotL
  bounds := alB
  ro := [1, 2, 3, 4, 5]
  ret := 239

/-- `memcpy`'s return; the last claim's slot is region 6. -/
def c239 : Cut2 where
  i := 239
  rs := baseRs ++ [(62, 56)]
  regs := [sp, (.r15, .var 60), (.rbp, .var 49), (.r14, .ptr 1 0), (.r12, .var 5), (.r13, .var 21)]
  words := clW
  dirty := [dF, (6, 0, 56)]
  labels := gotL
  bounds := alB
  born := [6]
  aliases := [(mkAdd64 (.var 45) (mkBin .mul .W64 (.var 8) (.lit 56)), 6, 0)]
  ro := [1, 2, 3, 4, 5]
  ret := 266

/-! ## The opening and the return -/

/-- The words that the code after the opening reads. -/
def endW : List Write := confW ++ [fw 144 (.var 46), fw 152 (.var 45), fw 160 (.var 46), fw 168 (.var 43)]

/-- The old point's block is free. -/
def c266 : Cut2 where
  i := 266
  rs := baseRs ++ [(63, 16)]
  regs := [sp, (.r12, .var 5), (.r13, .var 21)]
  words := endW
  dirty := [dF, (6, 0, 16)]
  born := [6]
  aliases := [(.ptr 0 (-8), 6, 8), (.ptr 0 (-16), 6, 0)]
  labels := gotL
  bounds := alB
  ro := [1, 2, 3, 4, 5]
  ret := 278

/-- The opening's return: RAX the result (ghost 70). -/
def c278 : Cut2 where
  i := 278
  rs := baseRs
  regs := [(.rsp, .ptr 0 (-8)), (.rax, .var 70), (.r15, .var 46), (.r14, .var 45)]
  words := endW
  dirty := [dF]
  labels := gotL
  bounds := alB
  ro := [1, 2, 3, 4, 5]

/-- The registers of the loop that frees the points: R12 (ghost 71) is 8 into the claim, R15 (72) counts down, RBX
(73) is the result. -/
def freeR : List (Reg64 × Sym) :=
  [sp, (.r12, .var 71), (.r13, .label "free"), (.r15, .var 72), (.rbx, .var 73), (.r14, .var 45)]

/-- The loop's head: the claim is region 6. -/
def c290 : Cut2 where
  i := 290
  rs := baseRs ++ [(74, 56)]
  regs := freeR
  words := endW
  dirty := [dF, (6, 0, 56)]
  labels := gotL
  bounds := alB
  born := [6]
  aliases := [(.var 71, 6, 8)]
  ro := [1, 2, 3, 4, 5]
  ret := 295

/-- `free`'s return. -/
def c295 : Cut2 where
  i := 295
  rs := baseRs
  regs := freeR
  words := endW
  dirty := [dF]
  labels := gotL
  bounds := alB
  ro := [1, 2, 3, 4, 5]

/-- The points are free. -/
def c296 : Cut2 where
  i := 296
  rs := baseRs
  regs := [sp, (.rbx, .var 73), (.r14, .var 45)]
  words := endW
  dirty := [dF]
  labels := gotL
  bounds := alB
  ro := [1, 2, 3, 4, 5]
  ret := 301

/-- A cut after a `free` of the end: `free`'s return at `i`, the next `free`'s at `j`. -/
def cEnd (i j : Nat) : Cut2 where
  i := i
  rs := baseRs
  regs := [sp, (.rbx, .var 73)]
  words := endW
  dirty := [dF]
  labels := gotL
  bounds := alB
  ro := [1, 2, 3, 4, 5]
  ret := j

/-- The directives that end a walk: the cuts, and the blocks of the stops and of the paths that no admissible input
takes. -/
def cuts : List Nat :=
  [42, 45, 49, 61, 123, 198, 221, 290, 296, 156, 321, 329, 335, 341, 346, 348, 361, 371, 376, 378, 242, 266, 301,
      306, 311]

end

end ProverAsm.Whir.X64.PcsOpen
