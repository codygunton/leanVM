module

public import ProverAsm.Whir.X64.Ring.Cuts

/-!
# The ring switch inlined into `open_batch_mixed_whir_stacked`: the coordinate weights' cuts

After the challenges' copy (`cA`, directive 1369) the code tabulates the map `Φ` on the `192` coordinate basis
elements (`.LBB648_198`, `w` in RSI and at `32(%rsp)`), each weight to `5248 + 24 w(%rsp)`:

- the basis element `x^(w mod 64)` in limb `w / 64` (`640(%rsp)`, the limb's word stored at the index `w >> 6`);
- `Ψ` (`.LBB648_199`, R9 `24 b`): the sum in RBX, RDI, R8 of `g_b v`, `v` squared each step (XMM2, R10), `g_b`
  the challenge `8 + b` at `10080(%rsp)`;
- `Φ` (`.LBB648_201`, R9 `24 p`): the sum in XMM2, R10 of `f_p` (the challenge `p` at `9888(%rsp)`) times the
  stage's value, saved in R11, R14 and `24(%rsp)` before the eight squarings of `.LBB648_202` (EBP).

The regions: the claims' and samples' (`rsB`), the frame (region 0) cut to its first `5256` bytes, below the
weights at `5248(%rsp)`; the tables `.LCPI648_0` (region 6, base ghost 110, the reduction's nibbles) and
`.LCPI648_1` (region 7, base ghost 111, the squaring's shifts `3`, `4`), read-only, placed by aliases of their
labels; the frame past the weights (region 8, base ghost 160, from `9856(%rsp)`), where the challenges and the
slices are. The weights' `4608` bytes are no region of the loops: the code stores weight `w` at `5248 + 8 RAX`
(`3 w`), an index no slot of the frame can hold, and at its store (`cW`) its 24 bytes are a region of their own
(9, base ghost 144), placed by the address's alias. The loops read the frame past the weights at `RSP` plus an
index (`10080(%rsp,%r9)`): in `Ψ`'s and `Φ`'s loops `RSP` is an alias into region 8.

Ghosts: `w` 112, `.LCPI648_1`'s words in XMM1 113 and 114; at the loops' heads R9 115, the sums 116 to 118
(RBX, RDI, R8), the value 119 (R10) and 120, 121 (XMM2); at the squarings EBP 122, the stage's saved value
134 (R11), 135 (R14), 136 (`24(%rsp)`), `f_p` 137, 138 (XMM3) and 139 (R15).
-/

namespace ProverAsm.Whir.X64.Ring

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The loops' jumps (`jumpTable code` restricted). -/
def jtL : List (Nat × Nat) := [(1495, 1390), (1563, 1508), (1619, 1500), (1626, 1374)]

/-- The loops' cuts: the tables' loads (1372), the heads of `.LBB648_198`, `.LBB648_199`, `.LBB648_201`,
`.LBB648_202`, `Ψ`'s product's coefficients (1423) and its value's spread limbs (1457), the stage's squarings'
end (1564) and `Φ`'s product's coefficients (1594), the weight's store (1622) and the stop (1627). -/
def cutsL : List Nat := [1372, 1374, 1390, 1423, 1457, 1500, 1508, 1564, 1594, 1622, 1627]

/-- The tables' labels. -/
def tabA : Label := ".LCPI648_0"
def tabB : Label := ".LCPI648_1"

/-- The regions: `rsB`, the two tables. -/
def rsL : List (Nat × Nat) := [(17, 5256)] ++ rsB.drop 1 ++ [(110, 16), (111, 16), (160, 8152)]

/-- The frame's ranges the loops may change: the claims' and samples' below the weights (`dirtyC`), past them
(the challenges' and the slices' copies, region 8), and the sponge. -/
def dirtyL : List (Nat × Nat × Nat) :=
  dirtyC.filter (fun q => decide (q.2.2 ≤ 5256)) ++ [(8, 32, 416), (8, 424, 1960), (4, 0, 240)]

/-- `RSP`, an alias into the frame past the weights. -/
def rspAl : Sym × Nat × Int := (.ptr 0 8, 8, -9856)

/-- The tables, regions 6 and 7 at their labels. -/
def tabAl : List (Sym × Nat × Int) := [(.label tabA, 6, 0), (.label tabB, 7, 0)]

/-- The tables' `vmovdqa` loads: 16-byte aligned. -/
def alignT : List (Sym × Nat) := [alignFactAt 6 0 16, alignFactAt 7 0 16]

/-- XMM0 zero, the basis element's first 16 bytes. -/
def xmm0Z : RegMm × List Sym := (.mm0, [.lit 0, .lit 0])

/-- XMM1 `.LCPI648_1`'s words. -/
def xmm1T : RegMm × List Sym := (.mm1, [.var 113, .var 114])

/-- The words the loops keep: the samples', and `w` at `32(%rsp)` (`40` in the frame). -/
def keepL : List Write := keepW ++ [⟨0, 40, 8, .var 112⟩]

/-- The loops' cut over the full frame. -/
def loopC (i : Nat) (regs : List (Reg64 × Sym)) (vregs : List (RegMm × List Sym)) (words : List Write)
    (bounds : List (Sym × Nat)) (al : List (Sym × Nat × Int) := []) : Cut2 where
  i := i
  rs := rsL
  regs := regs
  vregs := vregs
  words := words
  bounds := bounds
  aliases := tabAl ++ al
  dirty := dirtyL
  labels := labs
  ro := [1, 2, 3, 6, 7]
  born := [5]

/-- **Before the tables' loads** (1372): RSI `0`, RDX the spread mask, XMM0 zero. -/
def cL : Cut2 :=
  loopC 1372 [(.rsp, .ptr 0 8), (.rsi, .lit 0), (.rdx, .lit 0x5555555555555555)] [xmm0Z] keepW alignT

/-- `w >> 6`, the limb of the basis element. -/
def limbS : Sym := .bin .shr .W64 (.var 112) (.lit 6)

/-- **The weights' head** (`.LBB648_198`, 1374): RSI `w`. -/
def hO : Cut2 :=
  loopC 1374 [(.rsp, .ptr 0 8), (.rsi, .var 112), (.rdx, .lit 0x5555555555555555)] [xmm0Z, xmm1T] keepW
    (alignFactAt 0 648 16 :: alignT ++ [(limbS, 3)])

/-- **`Ψ`'s head** (`.LBB648_199`, 1390): R9 `24 b`, the sum in RBX, RDI, R8, the value in XMM2 and R10. -/
def hG : Cut2 :=
  loopC 1390 [(.rsp, .ptr 0 8), (.rdx, .lit 0x5555555555555555), (.r9, .var 115), (.rbx, .var 116),
      (.rdi, .var 117), (.r8, .var 118), (.r10, .var 119)]
    [xmm0Z, xmm1T, (.mm2, [.var 120, .var 121])] keepL (alignT ++ [(.var 115, 169)]) [rspAl]

/-- **`Ψ`'s product's coefficients** (1423): `g_b · v` unreduced, the low words of `c0`, `c1` in XMM3 (125, 126),
their high words in XMM4 (127, 128), `c2`'s in XMM2 (129, 130); `.LCPI648_0` in XMM8 (131, 132); `v`'s limbs in
RAX, R11, R10. -/
def pG : Cut2 :=
  loopC 1423 [(.rsp, .ptr 0 8), (.rdx, .lit 0x5555555555555555), (.r9, .var 115), (.rbx, .var 116),
      (.rdi, .var 117), (.r8, .var 118), (.r10, .var 119), (.rax, .var 120), (.r11, .var 121)]
    [xmm0Z, xmm1T, (.mm3, [.var 125, .var 126]), (.mm4, [.var 127, .var 128]), (.mm2, [.var 129, .var 130]),
      (.mm8, [.var 131, .var 132])] keepL (alignT ++ [(.var 115, 169)])

/-- **`v`'s spread limbs** (1457): the sum in RBX, RDI, R8 (145 to 147); the halves of `v`'s limbs spread to the
even bits, R14, RAX (`v0`, 148, 149), RCX, R11 (`v1`, 150, 151), R15, R10 (`v2`, 152, 153). -/
def sG : Cut2 :=
  loopC 1457 [(.rsp, .ptr 0 8), (.rdx, .lit 0x5555555555555555), (.r9, .var 115), (.rbx, .var 145),
      (.rdi, .var 146), (.r8, .var 147), (.r14, .var 148), (.rax, .var 149), (.rcx, .var 150), (.r11, .var 151),
      (.r15, .var 152), (.r10, .var 153)]
    [xmm0Z, xmm1T] keepL (alignT ++ [(.var 115, 169)])

/-- **`Φ`'s head** (`.LBB648_201`, 1500): R9 `24 p`, the stage's value in RBX, RDI, R8, the sum in XMM2 and
R10. -/
def hF : Cut2 :=
  loopC 1500 [(.rsp, .ptr 0 8), (.rdx, .lit 0x5555555555555555), (.r9, .var 115), (.rbx, .var 116),
      (.rdi, .var 117), (.r8, .var 118), (.r10, .var 119)]
    [xmm0Z, xmm1T, (.mm2, [.var 120, .var 121])] keepL (alignT ++ [(.var 115, 169)]) [rspAl]

/-- **A squaring** (`.LBB648_202`, 1508): EBP the squarings left, the value in RBX, RDI, R8; the stage's value
saved in R11, R14 and `24(%rsp)` (`32` in the frame), `f_p` in XMM3 and R15. -/
def hS : Cut2 :=
  loopC 1508 [(.rsp, .ptr 0 8), (.rdx, .lit 0x5555555555555555), (.r9, .var 115), (.rbx, .var 116),
      (.rdi, .var 117), (.r8, .var 118), (.r10, .var 119), (.rbp, .var 122), (.r11, .var 134), (.r14, .var 135),
      (.r15, .var 139)]
    [xmm0Z, xmm1T, (.mm2, [.var 120, .var 121]), (.mm3, [.var 137, .var 138])]
    (keepL ++ [⟨0, 32, 8, .var 136⟩]) alignT

/-- **The stage's squarings' end** (1564): the next stage's value in RBX, RDI, R8 (116 to 118); the stage's value
saved in R11, R14 and `24(%rsp)` (134 to 136), `f_p` in XMM3 and R15 (137 to 139). -/
def eF : Cut2 :=
  loopC 1564 [(.rsp, .ptr 0 8), (.rdx, .lit 0x5555555555555555), (.r9, .var 115), (.rbx, .var 116),
      (.rdi, .var 117), (.r8, .var 118), (.r10, .var 119), (.r11, .var 134), (.r14, .var 135), (.r15, .var 139)]
    [xmm0Z, xmm1T, (.mm2, [.var 120, .var 121]), (.mm3, [.var 137, .var 138])]
    (keepL ++ [⟨0, 32, 8, .var 136⟩]) alignT

/-- **`Φ`'s product's coefficients** (1594): `f_p · s` unreduced, the low words of `c0`, `c1` in XMM4 (125, 126),
their high words in XMM5 (127, 128), `c2`'s in XMM3 (129, 130); R9 past `f_p`. -/
def pF : Cut2 :=
  loopC 1594 [(.rsp, .ptr 0 8), (.rdx, .lit 0x5555555555555555), (.r9, .var 115), (.rbx, .var 116),
      (.rdi, .var 117), (.r8, .var 118), (.r10, .var 119)]
    [xmm0Z, xmm1T, (.mm2, [.var 120, .var 121]), (.mm4, [.var 125, .var 126]), (.mm5, [.var 127, .var 128]),
      (.mm3, [.var 129, .var 130])] keepL alignT

/-- The weight's address less `5248`: `RSP + 8 (3 w)`. -/
def outS : Sym := .bin .add .W64 (.ptr 0 8) (.bin .mul .W64 (.var 143) (.lit 8))

/-- **The weight's store** (1622): the weight's slot region 9 (base ghost 144) at RAX `3 w` (ghost 143); the
weight in XMM2 and R10. -/
def cW : Cut2 where
  i := 1622
  rs := rsL ++ [(144, 24)]
  regs := [(.rsp, .ptr 0 8), (.rdx, .lit 0x5555555555555555), (.rsi, .var 112), (.rax, .var 143),
    (.r10, .var 119)]
  vregs := [xmm0Z, xmm1T, (.mm2, [.var 120, .var 121])]
  words := keepL
  aliases := tabAl ++ [(outS, 9, -5248)]
  dirty := dirtyL
  labels := labs
  ro := [1, 2, 3, 6, 7]
  born := [5]

/-- **The stop** (1627): the weights stored. -/
def cZ : Cut2 := loopC 1627 [(.rsp, .ptr 0 8)] [] keepW []

end

end ProverAsm.Whir.X64.Ring
