module

public import ProverX64V3Clmul.Whir.ChunkWalk.Kit
public import ProverAsm.Field.F192Lanes

/-!
# `induce_basis`' packed weights: the trampoline's cuts

The code runs, for each chunk `t` of the claim (`cH`), the count of chunks (`cD`, `cQ`), the chunk's bounds (`cC`), then the chunk's packs (`cG`). A pack is
eight weights. Each weight has its own block: the block `bC q` multiplies weight `q` of the pack by its entry of `high`; past the last query the weights
are zeros. Then the pack is stored (`cS`). `cX` is the epilogue.

The frame (region `0`) has `120` bytes below the return address: `72` of locals and six pushes. Its locals: the chunk (`8`), `lo`'s and `log_msg_cols`'
addresses (`16`, `24`), the environment (`32`), `stop` (`40`), the chunk's end (`48`), the third limbs of weights `0` and `1` (`56`, `64`).

Ghosts: `18` the product's table; `20` to `22` the environment, its `e` and the view; `23` to `25` the buffer, the width, the length; `26`, `27` the closure
and its captures; `28`, `29` the weights and their number; `30` to `32` the vector `high`, the words `log_msg_cols` and `lo`; `33`, `34` `high`'s buffer and
length; `35`, `36` the two words. Then `50` the chunk, `51` its first pack, `53` its end, `54` the pack's last index, `55` the pack's offset, `56` the
weight, `57` its entry of `high`, `58` the pack's place, `59` the weight's index, and from `70` on the limbs of the pack's weights.
-/

namespace ProverX64V3Clmul.Whir.InducePacked

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.ChunkWalk
open ProverAsm.Field.Lanes (tab0 tab1 tabV)

@[expose] public section

/-- **What every cut has.** -/
def L : Lay where
  F := 120
  ro := [(20, 8), (21, 16), (22, 24), (26, 8), (27, 40), (30, 24), (31, 8), (32, 8), (18, 16)]
  labs := [(".LCPI686_0", 9)]
  words := [⟨1, 0, 8, .ptr 2 0⟩, ⟨2, 0, 8, .ptr 4 0⟩, ⟨2, 8, 8, .ptr 3 0⟩, ⟨3, 0, 8, .var 23⟩, ⟨3, 8, 8, .var 24⟩, ⟨3, 16, 8, .var 25⟩,
    ⟨4, 0, 8, .ptr 5 0⟩, ⟨5, 0, 8, .var 28⟩, ⟨5, 8, 8, .var 29⟩, ⟨5, 16, 8, .ptr 6 0⟩, ⟨5, 24, 8, .ptr 7 0⟩, ⟨5, 32, 8, .ptr 8 0⟩,
    ⟨6, 8, 8, .var 33⟩, ⟨6, 16, 8, .var 34⟩, ⟨7, 0, 8, .var 35⟩, ⟨8, 0, 8, .var 36⟩, ⟨9, 0, 8, .lit tab0⟩, ⟨9, 8, 8, .lit tab1⟩]
  N := 40

/-- The caller's registers and the return address, in the frame. -/
def pushW : List Write :=
  [⟨0, 120, 8, .var 16⟩, ⟨0, 112, 8, .var 7⟩, ⟨0, 104, 8, .var 15⟩, ⟨0, 96, 8, .var 14⟩, ⟨0, 88, 8, .var 13⟩, ⟨0, 80, 8, .var 12⟩, ⟨0, 72, 8, .var 1⟩]

def cE : Cut2 := L.entry [(.var 5, 1, 0)] [alignFact 9 16]

/-- The words of the loop over the chunks: `stop`, the environment. -/
def loopW : List Write := pushW ++ [⟨0, 40, 8, .var 3⟩, ⟨0, 32, 8, .ptr 2 0⟩]

def tabR : List (RegMm × List Sym) := [(.mm0, tabV)]

/-- **A chunk's start.** -/
def cH : Cut2 := L.cut 22 [] none [(.rsp, .ptr 0 0), (.rbp, .var 50), (.rax, .ptr 2 0)] tabR loopW

/-- The registers of the chunk's bounds. -/
def divR : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 0), (.rbp, .var 50), (.rcx, .ptr 4 0), (.rsi, .ptr 3 0), (.rdi, .var 25), (.r8, .var 24)]

/-- **Before a division** of the length by the width, of 64 or 32 bits. -/
def cD64 : Cut2 := L.cut 35 [] none (divR ++ [(.rax, .var 25), (.rdx, .lit 0)]) tabR loopW
def cD32 : Cut2 := L.cut 57 [] none (divR ++ [(.rax, .un .trunc .W32 (.var 25)), (.rdx, .lit 0)]) tabR loopW

/-- **After a division.** -/
def cQ (i : Nat) : Cut2 := L.cut i [] none (divR ++ [(.rax, .var 60), (.rdx, .var 61)]) tabR loopW

/-- **The chunk's bounds.** -/
def cC : Cut2 := L.cut 40 [] none divR tabR loopW

/-- The registers of the loop over a chunk's packs. -/
def packR : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 0), (.rbp, .var 50), (.r9, .var 28), (.r10, .var 29), (.rbx, .ptr 7 0), (.r15, .ptr 6 0), (.r12, .var 54), (.r13, .var 55)]

def packW : List Write := loopW ++ [⟨0, 8, 8, .var 51⟩, ⟨0, 48, 8, .var 53⟩, ⟨0, 24, 8, .ptr 7 0⟩, ⟨0, 16, 8, .ptr 8 0⟩]

/-- **A pack's start.** -/
def cG : Cut2 := L.cut 114 [] none (packR ++ [(.r11, .ptr 8 0)]) tabR packW

/-- Limb `l` of the pack's weight `q`. -/
def vS (q l : Nat) : Sym := .var (70 + 3 * q + l)

/-- The vector register of weight `q`'s first two limbs. -/
def vecOf (q : Nat) : RegMm := [RegMm.mm2, .mm1, .mm4, .mm3, .mm6, .mm5, .mm8, .mm7].getD q .mm0

/-- The register of weight `q`'s third limb. -/
def gprOf (q : Nat) : Reg64 := [Reg64.r14, .rcx, .r8, .rdx, .r14, .r11, .rsi, .rax].getD q .rax

/-- The directives of the eight blocks. -/
def blockAt (q : Nat) : Nat := [119, 168, 211, 260, 303, 397, 348, 443].getD q 0

/-- The weights whose third limb is in the frame at block `q`: none, `1`, or `0` and `1`. -/
def spilled (q : Nat) : List Nat := if q < 2 then [] else if q < 4 then [1] else [0, 1]

/-- The third limbs at block `q`. -/
def thirdR (q : Nat) : List (Reg64 × Sym) := ((List.range q).filter fun j ↦ !(spilled q).contains j).map fun j ↦ (gprOf j, vS j 2)
def thirdW (q : Nat) : List Write := (spilled q).map fun j ↦ ⟨0, 56 + 8 * j, 8, vS j 2⟩

/-- The first two limbs at block `q`. -/
def firstV (q : Nat) : List (RegMm × List Sym) := (List.range q).map fun j ↦ (vecOf j, [vS j 0, vS j 1])

/-- The register already zero for the weight after an even block's. -/
def zeroV (q : Nat) : List (RegMm × List Sym) :=
  ([(0, .mm1), (2, .mm3), (3, .mm3), (4, .mm5), (5, .mm5), (6, .mm7), (7, .mm7)].filter fun p ↦ p.1 == q).map fun p ↦ (p.2, [.lit 0, .lit 0])

/-- `log_msg_cols - lo`, as the code computes it. -/
def shS : Sym := .bin .sub .W32 (.un (.bytes 0 4) .W64 (.var 35)) (.un (.bytes 0 4) .W64 (.var 36))

/-- The index in `high` of weight `i` at chunk `t`: `(i << k) | t`. -/
def idxS (i : Sym) : Sym := .bin .or .W64 (.bin .shl .W64 i shS) (.var 50)

/-- **The block of weight `q`**: region `10` the weight, region `11` its entry of `high`. -/
def bC (q : Nat) : Cut2 :=
  L.cut (blockAt q) [(56, 24), (57, 8)] none
    (packR ++ (if q < 6 then [(.r11, .ptr 8 0)] else []) ++ (if q < 7 then [(.rax, .var 59)] else []) ++ thirdR q)
    (tabR ++ firstV q ++ zeroV q) (packW ++ thirdW q)
    [(.bin .add .W64 (.var 28) (.var 55), 10, -(24 * q : Int)),
      (.bin .add .W64 (.var 33) (.bin .mul .W64 (idxS (if q < 7 then .var 59 else .var 54)) (.lit 8)), 11, 0)]

/-- **The pack's store**: region `10` the pack. -/
def cS : Cut2 :=
  L.cut 87 [] (some (58, 192)) (packR ++ (List.range' 2 6).map fun j ↦ (gprOf j, vS j 2)) (tabR ++ firstV 8)
    (packW ++ [⟨0, 56, 8, vS 0 2⟩, ⟨0, 64, 8, vS 1 2⟩]) [(.bin .add .W64 (.var 51) (.var 55), 10, 0)] [alignFact 10 16]

/-- **The epilogue.** -/
def cX : Cut2 := L.cut 485 [] none [(.rsp, .ptr 0 0)] [] pushW

/-- The cuts' directives. -/
def cuts : List Nat := [22, 35, 36, 40, 57, 58, 62, 87, 114, 119, 168, 211, 260, 303, 397, 348, 443, 485, 494, 498]

end

end ProverX64V3Clmul.Whir.InducePacked
