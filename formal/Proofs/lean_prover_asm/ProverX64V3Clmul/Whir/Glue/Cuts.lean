module

public import ProverX64V3Clmul.Whir.ChunkWalk.Kit
public import ProverX64V3Clmul.Whir.Kernels.Fold
public import ProverX64V3Clmul.Whir.Kernels.Num

/-!
# `glue`'s job: the trampoline's cuts

For each chunk `t` of the claim (`cH`) the code counts the chunks (`cD`, `cQ`) and finds the chunk's bounds (`cC`, then `cK` with its length `m` and its place).
Then it goes over the chunk twice, `τ = 0, 1` (`cA τ`), and adds the pending weight `b_τ` times the scalar `s_τ`: eight entries at a time (`cV`, with the products
at `cP` and the sums at `cO`), then the last `m % 8` entries one by one (`cT`, `cS`, with the product at `cM`). `cZ τ` ends a pass, `cN` a chunk; `cX` is the epilogue.

The frame (region `0`) has `904` bytes below the return address: `856` of locals and six pushes. Its locals: `24 t` (`0`), the chunk `t` (`8`), the chunk's end and
start (`16`, `24`), the environment (`32`), `stop` (`40`), the offsets of the last entries and of the chunk (`48`, `56`), the scalar's third limb as a vector
(`64`), its first two limbs (`112`), the six splats of the vector product (`144` to `335`), and the spilled vectors of a block.

Ghosts: `18` and `19` the product's tables; `20` to `22` the environment, its `e` and the view; `23` to `25` the buffer, the width, the length; `26`, `27` the closure
and its captures; `28` the width's place; `29`, `42` the two words read of each pending claim, `43` the claims' place; `30`, `31` the scalars' slice
and its data; `32 + τ`, `34 + τ` the weight `b_τ` and its length;
`36 + 3 τ + l` the limbs of `s_τ`. Then `50` the chunk, `51` the number `24 t`, `52` its length, `53` its place, `54` the blocks left, `55` the block's offset, `56`
and `57` the places of a block's (an entry's) weight and entry, `58` the entry's offset, `59` the offset past the last entry, `62` to `67` the numbers that the
passes read from the frame; from `100` on the limbs that a block computes.
-/

namespace ProverX64V3Clmul.Whir.Glue

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.ChunkWalk ProverX64V3Clmul.Whir.Kernels
open ProverAsm.Field.Lanes (tab0 tab1 tabV tabV4)

@[expose] public section

/-- **What every cut has.** -/
def L : Lay where
  F := 904
  ro := [(20, 8), (21, 16), (22, 24), (26, 8), (27, 24), (28, 8), (29, 16), (30, 16), (31, 48), (18, 32), (19, 16), (42, 16)]
  labs := [(".LCPI690_0", 10), (".LCPI690_1", 11)]
  words := [⟨1, 0, 8, .ptr 2 0⟩, ⟨2, 0, 8, .ptr 4 0⟩, ⟨2, 8, 8, .ptr 3 0⟩, ⟨3, 0, 8, .var 23⟩, ⟨3, 8, 8, .var 24⟩, ⟨3, 16, 8, .var 25⟩,
    ⟨4, 0, 8, .ptr 5 0⟩, ⟨5, 0, 8, .ptr 6 0⟩, ⟨5, 8, 8, .var 43⟩, ⟨5, 16, 8, .ptr 8 0⟩, ⟨6, 0, 8, .var 24⟩,
    ⟨7, 0, 8, .var 32⟩, ⟨7, 8, 8, .var 34⟩, ⟨12, 0, 8, .var 33⟩, ⟨12, 8, 8, .var 35⟩, ⟨8, 0, 8, .ptr 9 0⟩, ⟨8, 8, 8, .lit 2⟩,
    ⟨9, 0, 8, .var 36⟩, ⟨9, 8, 8, .var 37⟩, ⟨9, 16, 8, .var 38⟩, ⟨9, 24, 8, .var 39⟩, ⟨9, 32, 8, .var 40⟩, ⟨9, 40, 8, .var 41⟩,
    ⟨10, 0, 8, .lit tab0⟩, ⟨10, 8, 8, .lit tab1⟩, ⟨10, 16, 8, .lit tab0⟩, ⟨10, 24, 8, .lit tab1⟩, ⟨11, 0, 8, .lit tab0⟩, ⟨11, 8, 8, .lit tab1⟩]
  N := 44

/-- The bounds that the aligned accesses ask, of the frame and of the tables. -/
def tabB : List (Sym × Nat) := [alignFact 0 16, alignFact 10 32, alignFact 11 16]

/-- The caller's registers and the return address, in the frame. -/
def pushW : List Write :=
  [⟨0, 904, 8, .var 16⟩, ⟨0, 896, 8, .var 7⟩, ⟨0, 888, 8, .var 15⟩, ⟨0, 880, 8, .var 14⟩, ⟨0, 872, 8, .var 13⟩, ⟨0, 864, 8, .var 12⟩, ⟨0, 856, 8, .var 1⟩]

def cE : Cut2 := L.entry [(.var 5, 1, 0)] tabB

def loopW : List Write := pushW ++ [⟨0, 0, 8, .var 51⟩, ⟨0, 32, 8, .ptr 2 0⟩, ⟨0, 40, 8, .var 3⟩]
def tab4 (r : RegMm) : List (RegMm × List Sym) := [(r, tabV4)]

/-- **A chunk's start.** -/
def cH : Cut2 := L.cut 26 [] none [(.rsp, .ptr 0 0), (.rsi, .var 50), (.rcx, .ptr 2 0)] (tab4 .mm0) loopW [] tabB

def divR : List (Reg64 × Sym) := [(.rsp, .ptr 0 0), (.rsi, .var 50), (.rcx, .ptr 4 0), (.r8, .ptr 3 0), (.rdi, .var 24), (.rbp, .var 25)]

/-- **Before a division** of the length by the width, of 64 or 32 bits. -/
def cD (b : Bool) : Cut2 :=
  L.cut (if b then 45 else 39) [] none (divR ++ [(.rax, if b then .un .trunc .W32 (.var 25) else .var 25), (.rdx, .lit 0)]) (tab4 .mm0) loopW

/-- **After a division.** -/
def cQ (b : Bool) : Cut2 := L.cut (if b then 46 else 40) [] none (divR ++ [(.rax, .var 60), (.rdx, .var 61)]) (tab4 .mm0) loopW

def chunkW : List Write := loopW ++ [⟨0, 8, 8, .var 50⟩]

/-- **The chunk is one of the count's.** -/
def cC : Cut2 := L.cut 52 [] none divR (tab4 .mm0) chunkW

/-- **The chunk's bounds.** -/
def cK : Cut2 := L.cut 65 [] none [(.rsp, .ptr 0 0), (.rcx, .ptr 4 0), (.rbp, .var 52), (.rbx, .var 53)] (tab4 .mm0) chunkW [] tabB

def blocksS : Sym := .bin .shr .W64 (.var 52) (.lit 3)

/-- The registers of a pass. -/
def passR (τ : Nat) : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 0), (.rbx, .var 53), (.rbp, blocksS), (.r12, .var 62), (.r13, .ptr 9 0), (.r14, .lit 2), (.r15, .var 43), (.r10, .lit τ), (.r9, .var 59),
    (.rcx, .var 63)]

/-- The words that a pass reads: the chunk's end, the offset of its last entries, its own offset. -/
def passW : List Write := chunkW ++ [⟨0, 16, 8, .var 64⟩, ⟨0, 48, 8, .var 65⟩, ⟨0, 56, 8, .var 66⟩]

/-- The code's way to the pending claim of the pass. -/
def pendA (τ : Nat) : List (Sym × Nat × Int) := [if τ = 0 then (.var 43, 7, -8) else (.var 43, 12, -56)]

/-- **A pass.** -/
def cA (τ : Nat) : Cut2 := L.cut 108 [] none (passR τ) (tab4 .mm0) passW (pendA τ) tabB

/-- Limb `l` of the pass's scalar. -/
def sS (τ l : Nat) : Sym := .var (36 + 3 * τ + l)

def splatW (o : Nat) (v : Sym) : List Write := (List.range 4).map fun j ↦ ⟨0, o + 8 * j, 8, v⟩

/-- The scalar in the frame. -/
def sW (τ : Nat) : List Write :=
  passW ++ [⟨0, 64, 8, sS τ 2⟩, ⟨0, 72, 8, .lit 0⟩, ⟨0, 112, 8, sS τ 0⟩, ⟨0, 120, 8, sS τ 1⟩, ⟨0, 128, 8, .lit 0⟩, ⟨0, 136, 8, .lit 0⟩]

/-- The scalar's limbs and their sums, each in four lanes. -/
def splats (τ : Nat) : List Write :=
  splatW 304 (sS τ 0) ++ splatW 272 (sS τ 1) ++ splatW 240 (sS τ 2) ++ splatW 208 (xo (sS τ 1) (sS τ 0)) ++ splatW 176 (xo (sS τ 2) (sS τ 0)) ++
    splatW 144 (xo (sS τ 2) (sS τ 1))

def bR (τ : Nat) : List (Reg64 × Sym) := [(.r11, sS τ 2), (.rdx, .var (32 + τ))]

/-- The registers of the loop over the blocks of eight entries. -/
def blockR (τ : Nat) : List (Reg64 × Sym) := passR τ ++ bR τ ++ [(.rsi, .var 55), (.r8, .var 54), (.rdi, .var 67)]

/-- The block's weights and entries, as the code finds them. -/
def blockA : List (Sym × Nat × Int) := [(add (.var 67) (.var 55), 13, 160), (add (.var 53) (.var 55), 14, 0)]

/-- **A block's start.** -/
def cV (τ : Nat) : Cut2 := L.cut 144 [(56, 192)] (some (57, 192)) (blockR τ) [] (sW τ ++ splats τ) blockA tabB

/-- Limb `l` of entry `e` before the pass, and after it. -/
def xS (e l : Nat) : Sym := .var (100 + 3 * e + l)
def oS (e l : Nat) : Sym := .var (200 + 3 * e + l)

/-- The low (`h = 0`) or high word of coefficient `l` of the product at entry `e`. -/
def pS (e l h : Nat) : Sym := .var (150 + 6 * e + 2 * l + h)

/-- The products of entries `e` and `e + 2`, as one register has them. -/
def pV (e l : Nat) : List Sym := [pS e l 0, pS e l 1, pS (e + 2) l 0, pS (e + 2) l 1]

def vecW (o : Nat) (ls : List Sym) : List Write := ls.zipIdx.map fun p ↦ ⟨0, o + 8 * p.2, 8, p.1⟩

/-- Limb `l` of four entries from `e`, before the pass and after it. -/
def xV (e l : Nat) : List Sym := (List.range 4).map fun j ↦ xS (e + j) l
def oV (e l : Nat) : List Sym := (List.range 4).map fun j ↦ oS (e + j) l

/-- **A block's products.** -/
def cP (τ : Nat) : Cut2 :=
  L.cut 288 [] (some (57, 192)) (blockR τ) [(.mm12, pV 4 1), (.mm2, pV 4 2), (.mm9, pV 5 0), (.mm8, pV 5 1), (.mm1, pV 5 2)]
    (sW τ ++ splats τ ++ vecW 528 (pV 0 0) ++ vecW 592 (pV 0 1) ++ vecW 624 (pV 0 2) ++ vecW 336 (pV 1 0) ++ vecW 464 (pV 1 1) ++ vecW 560 (pV 1 2) ++
      vecW 80 (pV 4 0) ++ vecW 656 (xV 0 0) ++ vecW 688 (xV 0 1) ++ vecW 720 (xV 0 2) ++ vecW 752 (xV 4 0) ++ vecW 784 (xV 4 1) ++ vecW 816 (xV 4 2))
    [(add (.var 53) (.var 55), 13, 0)] tabB

/-- **A block's entries after the pass**, before their store. -/
def cO (τ : Nat) : Cut2 :=
  L.cut 363 [] (some (57, 192)) (blockR τ)
    ([(.mm3, oV 0 0), (.mm4, oV 0 1), (.mm7, oV 0 2), (.mm1, oV 4 0), (.mm2, oV 4 1), (.mm0, oV 4 2)] ++ tab4 .mm14)
    (sW τ ++ splats τ) [(add (.var 53) (.var 55), 13, 0)] tabB

/-- **The chunk's last entries.** -/
def cT (τ : Nat) : Cut2 := L.cut 398 [] none (passR τ ++ bR τ) (tab4 .mm14) (sW τ) [] tabB

/-- The vector registers of the loop over the last entries. -/
def tailV (τ : Nat) : List (RegMm × List Sym) :=
  [(.mm11, [sS τ 0, sS τ 1]), (.mm1, [xo (sS τ 0) (sS τ 2), xo (sS τ 1) (sS τ 2)]), (.mm0, [sS τ 2, xo (sS τ 1) (sS τ 0)]), (.mm9, tabV)] ++ tab4 .mm10

/-- **One of the last entries.** -/
def cS (τ : Nat) : Cut2 :=
  L.cut 414 [(56, 24)] (some (57, 24)) (passR τ ++ [(.rdx, .var 68), (.rsi, .var 58)]) (tailV τ) passW
    [(add (.var 68) (.var 58), 13, 16), (add (.var 63) (.var 58), 14, 16)] tabB

/-- The low (`h = 0`) or high word of coefficient `l` of the entry's product. -/
def qS (l h : Nat) : Sym := .var (150 + 2 * l + h)

/-- **The entry's product.** -/
def cM (τ : Nat) : Cut2 :=
  L.cut 437 [] (some (57, 24)) (passR τ ++ [(.rdx, .var 68), (.rsi, .var 58)])
    (tailV τ ++ [(.mm5, [qS 0 0, qS 1 0]), (.mm3, [qS 0 1, qS 1 1]), (.mm2, [qS 2 0, qS 2 1])]) passW [(add (.var 63) (.var 58), 13, 16)] tabB

/-- **A pass's end.** -/
def cZ (τ : Nat) : Cut2 := L.cut 103 [] none (passR τ) (tab4 .mm10) passW [] tabB

/-- **The next chunk.** -/
def cN : Cut2 := L.cut 19 [] none [(.rsp, .ptr 0 0)] (tab4 .mm0) chunkW [] tabB

/-- **The epilogue.** -/
def cX : Cut2 := L.cut 465 [] none [(.rsp, .ptr 0 0)] [] pushW

def cuts : List Nat := [19, 26, 39, 40, 45, 46, 52, 65, 103, 108, 144, 288, 363, 398, 414, 437, 465, 475, 477, 483]

end

end ProverX64V3Clmul.Whir.Glue
