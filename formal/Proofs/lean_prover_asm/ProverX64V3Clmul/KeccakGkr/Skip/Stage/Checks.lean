module

public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Facts
public import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.Run
public meta import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Facts
public meta import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.Run

/-!
# What the staging must end at (x86-64)

At `b90` the machine must hold the words the next step reads (`need90`): the second pass's slot base (`RSP + 8`), the loops' counters (`496` to `520`), the frame's words a task keeps (`kwOffs`, as the first template has them), the weights' headers, the sums, the packs
(a new slice group's: the embedding's variables, else the box's words) and the row's weights on the stack (a new slice group's: the weights' words, else the frame's). At `b127`: `need127`. That the staging comes there is in `Ways.lean`.

`tendOk`: `run_group`'s last template keeps the frame's words the staging reads after it, holds the slot base and the group flag's word (`RSP + 24`, RAX's low dword at the prologue above the frame's word `3`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip.Stage

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1

@[expose] public section

/-- A template's frame words a task keeps. -/
def keepW (T : CutT) : List Write := T.words.filter fun w ↦ w.r == 0 && w.n == 8 && kwOffs.contains w.off

/-- A template's words of the weights' headers. -/
def hdrW (T : CutT) : List Write := T.words.filter fun w ↦ w.r == 1 && decide (30016 ≤ w.off)

/-- The sums' words, their variables. -/
def accW : List Write := (List.range 2080).map fun i ↦ ⟨1, 8 * i, 8, .var (788 + i)⟩

/-- Position `x` of row `r`, slice group `zs`. -/
def posOf (r zs x : Nat) : Nat := 64 * (x + 5 * r) + 4 * zs

/-- The packs' words: the embedding's variables (`fresh`), or the box's. -/
def packW (fresh : Bool) : List Write :=
  (List.range 5).flatMap fun x ↦ (List.range 32).flatMap fun q ↦ (List.range 4).map fun s ↦
    ⟨1, packOff x q s, 8, .var (if fresh then packVar x q s else 788 + packOff x q s / 8)⟩

/-- The row's weights on the stack: the weights' words (`fresh`), or the frame's. -/
def stackW (fresh : Bool) (r zs : Nat) : List Write :=
  (List.range 5).flatMap fun x ↦ (List.range 3).flatMap fun k ↦ (List.range 4).map fun j ↦
    ⟨0, wStackOff x k + 8 * j, 8,
      .var (if fresh then wVar k (posOf r zs x + j) else (wStackOff x k + 8 * j) / 8)⟩

/-- The slot base and the counters at the prologue of group `half` of `(r, zs)`. -/
def litW90 (r zs half : Nat) : List Write :=
  [⟨0, 8, 8, .lit ((2 ^ 64 - 16 + 64 * half) % 2 ^ 64)⟩, ⟨0, 496, 8, .lit (r + 1)⟩,
    ⟨0, 504, 8, .lit (320 * r)⟩, ⟨0, 512, 8, .lit (4 * zs + 4)⟩, ⟨0, 520, 8, .lit (15 - zs)⟩]

/-- **What the staging must end at, at `b90`**, from `T`, for group `half` of `(r, zs)`. -/
def need90 (T : CutT) (r zs half : Nat) : List Write :=
  (litW90 r zs half ++ keepW T ++ hdrW T ++ accW ++ packW (half == 0) ++ stackW (half == 0) r zs).mergeSort wordLe

/-- What it must end at, at `b127`. -/
def need127 (T : CutT) : List Write := (keepW T ++ hdrW T ++ accW).mergeSort wordLe

/-- **`run_group`'s last template**: the slot base, the flag word, and the frame's words the
staging reads after it, kept. -/
def tendOk (half : Nat) : Bool :=
  (Tend half).words.contains ⟨0, 8, 8, litW (64 * (half : Int) - 16)⟩ &&
    (Tend half).words.contains ⟨0, 24, 8, flagWord⟩ &&
    (kwOffs ++ ctrOffs ++ stackOffs).all fun o ↦ (Tend half).words.contains ⟨0, o, 8, .var (o / 8)⟩

end

end ProverX64V3Clmul.KeccakGkr.Skip.Stage
