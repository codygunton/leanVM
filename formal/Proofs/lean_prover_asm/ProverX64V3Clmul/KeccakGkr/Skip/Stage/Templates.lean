module

public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Chain
public import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.Templates
public meta import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Chain
public meta import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.Templates

/-!
# The staging's templates (x86-64)

The machine is put at a template from what is known of it: `T51` at `b51`, `T124 r zs half` at `b124` after `run_group`. From there the staging goes to `b90` (the next `run_group`) or `b127`:

- from `b51`: the first slice group's staging;
- from `b124` after group `0` of `(r, zs)`: back to `b90` for group `1`;
- from `b124` after group `1`: the next slice group's staging (`nextGroup`), or, after the last, `b127`.

A slice group's staging is 20 bodies of the embedding loop, for position `x = k / 4` of the row and slice `s = k % 4` (`embPos`), then the row's weights.

A template knows: RSP and R15 (the frame and the box), the frame's words but the ones the code reads as constants (`frameLits`), the box's words with the weights' headers, the weights, the constants. The words are their variables but where `frameLits` says.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip.Stage

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1

@[expose] public section

/-- The masks at `RSP + 3680` (`0xff00` words) and `RSP + 3712` (`0x00ff`), as `b43` stores them. -/
def maskWords : List Write :=
  (List.range 8).map fun i ↦
    ⟨0, 3680 + 8 * i, 8, .lit (if i < 4 then 0xff00ff00ff00ff00 else 0x00ff00ff00ff00ff)⟩

/-- The frame's words that hold constants: the block's address (`528`), the masks, and `extra`. -/
def frameLits (extra : List Write) : List Write :=
  (extra ++ (⟨0, 528, 8, .ptr 5 0⟩ : Write) :: maskWords).mergeSort wordLe

/-- The frame's words: each its variable but where `lits` covers it. -/
def frameWords (lits : List Write) : List Write :=
  let covered (i : Nat) : Bool := lits.any fun w ↦ decide (w.off < 8 * i + 8) && decide (8 * i < w.off + w.n)
  ((List.range 788).filterMap fun i ↦ if covered i then none else some (⟨0, 8 * i, 8, .var i⟩ : Write)) ++ lits
    |>.mergeSort wordLe

/-- The box's words: its variables, the weights' headers (capacity, buffer, length `1600`). -/
def boxWords : List Write :=
  (List.range 3764).map fun i ↦
    if 3752 ≤ i ∧ i < 3761 ∧ (i - 3752) % 3 = 1 then ⟨1, 8 * i, 8, .ptr (2 + (i - 3752) / 3) 0⟩
    else if 3752 ≤ i ∧ i < 3761 ∧ (i - 3752) % 3 = 2 then ⟨1, 8 * i, 8, .lit 1600⟩
    else ⟨1, 8 * i, 8, .var (788 + i)⟩

/-- The weights' words. -/
def weightWords : List Write :=
  (List.range 3).flatMap fun c ↦ (List.range 1600).map fun t ↦ ⟨2 + c, 8 * t, 8, .var (wVar c t)⟩

/-- `.LCPI236_<n>`'s words, in region `idx`. -/
def lcpiWords (idx n : Nat) : List Write :=
  let bs := lcpiBytes n
  if bs.length = 32 then (List.range 4).map fun t ↦ ⟨idx, 8 * t, 8, .lit (leVal ((bs.drop (8 * t)).take 8))⟩
  else [⟨idx, 0, bs.length, .lit (leVal bs)⟩]

def constWords : List Write := lcpiNs.zipIdx.flatMap fun p ↦ lcpiWords (6 + p.2) p.1

/-- **A standard template**: the registers `regs`, the frame's constants `lits`. -/
def stdT (regs : List (Reg64 × Sym)) (lits : List Write) : CutT where
  regs := regs
  words := frameWords (frameLits lits) ++ boxWords ++ weightWords ++ constWords
  vregs := []

/-- At `b51`: R14 the frame's `3816`. -/
def T51 : CutT := stdT [(.rsp, .ptr 0 0), (.r15, .ptr 1 0), (.r14, .ptr 0 3816)] []

/-- At `b124` after group `half` of row `r`, slice group `zs`: the second pass's slot base
(`RSP + 8`), the group flag (`RSP + 28`), the loops' counters (`496` to `520`). -/
def T124 (r zs half : Nat) : CutT :=
  stdT [(.rsp, .ptr 0 0), (.r15, .ptr 1 0)]
    [⟨0, 8, 8, litW (64 * (half : Int) - 16)⟩, ⟨0, 28, 1, .lit (if half = 0 then 1 else 0)⟩,
      ⟨0, 496, 8, .lit (r + 1)⟩, ⟨0, 504, 8, .lit (320 * r)⟩, ⟨0, 512, 8, .lit (4 * zs + 4)⟩,
      ⟨0, 520, 8, .lit (15 - zs)⟩]

/-- Block position of the embedding `k` of slice group `(r, zs)`: position `x = k / 4` of the
row, slice `4 zs + k mod 4`. -/
def embPos (r zs k : Nat) : Nat := 320 * r + 4 * zs + 64 * (k / 4) + k % 4

/-- The slice group after `(r, zs)`, if any. -/
def nextGroup (r zs : Nat) : Option (Nat × Nat) :=
  if zs + 1 < 16 then some (r, zs + 1) else if r + 1 < 5 then some (r + 1, 0) else none

end

end ProverX64V3Clmul.KeccakGkr.Skip.Stage
