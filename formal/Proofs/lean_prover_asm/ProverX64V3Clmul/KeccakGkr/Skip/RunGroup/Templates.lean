module

public import ProverX64V3Clmul.KeccakGkr.Skip.RunGroupExec
public import ProverX64V3Clmul.KeccakGkr.Skip.SymRunGroup
public import ProverX64V3Clmul.KeccakGkr.Skip.XorEq
public meta import ProverX64V3Clmul.KeccakGkr.Skip.RunGroupExec
public meta import ProverX64V3Clmul.KeccakGkr.Skip.SymRunGroup
public meta import ProverX64V3Clmul.KeccakGkr.Skip.XorEq

/-!
# `run_group`'s templates, and what its last one must hold (x86-64)

- `T91 half`: the template at the cofactor loop. The prologue copies the group's packs to the frame (`spills`) and registers (`vecs91`), and writes a
  byte flag over the low half of the frame's word `3`;
- `T92 half`: the template after the loop;
- `Tend half`: the frame's words that the staging reads after the two passes. The block's words are the model's (`blockOk`);
- `endOk half`: the two passes walked from `T92 half` to `b124`, and that the template they end at has the words of `Tend half` and passes `blockOk`.
  One check does it all, so that the walks run once.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1

namespace Stage

@[expose] public section

/-- `x` as a 64-bit literal, two's complement for negative offsets. -/
def litW (x : Int) : Sym := .lit (x % 2 ^ 64).toNat

/-- Bytes stored one at a time into a word, the first the lowest. -/
def bchain : List Sym → Sym
  | [] => .lit 0
  | [x] => x
  | x :: xs => .bin .add .W64 x (.bin .shl .W64 (bchain xs) (.lit 8))

/-- The word of `RSP + 24` at `b124`: the frame's word `3`'s low dword and RAX's at the prologue. -/
def flagWord : Sym :=
  bchain ((List.range 4).map (fun t ↦ .un (.bytes t 1) .W64 (.var 3)) ++
    (List.range 4).map fun t ↦ .un (.bytes t 1) .W64 (.un .trunc .W32 (.var raxVar)))

/-- The frame's words a task keeps across `SkipBlock::run` (`StageKeep`). -/
def kwOffs : List Nat := [16, 240, 248, 464, 472, 480, 488, 528, 536] ++ (List.range 8).map (3680 + 8 * ·)

/-- The loops' counters. -/
def ctrOffs : List Nat := [496, 504, 512, 520]

/-- The row's weights on the stack: word `j` of word `k` of position `x`. -/
def stackOffs : List Nat :=
  (List.range 5).flatMap fun x ↦ (List.range 3).flatMap fun k ↦ (List.range 4).map fun j ↦ wStackOff x k + 8 * j

end

end Stage

@[expose] public section

/-! ## The templates -/

/-- The frame's 32-byte slots with a pack at the cofactor loop: the slot of the first pack and the packs, `32 x + q` pack `16 half + q` of
position `x`. -/
def spills : List (Nat × List Nat) := [
  (1, [71, 64, 32, 11, 0, 6]),
  (8, [70, 38, 65, 43, 1, 33]),
  (19, [129, 130, 77, 72, 46, 45, 44, 40, 14, 13, 8, 140, 141, 142, 136, 137, 143, 132, 138, 78, 131, 76, 39, 35, 34, 97, 7, 3, 2, 96, 111,
      110, 73, 41, 9, 79, 74, 69, 68, 47, 42, 37, 36, 15, 10, 5, 4, 12, 75, 133, 139, 128, 134, 135, 67, 66, 107, 106, 105, 104, 103, 102,
      101, 100, 99, 98]),
  (117, (List.range 5).flatMap fun x ↦ (List.range 16).map (32 * x + ·))]

/-- The word `s` of the pack `p`, group `half`. -/
def packSym (half p s : Nat) : Sym := .var (boxVar (16640 + 512 * half + 32 * p) + s)

/-- The frame's word `i` at the cofactor loop. -/
def frame91 (half i : Nat) : Sym :=
  match spills.find? fun r ↦ r.1 ≤ i / 4 ∧ i / 4 < r.1 + r.2.length with
  | some r => packSym half (r.2.getD (i / 4 - r.1) 0) (i % 4)
  | none => if i = 1 then .lit ((2 ^ 64 - 16 + 64 * half) % 2 ^ 64) else if i = 3 then Stage.flagWord else .var i

/-- The packs in the vector registers at the cofactor loop. -/
def vecs91 : List (RegMm × Nat) :=
  [(.mm0, 143), (.mm4, 111), (.mm8, 139), (.mm2, 135), (.mm5, 134), (.mm10, 133), (.mm1, 130), (.mm3, 129), (.mm6, 128), (.mm9, 67),
      (.mm13, 66), (.mm15, 39), (.mm7, 35), (.mm11, 2)]

/-- The template at the cofactor loop, group `half`. -/
def T91 (half : Nat) : CutT where
  regs := [(.rax, .lit (2 ^ 64 - 512)), (.rcx, .ptr 1 16640), (.rsp, .ptr 0 0), (.r10, .lit half), (.r14, .label jt0), (.r15, .ptr 1 0)]
  words := (List.range 788).map (fun i ↦ ⟨0, 8 * i, 8, frame91 half i⟩) ++
    (List.range 3752).map (fun i ↦ ⟨1, 8 * i, 8, .var (788 + i)⟩) ++
    (List.range 2).flatMap fun t ↦ (List.range 4).map fun j ↦ ⟨2 + t, 4 * j, 4, .un (.bytes 0 4) .W64 (.var (jtVar t j))⟩
  vregs :=
    let packs := vecs91.map fun p ↦ (p.1, (List.range 4).map (packSym half p.2))
    packs.take 2 ++ [(.mm12, (List.range 4).map fun j ↦ .var (stackVar (2848 + 8 * j))),
      (.mm14, (List.range 4).map fun j ↦ .var (stackVar (2816 + 8 * j)))] ++ packs.drop 2

/-- The template after the cofactor loop. -/
def T92 (half : Nat) : CutT := afterCof half (T91 half)

/-! ## The last template -/

/-- The block at the prologue, symbolic: each word its variable. -/
def sbV : SBS where
  acc p k s := .var (boxVar (128 * p + 32 * k + 8 * s))
  packs x p s := .var (boxVar (16640 + 1024 * x + 32 * p + 8 * s))
  cofactors c k q s := .var (boxVar (21760 + 2048 * c + 512 * k + 32 * q + 8 * s))
  factors i := (fun s ↦ .var (boxVar (25856 + 64 * i + 8 * s)),
    fun s ↦ .var (boxVar (25888 + 64 * i + 8 * s)))

/-- The lane of the word at byte `o`. -/
def laneOf (o : Nat) : Fin 4 := ⟨o / 8 % 4, Nat.mod_lt _ (by decide)⟩

/-- The block's word at byte `o` (a multiple of 8, below 30016), symbolic. -/
def SBS.word (sb : SBS) (o : Nat) : Sym :=
  if o < 16640 then sb.acc (o / 128) (o / 32 % 4) (laneOf o)
  else if o < 21760 then sb.packs ((o - 16640) / 1024) ((o - 16640) / 32 % 32) (o / 8 % 4)
  else if o < 25856 then
    sb.cofactors ((o - 21760) / 2048) ((o - 21760) / 512 % 4) ((o - 21760) / 32 % 16) (laneOf o)
  else if o / 32 % 2 = 0 then (sb.factors ((o - 25856) / 64)).1 (laneOf o)
  else (sb.factors ((o - 25856) / 64)).2 (laneOf o)

/-- The XOR depth `xeq` matches `run_group`'s words to. -/
def tendDepth : Nat := 8

/-- The block's words among `ws` are the 3752 words, in order, each `xeq` to `runGroupSY`'s on `sbV`. -/
def blockOk (half : Nat) (T : CutT) : Bool :=
  let rg := runGroupSY sbV half wSY
  let ws := T.words.filter (·.r == 1)
  ws.length == 3752 && ws.zipIdx.all fun p ↦
    p.1.off == 8 * p.2 && p.1.n == 8 && xeq tendDepth p.1.v (rg.word (8 * p.2))

open Stage in
/-- The template at `b124`, group `half`, as the staging reads it: the slot base, the flag word, and the frame's words, kept. -/
def Tend (half : Nat) : CutT where
  regs := []
  words := ⟨0, 8, 8, litW (64 * (half : Int) - 16)⟩ :: ⟨0, 24, 8, flagWord⟩ ::
    (kwOffs ++ ctrOffs ++ stackOffs).map fun o ↦ ⟨0, o, 8, .var (o / 8)⟩
  vregs := []

/-- **The two passes end at `b124`**, at a template with the words of `Tend half` whose block is the model's. -/
def endOk (half : Nat) : Bool :=
  match chainRG (T92 half) b92Offset plan with
  | some (T, i) => i == b124Offset && blockOk half T && (Tend half).words.all T.words.contains
  | none => false

end

public section

theorem endOk_spec {half : Nat} (h : endOk half = true) : ∃ T, chainRG (T92 half) b92Offset plan = some (T, b124Offset) ∧
    blockOk half T = true ∧ ∀ w ∈ (Tend half).words, w ∈ T.words := by
  unfold endOk at h
  split at h
  · next T i e =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.elem_iff] at h
    obtain ⟨⟨rfl, h1⟩, h2⟩ := h
    exact ⟨T, e, h1, h2⟩
  · cases h

end

end ProverX64V3Clmul.KeccakGkr.Skip
