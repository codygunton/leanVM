module

public import ProverAsm.Heavy
public import ProverX64V3Clmul.KeccakGkr.Skip.Cut
public import ProverX64V3Clmul.KeccakGkr.Skip.SymModel
public import ProverX64V3Clmul.KeccakGkr.Skip.Cofactor
public import ProverAsm.Runtime.LibcWitness.Heap
public meta import ProverX64V3Clmul.KeccakGkr.Skip.Cut
public meta import ProverX64V3Clmul.KeccakGkr.Skip.SymModel
public meta import Elf.X64.Sym.Walk
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.SkipClmulSkipBlockClosure1

/-!
# `run_group` walked from cut to cut (x86-64)

`SkipBlock::run_group` (`skip_clmul.rs:136`) is blocks 90 to 123 of `skip_sums`' `drain_into_slots`
closure, group `half` (R10) of the staged packs: the prologue `b90` (`.LBB236_113`) copies the
group's packs to the stack and loads the weights; the cofactor loop `b91` (`cof_loop`); `b92`
stages the sums the extension needs; the vector loop over `k < 9` (blocks 93 to 105, the jump table
`.LJTI236_0` for `k` from 4 to 7), the first pass; and the loop over the cofactors' four words
(blocks 107 to 123), each over the nine vectors again (the jump table `.LJTI236_1`), the second
pass. All trip counts are constant, so the walks of `Cut` unroll them.

The layout (`lay`): the frame (`RSP`, 6304 bytes), the `SkipBlock` (`R15`, 30016 bytes: the sums
`acc`, the packs, the cofactors, the factors) and the two jump tables. The variables are the
frame's and the block's words and the tables' entries at the prologue (`stackVar`, `boxVar`,
`jtVar`) and RAX there (`raxVar`).

- `T90 half`: the prologue's template; `T91 half` the template at the cofactor loop (one walk);
- `T92 half`: after the loop (`cof_loop`), the cofactors the model's (`cofWords`);
- `Tend half`: the template at `b124` after the two passes (`plan`, 66 walks).
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1
open ProverAsm.Model.KeccakGkr.Clmul

@[expose] public section

/-- The jump tables of the vector loops. -/
def jt0 : Label := ".LJTI236_0"
def jt1 : Label := ".LJTI236_1"

/-- The label of block `.LBB236_<n>`. -/
def blk (n : Nat) : Label := ".LSkipClmulSkipBlockClosure1_" ++ toString n

/-- The tables' targets: `.LJTI236_0` for `k - 4`, `.LJTI236_1` for `kv - 4`. -/
def jtTargets : Nat → List Nat
  | 0 => [122, 121, 120, 124]
  | _ => [142, 141, 139, 138]

/-- The table `t`'s label. -/
def jtLabel (t : Nat) : Label := if t = 0 then jt0 else jt1

/-- The variables: the frame's word at `o`, the block's word at `o`, the entry `j` of table `t`,
RAX at the prologue. -/
def stackVar (o : Nat) : Nat := o / 8
def boxVar (o : Nat) : Nat := 788 + o / 8
def jtVar (t j : Nat) : Nat := 4540 + 4 * t + j
def raxVar : Nat := 4548

/-- The layout: the frame, the block, the two tables (read-only); the candidate words. -/
def lay : Layout where
  regions := [(.reg .rsp, 6304), (.reg .r15, 30016), (.label jt0, 16), (.label jt1, 16)]
  ro := [2, 3]
  aligns := [(0, 32), (1, 32)]
  cands := (List.range 788).map (fun i ↦ (0, 8 * i, 8)) ++ (List.range 3752).map (fun i ↦ (1, 8 * i, 8)) ++
    (List.range 4).map (fun j ↦ (2, 4 * j, 4)) ++ (List.range 4).map (fun j ↦ (3, 4 * j, 4))

/-- The prologue's template: the frame's and the block's words their variables but the word at
`RSP + 8`, `64 half - 16` (the second pass's slot base); the tables' entries their variables; RSP
and R15 the regions' bases, R14 the first table, R10 the group, RAX its variable. -/
def T90 (half : Nat) : CutT where
  regs := [(.rsp, .ptr 0 0), (.r15, .ptr 1 0), (.r14, .label jt0), (.r10, .lit half),
    (.rax, .var raxVar)]
  words := (List.range 788).map (fun i ↦
      if i = 1 then ⟨0, 8, 8, .lit ((2 ^ 64 - 16 + 64 * half) % 2 ^ 64)⟩ else ⟨0, 8 * i, 8, .var i⟩) ++
    (List.range 3752).map (fun i ↦ ⟨1, 8 * i, 8, .var (788 + i)⟩) ++
    (List.range 4).map (fun j ↦ ⟨2, 4 * j, 4, .var (jtVar 0 j)⟩) ++
    (List.range 4).map (fun j ↦ ⟨3, 4 * j, 4, .var (jtVar 1 j)⟩)
  vregs := []

/-- The jumps of the function's code between the prologue and `b124`. -/
def jtl : List (Nat × Nat) := (jumpTable code).filter fun p ↦ b90Offset ≤ p.1 ∧ p.1 < b125Offset

/-- The cuts: the cofactor loop, the vector loop's head, the second pass's head, `b124`. -/
def cutsRG : List Nat := [b91Offset, b93Offset, b108Offset, b124Offset]

/-- The value a jump through entry `j` of table `t` goes to. -/
def jtSym (t j : Nat) : Sym :=
  .bin .add .W64 (.label (jtLabel t)) (.un (.sext .W32) .W64 (.un (.bytes 0 4) .W64 (.var (jtVar t j))))

/-- The directive of a label in the code. -/
def labelIdx (l : Label) : Nat := (code.findIdx? (· = .label l)).getD 0

/-- The jump through entry `j` of table `t`. -/
def jmpStep (t j : Nat) : Step :=
  .jmp (jtSym t j) (blk ((jtTargets t).getD j 0)) (labelIdx (blk ((jtTargets t).getD j 0)))

/-- The nine vectors of a loop over them, through table `t` for vectors 4 to 7. -/
def vecSteps (t : Nat) : List Step :=
  (List.range 9).flatMap fun k ↦ if 4 ≤ k ∧ k < 8 then [jmpStep t (k - 4), .at] else [.at]

/-- The walks from `b92`: to the vector loop, the first pass, the second pass's four words. -/
def plan : List Step := .at :: vecSteps 0 ++ (List.range 4).flatMap fun _ ↦ vecSteps 1

/-- The walks of `run_group`, from template `T` at directive `i`. -/
def chainRG (T : CutT) (i : Nat) (ss : List Step) : Option (CutT × Nat) :=
  runChain lay code jtl cutsRG T i ss

/-- The template a chain ends at, empty if it fails. -/
def chainEndT (T : CutT) (i : Nat) (ss : List Step) : CutT :=
  ((chainRG T i ss).map Prod.fst).getD ⟨[], [], []⟩

/-! ## The cofactors -/

/-- The stack word of word `k` of weight `x` (`b89`): `w[0]`'s words `0` and `2`, `w[4]`'s, the
others at `RSP + 3360 + wOff x k`. -/
def wStackOff (x k : Nat) : Nat :=
  if x = 0 ∧ k = 0 then 2848 else if x = 0 ∧ k = 2 then 2816
  else if x = 4 then 2784 - 32 * k else 3360 + wOff x k

/-- Pack `q` of position `x` of group `half`, symbolic: `packs[x][16 half + q]` at byte
`16640 + 1024 x + 32 (16 half + q)` of the block. -/
def eSY (half x q : Nat) : SY := fun s ↦ .var (boxVar (16640 + 512 * half + 1024 * x + 32 * q + 8 * s))

/-- Word `k` of weight `x`, symbolic. -/
def wSY (x k : Nat) : SY := fun s ↦ .var (stackVar (wStackOff x k + 8 * s))

/-- Word `k` of cofactor `c` at pack `q`, symbolic (`run_group`'s first loop). -/
def cofSY (half c k q : Nat) : SY :=
  if c = 0 then cofactorSY (eSY half 1 q) (wSY 0) (eSY half 3 q) (wSY 1) k
  else cofactorSY (eSY half 3 q) (wSY 2) (eSY half 0 q) (wSY 3) k

/-- The cofactors' words: lane `s` of word `k` of cofactor `c` at pack `q`, at byte
`21760 + 512 (4 c + k) + 32 q + 8 s` of the block. -/
def cofWords (half : Nat) : List Write :=
  (List.range 2).flatMap fun c ↦ (List.range 4).flatMap fun k ↦ (List.range 16).flatMap fun q ↦
    (List.range 4).map fun s ↦ ⟨1, 21760 + 512 * (4 * c + k) + 32 * q + 8 * s, 8, cofSY half c k q ⟨s % 4, Nat.mod_lt _ (by decide)⟩⟩

/-- A word overlaps the cofactors (bytes `21760` to `25856` of the block). -/
def inCof (w : Write) : Bool := w.r == 1 && decide (21760 < w.off + w.n) && decide (w.off < 25856)

/-- **After the cofactor loop**, from the template `T` at its head: RAX `0`, the cofactors the
model's, YMM12 and YMM14 kept. -/
def afterCof (half : Nat) (T : CutT) : CutT where
  regs := T.regs.filter (·.1 != .rax) ++ [(.rax, .lit 0)]
  words := T.words.filter (fun w ↦ !inCof w) ++ cofWords half
  vregs := T.vregs.filter fun p ↦ p.1 == .mm12 || p.1 == .mm14

/-- A word inside its region of `lay`. -/
def wordIn (w : Write) : Bool :=
  (w.r == 0 && decide (w.off + w.n ≤ 6304)) || (w.r == 1 && decide (w.off + w.n ≤ 30016)) ||
    ((w.r == 2 || w.r == 3) && decide (w.off + w.n ≤ 16))

/-- The jump tables' entries go where the tables say. -/
def JtOk [Kraken.Labels] (V : Nat → BitVec 64) : Prop :=
  ∀ t < 2, ∀ j < 4, ∀ env : Env, env.vars = V →
    Int64.ofBitVec ((jtSym t j).eval env) = Kraken.Labels.label! (blk ((jtTargets t).getD j 0))

end

end ProverX64V3Clmul.KeccakGkr.Skip
