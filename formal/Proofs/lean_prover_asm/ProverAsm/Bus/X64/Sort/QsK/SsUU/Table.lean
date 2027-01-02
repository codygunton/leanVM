module

public import ProverAsm.Bus.X64.Sort.QsK.SsUU.Facts
public import ProverAsm.Bus.X64.Sort.QsK.SsFacts
public import ProverAsm.Bus.X64.Sort.SmallP.Model

/-!
# `quicksort<(usize, usize)>`'s small sort: the frame's top as a table of cuts

After `ss_step`, the small sort runs in the frame's top (`F' = 48` bytes): the cuts `s2`, `lp`, `la`, `lb`, `lz`, `rp`,
`ra`, `rb`, `rz`, `mg`, `od` (`node`), their facts (`fact`) and the measure each step decreases (`μ`).

The cuts `s2`, `lp`, `rp` carry `SsUU.Facts`' facts (`PS2`, `PLp`, `PRp`); the insertions' steps and the merge carry
`QsK.SsF`'s, over the order `LexLe` and the key `keyUU`.
-/

namespace ProverAsm.Bus.X64.Sort.QsK.SsUU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs ProverAsm.Bus.X64.Sort.SmallP

set_option Elab.async false

@[expose] public section

/-! ## The table -/

/-- The cuts of the frame's top. -/
def node : Nat → Cut2
  | 0 => s2 | 1 => lp | 2 => la | 3 => lb | 4 => lz | 5 => rp | 6 => ra | 7 => rb | 8 => rz | 9 => mg | _ => od

/-- The cuts' facts, each for some runtime state `σc` and slice `pre ++ cur`. -/
def fact [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (xs : List T) (m0 : MachineData) :
    Nat → (Nat → BitVec 64) → MachineData → Prop
  | 0 => fun g d => ∃ σc pre cur, PS2 rt S σ xs m0 σc pre cur g d
  | 1 => fun g d => ∃ σc pre cur, PLp rt S σ xs m0 σc pre cur g d
  | 2 => fun g d => ∃ σc pre cur, SsF.PLa LexLe keyUU rt S σ xs m0 σc pre cur g d
  | 3 => fun g d => ∃ σc pre cur, SsF.PLb LexLe keyUU rt S σ xs m0 σc pre cur g d
  | 4 => fun g d => ∃ σc pre cur, SsF.PLz LexLe keyUU rt S σ xs m0 σc pre cur g d
  | 5 => fun g d => ∃ σc pre cur, PRp rt S σ xs m0 σc pre cur g d
  | 6 => fun g d => ∃ σc pre cur, SsF.PRa LexLe keyUU rt S σ xs m0 σc pre cur g d
  | 7 => fun g d => ∃ σc pre cur, SsF.PRb LexLe keyUU rt S σ xs m0 σc pre cur g d
  | 8 => fun g d => ∃ σc pre cur, SsF.PRz LexLe keyUU rt S σ xs m0 σc pre cur g d
  | 9 => fun g d => ∃ σc pre cur, SsF.PMg LexLe keyUU rt S σ xs m0 σc pre cur g d
  | _ => fun g d => ∃ σc pre cur, SsF.POd LexLe keyUU rt S σ xs m0 σc pre cur g d

/-- The stage: below `8` elements, the left half's insertion, the right half's, the merge, its end. -/
def rank : Nat → Nat
  | 0 => 7 | 1 => 6 | 2 | 3 | 4 => 5 | 5 => 4 | 6 | 7 | 8 => 3 | 9 => 1 | _ => 0

/-- Within an insertion, the element and the phase: the head, the hole by its place, the hole at `0`; within the
merge, the steps left. -/
def inner (n : Nat) (g : Nat → BitVec 64) : Nat :=
  match n with
  | 2 | 6 => (64 - min 64 (g 22).toNat) * 2048 + 1000
  | 3 | 7 => (64 - min 64 (g 22).toNat) * 2048 + min 999 (g 25).toNat
  | 4 | 8 => (64 - min 64 (g 22).toNat) * 2048
  | 9 => min 1000 (g 41).toNat
  | _ => 0

/-- The measure. -/
def μ (n : Nat) (g : Nat → BitVec 64) (_ : MachineData) : Nat := rank n * 2 ^ 20 + inner n g

theorem inner_lt (n : Nat) (g : Nat → BitVec 64) : inner n g < 2 ^ 20 := by
  unfold inner
  split <;> omega

/-- A step to a later stage. -/
theorem μ_rank {n n' : Nat} (h : rank n' < rank n) (g g' : Nat → BitVec 64) (d d' : MachineData) :
    μ n' g' d' < μ n g d := by
  have := inner_lt n' g'
  unfold μ
  have : rank n' * 2 ^ 20 + 2 ^ 20 ≤ rank n * 2 ^ 20 := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h
  omega

/-- A step within a stage. -/
theorem μ_inner {n n' : Nat} (h : rank n' = rank n) {g g' : Nat → BitVec 64} (hi : inner n' g' < inner n g)
    (d d' : MachineData) : μ n' g' d' < μ n g d := by
  unfold μ; rw [h]; omega

section
variable [Host]

/-- Where a step from cut `n` ends: the function's end, or a cut of smaller measure. -/
def Next (k S : Nat) (rt : Runtime) (σ : RtState) (xs : List T) (m0 : MachineData) (n : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : MachineState → Prop := fun st' =>
  DonePS NoStop PairAt 16 LexLe rt S σ xs m0 st' ∨
    ∃ n' g', AtQ 16 F' k S σ xs m0 (node n') (fact rt S σ xs m0 n') g' st' ∧ μ n' g' st'.data < μ n g d

variable {k S : Nat} {rt : Runtime} {σ : RtState} {xs : List T} {m0 : MachineData}

/-- At cut `n'`, of smaller measure. -/
theorem Next.to {n : Nat} {g : Nat → BitVec 64} {d : MachineData} (n' : Nat) {g' : Nat → BitVec 64}
    {st' : MachineState} (h : AtQ 16 F' k S σ xs m0 (node n') (fact rt S σ xs m0 n') g' st')
    (hμ : μ n' g' st'.data < μ n g d) : Next k S rt σ xs m0 n g d st' :=
  .inr ⟨n', g', h, hμ⟩

end

end

end ProverAsm.Bus.X64.Sort.QsK.SsUU
