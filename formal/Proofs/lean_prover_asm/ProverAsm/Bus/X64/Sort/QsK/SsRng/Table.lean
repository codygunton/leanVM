module

public import ProverAsm.Bus.X64.Sort.QsK.SsRng.Cuts
public import ProverAsm.Bus.X64.Sort.QsK.SsFacts
public import ProverAsm.Bus.X64.Sort.QsK.SsLeaf

/-!
# `quicksort<Range<usize>>`'s small sort: its facts and the frame's top as a table of cuts

Ranges compare by their start: the order `LeR`, the key `Prod.fst` (`QsK.SsF`'s facts over them).

The facts of the presort from `8` elements, as `SmallP`'s over `cur` (`s4`, `grp`):
- `PS8`: `cur` in place, `8 ≤ n < 16`, `h` (ghost 31).
- `PQ1`: the first group's choices (ghosts 33 to 36: its minimum, `unknown_left`, `unknown_right`, maximum).
- `PQ2`: the first group's three below its maximum in the scratch, the maximum (ghost 36); the second group's choices
  (37 to 40: its minimum, maximum, `unknown_right`, `unknown_left`).

The merge spills `n` to the scratch's `8` bytes below (`Spill`), which its end reads; the right half's cuts and the
merge's have the spill's region at ghost 42 (`SpAt`).

After `ss_step`, the small sort runs in the frame's top: the cuts `s8` to `od` (`node`), their facts (`fact`) and the
measure each step decreases (`μ`).
-/

namespace ProverAsm.Bus.X64.Sort.QsK.SsRng

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs ProverAsm.Bus.X64.Sort.SmallP ProverAsm.Bus.X64.Sort.QsK.SsF

set_option Elab.async false

@[expose] public section

/-- Ranges by their start. -/
abbrev LeR (x y : T) : Prop := x.1 ≤ y.1

/-- A range's start, its key. -/
abbrev keyR (x : T) : Nat := x.1

section
variable [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (xs : List T) (m0 : MachineData) (σc : RtState)
  (pre cur : List T)

/-- From `8` elements, before the presort. -/
def PS8 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base LeR rt S σ xs m0 σc pre cur d ∧ Gs m0 pre cur g ∧ 8 ≤ cur.length ∧ cur.length < 16 ∧
    EAt d (vC m0 pre) cur ∧ g 31 = BitVec.ofNat 64 (hl cur)

/-- The first group's choices (ghosts 33 to 36). -/
def PQ1 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PS8 rt S σ xs m0 σc pre cur g d ∧ let s := s4 (ltI keyR cur) 0
    g 33 = el (vC m0 pre) s.1 ∧ g 34 = el (vC m0 pre) s.2.1 ∧ g 35 = el (vC m0 pre) s.2.2.1 ∧
      g 36 = el (vC m0 pre) s.2.2.2

/-- The first group's three below its maximum (ghost 36) in the scratch; the second group's choices (37 to 40). -/
def PQ2 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PS8 rt S σ xs m0 σc pre cur g d ∧ EAt d (sp m0) ((grp keyR cur 0).take 3) ∧
    g 36 = el (vC m0 pre) (s4 (ltI keyR cur) 0).2.2.2 ∧ let s := s4 (ltI keyR cur) (hl cur)
    g 37 = el (vC m0 pre) s.1 ∧ g 38 = el (vC m0 pre) s.2.2.2 ∧ g 39 = el (vC m0 pre) s.2.2.1 ∧
      g 40 = el (vC m0 pre) s.2.1

/-- The spill's `n`, `8` bytes below the scratch. -/
def Spill (d : MachineData) : Prop := UsizeAt d.dmem (sp m0 - BitVec.ofNat 64 8) cur.length

/-- The spill's region (ghost 42), `24` bytes from `24` below the scratch. -/
def SpAt (g : Nat → BitVec 64) : Prop := g 42 = sp m0 - BitVec.ofNat 64 24

end

/-! ## The table -/

/-- The cuts of the frame's top. -/
def node : Nat → Cut2
  | 0 => s8 | 1 => q1 | 2 => q2 | 3 => s2 | 4 => lp | 5 => la | 6 => lb | 7 => lz | 8 => rp | 9 => ra | 10 => rb
  | 11 => rz | 12 => mg | _ => od

/-- A cut's facts `P`, for some runtime state `σc` and slice `pre ++ cur`; its regions past the frame in `cur` or the
scratch's area (`Ss.Parts`, from the spill, `848` below the entry's RSP). -/
def At [Kraken.Labels] (xs : List T) (m0 : MachineData) (c : Cut2)
    (P : RtState → List T → List T → (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  ∃ σc pre cur, P σc pre cur g d ∧ Ss.Parts 848 xs m0 pre c g

/-- The cuts' facts. -/
def fact [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (xs : List T) (m0 : MachineData) :
    Nat → (Nat → BitVec 64) → MachineData → Prop
  | 0 => At xs m0 s8 (PS8 rt S σ xs m0)
  | 1 => At xs m0 q1 (PQ1 rt S σ xs m0)
  | 2 => At xs m0 q2 (PQ2 rt S σ xs m0)
  | 3 => At xs m0 s2 (PS2 LeR rt S σ xs m0)
  | 4 => At xs m0 lp (PLp LeR keyR rt S σ xs m0)
  | 5 => At xs m0 la (PLa LeR keyR rt S σ xs m0)
  | 6 => At xs m0 lb (PLb LeR keyR rt S σ xs m0)
  | 7 => At xs m0 lz (PLz LeR keyR rt S σ xs m0)
  | 8 => At xs m0 rp fun σc pre cur g d => PRp LeR keyR rt S σ xs m0 σc pre cur g d ∧ SpAt m0 g
  | 9 => At xs m0 ra fun σc pre cur g d => PRa LeR keyR rt S σ xs m0 σc pre cur g d ∧ SpAt m0 g
  | 10 => At xs m0 rb fun σc pre cur g d => PRb LeR keyR rt S σ xs m0 σc pre cur g d ∧ SpAt m0 g
  | 11 => At xs m0 rz fun σc pre cur g d => PRz LeR keyR rt S σ xs m0 σc pre cur g d ∧ SpAt m0 g
  | 12 => At xs m0 mg fun σc pre cur g d => PMg LeR keyR rt S σ xs m0 σc pre cur g d ∧ Spill m0 cur d ∧ SpAt m0 g
  | _ => At xs m0 od fun σc pre cur g d => POd LeR keyR rt S σ xs m0 σc pre cur g d ∧ Spill m0 cur d ∧ SpAt m0 g

/-- The stage: the presort, below `8` elements, the left half's insertion, the right half's, the merge, its end. -/
def rank : Nat → Nat
  | 0 => 9 | 1 => 8 | 2 => 7 | 3 => 7 | 4 => 6 | 5 | 6 | 7 => 5 | 8 => 4 | 9 | 10 | 11 => 3 | 12 => 1 | _ => 0

/-- Within an insertion, the element and the phase: the head, the hole by its place, the hole at `0`; within the
merge, the steps left. -/
def inner (n : Nat) (g : Nat → BitVec 64) : Nat :=
  match n with
  | 5 | 9 => (64 - min 64 (g 22).toNat) * 2048 + 1000
  | 6 | 10 => (64 - min 64 (g 22).toNat) * 2048 + min 999 (g 25).toNat
  | 7 | 11 => (64 - min 64 (g 22).toNat) * 2048
  | 12 => min 1000 (g 41).toNat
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
  DonePS NoStop PairAt 16 LeR rt S σ xs m0 st' ∨
    ∃ n' g', AtQ 16 F' k S σ xs m0 (node n') (fact rt S σ xs m0 n') g' st' ∧ μ n' g' st'.data < μ n g d

variable {k S : Nat} {rt : Runtime} {σ : RtState} {xs : List T} {m0 : MachineData}

/-- At cut `n'`, of smaller measure. -/
theorem Next.to {n : Nat} {g : Nat → BitVec 64} {d : MachineData} (n' : Nat) {g' : Nat → BitVec 64}
    {st' : MachineState} (h : AtQ 16 F' k S σ xs m0 (node n') (fact rt S σ xs m0 n') g' st')
    (hμ : μ n' g' st'.data < μ n g d) : Next k S rt σ xs m0 n g d st' :=
  .inr ⟨n', g', h, hμ⟩

end

end

end ProverAsm.Bus.X64.Sort.QsK.SsRng
