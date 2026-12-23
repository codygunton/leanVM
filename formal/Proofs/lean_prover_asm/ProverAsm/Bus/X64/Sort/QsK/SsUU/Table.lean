module

public import ProverAsm.Bus.X64.Sort.QsK.SsUU.Facts
public import ProverAsm.Bus.X64.Sort.SmallP.Model

/-!
# `quicksort<(usize, usize)>`'s small sort: the frame's top as a table of cuts

After `ss_step`, the small sort runs in the frame's top (`F' = 48` bytes): the cuts `s2`, `lp`, `la`, `lb`, `lz`, `rp`,
`ra`, `rb`, `rz`, `mg`, `od` (`node`), their facts (`fact`) and the measure each step decreases (`μ`).

The facts of the insertions and the merge, over `cur` (`n` elements, `h = hl cur`) after the done `pre`, the runtime
at `σc`, as `SmallP`'s over the key `keyUU` (`Ins`, `holeAt`, `mT`, `out`):

- `Cur`: `Base`, `Gs`, at least `2` elements, `h` (ghost 31) and `n - h` (ghost 32).
- `Head o src`: step `i` (ghost 22, `16 i` ghost 29) of a half from offset `o` of its elements `src`: the scratch's
  first `i` of the half `L.take i`, `v[o + i]` (ghost 23), the scratch's `[o + i - 1]` (ghost 24).
- `Hole o src p`: the inner loop of step `i`: the scratch's first `i + 1` of the half `holeAt L p i L[p]` (`L[p .. i)`
  one place right), `tmp = L[i]` (ghosts 26, 27) below `L[p - 1 .. i)`. At `lb` (`1 ≤ p`, `16 p` ghost 25) the
  scratch's `[o + p - 2]` at ghost 24 (`16` below the scratch for `o + p = 1`); at `lz` (`p = 0`) the hole at the
  half's first.
- `LeftX`: the right half presorted (`RPres`). `RightX`: the left half sorted (`SL`), `v + 16 h`
  (ghost 33), the scratch's `[h]` (ghost 34).
- `Halves W`, `Ends`: the merge's, as `SmallP`'s: the scratch holds the sorted halves `W`; after `k` steps from each end
  the slice's `V` has the merge's first and last `k`.
- `PMg`: the fronts (left ghost 36, right 35), the backs (left 39, right 38; each `16` below its run's rest), the
  output's front and back (37, 40), the steps left (41). `POd`: after `h` steps, the fronts, the backs and the output's
  front.
-/

namespace ProverAsm.Bus.X64.Sort.QsK.SsUU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs ProverAsm.Bus.X64.Sort.SmallP

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (xs : List T) (m0 : MachineData) (σc : RtState)
  (pre cur : List T)

/-- What the insertions' and the merge's cuts share. -/
def Cur (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base rt S σ xs m0 σc pre cur d ∧ Gs m0 pre cur g ∧ 2 ≤ cur.length ∧ g 31 = BitVec.ofNat 64 (hl cur) ∧
    g 32 = BitVec.ofNat 64 (cur.length - hl cur)

/-- The head of a half's step `i`, the half from offset `o` of the elements `src`. -/
def Head (o : Nat) (src : List T) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i L, 1 ≤ i ∧ i < src.length ∧ Ins keyUU src L i ∧ EAt d (el (sp m0) o) (L.take i) ∧
    g 22 = BitVec.ofNat 64 i ∧ g 29 = BitVec.ofNat 64 (16 * i) ∧ g 23 = el (vC m0 pre) (o + i) ∧
    g 24 = el (sp m0) (o + i - 1)

/-- The inner loop of a half's step `i`, the hole at `p`: `L[p .. i)` one place right, each above `tmp = L[i]` (ghosts
26, 27), as `L[p - 1]`. -/
def Hole (o : Nat) (src : List T) (g : Nat → BitVec 64) (d : MachineData) (p : Nat) : Prop :=
  ∃ i L, 1 ≤ i ∧ i < src.length ∧ Ins keyUU src L i ∧ p ≤ i ∧
    EAt d (el (sp m0) o) ((holeAt L p i (L.getD p default)).take (i + 1)) ∧
    g 22 = BitVec.ofNat 64 i ∧ g 29 = BitVec.ofNat 64 (16 * i) ∧
    g 26 = BitVec.ofNat 64 (L.getD i default).1 ∧ g 27 = BitVec.ofNat 64 (L.getD i default).2 ∧
    ∀ r, p - 1 ≤ r → r < i → keyUU (L.getD i default) < keyUU (L.getD r default)

/-- The left half's: the right half presorted. -/
def LeftX (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ p0 R, RPres m0 cur g d p0 R

/-- The right half's: the left half sorted, `v + 16 h` (ghost 33), the scratch's `[h]` (34). -/
def RightX (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ SL, SL.Perm (srcL cur) ∧ (SL.Pairwise fun x y => keyUU x ≤ keyUU y) ∧ EAt d (sp m0) SL ∧
    g 33 = el (vC m0 pre) (hl cur) ∧ g 34 = el (sp m0) (hl cur)

/-- The left half's head. -/
def PLa (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Cur rt S σ xs m0 σc pre cur g d ∧ EAt d (vC m0 pre) cur ∧ Head m0 pre 0 (srcL cur) g d ∧ LeftX m0 cur g d

/-- The left half's inner loop, the hole at `p ≥ 1` (`16 p` ghost 25), the scratch's `[p - 2]` at ghost 24. -/
def PLb (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Cur rt S σ xs m0 σc pre cur g d ∧ EAt d (vC m0 pre) cur ∧
    (∃ p, 1 ≤ p ∧ Hole m0 0 (srcL cur) g d p ∧ g 25 = BitVec.ofNat 64 (16 * p) ∧
      g 24 + BitVec.ofNat 64 16 = el (sp m0) (p - 1)) ∧ LeftX m0 cur g d

/-- The left half's hole at `0`. -/
def PLz (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Cur rt S σ xs m0 σc pre cur g d ∧ EAt d (vC m0 pre) cur ∧ Hole m0 0 (srcL cur) g d 0 ∧ g 24 = sp m0 ∧
    LeftX m0 cur g d

def PRa (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Cur rt S σ xs m0 σc pre cur g d ∧ EAt d (vC m0 pre) cur ∧ Head m0 pre (hl cur) (srcR cur) g d ∧
    RightX m0 pre cur g d

def PRb (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Cur rt S σ xs m0 σc pre cur g d ∧ EAt d (vC m0 pre) cur ∧
    (∃ p, 1 ≤ p ∧ Hole m0 (hl cur) (srcR cur) g d p ∧ g 25 = BitVec.ofNat 64 (16 * p) ∧
      g 24 + BitVec.ofNat 64 16 = el (sp m0) (hl cur + p - 1)) ∧
    RightX m0 pre cur g d

def PRz (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Cur rt S σ xs m0 σc pre cur g d ∧ EAt d (vC m0 pre) cur ∧ Hole m0 (hl cur) (srcR cur) g d 0 ∧
    g 24 = el (sp m0) (hl cur) ∧ RightX m0 pre cur g d

/-! ## The merge -/

/-- The halves sorted in the scratch, `W`. -/
def Halves (d : MachineData) (W : List T) : Prop :=
  W.length = cur.length ∧ (W.take (hl cur)).Perm (srcL cur) ∧
    ((W.take (hl cur)).Pairwise fun x y => keyUU x ≤ keyUU y) ∧ (W.drop (hl cur)).Perm (srcR cur) ∧
    ((W.drop (hl cur)).Pairwise fun x y => keyUU x ≤ keyUU y) ∧ EAt d (sp m0) W

/-- After `k` steps from each end: the fronts at `a` of the left half and `b` of the right, the backs at `p` and `q`
(their counts left); the slice's `V`, its first and last `k` the merge's. -/
def Ends (W : List T) (k a b p q : Nat) (V : List T) (d : MachineData) : Prop :=
  a ≤ hl cur ∧ p ≤ hl cur ∧ b ≤ cur.length - hl cur ∧ q ≤ cur.length - hl cur ∧
    (mT keyUU W (hl cur)).drop k = ((lT (hl cur)).drop a).merge ((rT (hl cur) cur.length).drop b) (tle keyUU W) ∧
    (mT keyUU W (hl cur)).take (cur.length - k) =
      ((lT (hl cur)).take p).merge ((rT (hl cur) cur.length).take q) (tle keyUU W) ∧
    V.length = cur.length ∧ V.take k = (out keyUU W (hl cur)).take k ∧
    V.drop (cur.length - k) = (out keyUU W (hl cur)).drop (cur.length - k) ∧ EAt d (vC m0 pre) V

/-- The merge's loop after `k < h` steps. -/
def PMg (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base rt S σ xs m0 σc pre cur d ∧ Gs m0 pre cur g ∧ 2 ≤ cur.length ∧
    ∃ W k a b p q V, Halves m0 cur d W ∧ k < hl cur ∧ Ends m0 pre cur W k a b p q V d ∧
      g 36 = el (sp m0) a ∧ g 35 = el (sp m0) (hl cur + b) ∧ g 39 + BitVec.ofNat 64 16 = el (sp m0) p ∧
      g 38 + BitVec.ofNat 64 16 = el (sp m0) (hl cur + q) ∧ g 37 = el (vC m0 pre) k ∧
      g 40 = el (vC m0 pre) (cur.length - 1 - k) ∧ g 41 = BitVec.ofNat 64 (hl cur - k)

/-- After the loop, `h` steps from each end. -/
def POd (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base rt S σ xs m0 σc pre cur d ∧ Gs m0 pre cur g ∧ 2 ≤ cur.length ∧
    ∃ W a b p q V, Halves m0 cur d W ∧ Ends m0 pre cur W (hl cur) a b p q V d ∧
      g 36 = el (sp m0) a ∧ g 35 = el (sp m0) (hl cur + b) ∧ g 39 + BitVec.ofNat 64 16 = el (sp m0) p ∧
      g 38 + BitVec.ofNat 64 16 = el (sp m0) (hl cur + q) ∧ g 37 = el (vC m0 pre) (hl cur)

end

/-! ## The table -/

/-- The cuts of the frame's top. -/
def node : Nat → Cut2
  | 0 => s2 | 1 => lp | 2 => la | 3 => lb | 4 => lz | 5 => rp | 6 => ra | 7 => rb | 8 => rz | 9 => mg | _ => od

/-- The cuts' facts, each for some runtime state `σc` and slice `pre ++ cur`. -/
def fact [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (xs : List T) (m0 : MachineData) :
    Nat → (Nat → BitVec 64) → MachineData → Prop
  | 0 => fun g d => ∃ σc pre cur, PS2 rt S σ xs m0 σc pre cur g d
  | 1 => fun g d => ∃ σc pre cur, PLp rt S σ xs m0 σc pre cur g d
  | 2 => fun g d => ∃ σc pre cur, PLa rt S σ xs m0 σc pre cur g d
  | 3 => fun g d => ∃ σc pre cur, PLb rt S σ xs m0 σc pre cur g d
  | 4 => fun g d => ∃ σc pre cur, PLz rt S σ xs m0 σc pre cur g d
  | 5 => fun g d => ∃ σc pre cur, PRp rt S σ xs m0 σc pre cur g d
  | 6 => fun g d => ∃ σc pre cur, PRa rt S σ xs m0 σc pre cur g d
  | 7 => fun g d => ∃ σc pre cur, PRb rt S σ xs m0 σc pre cur g d
  | 8 => fun g d => ∃ σc pre cur, PRz rt S σ xs m0 σc pre cur g d
  | 9 => fun g d => ∃ σc pre cur, PMg rt S σ xs m0 σc pre cur g d
  | _ => fun g d => ∃ σc pre cur, POd rt S σ xs m0 σc pre cur g d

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
  DoneP PairAt 16 LexLe rt S σ xs m0 st' ∨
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
