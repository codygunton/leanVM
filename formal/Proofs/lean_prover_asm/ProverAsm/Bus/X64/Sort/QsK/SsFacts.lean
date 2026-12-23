module

public import ProverAsm.Bus.X64.Sort.QsK.SsTop
public import ProverAsm.Bus.X64.Sort.SmallP.Lists

/-!
# The small sort inlined in a quicksort: the facts its cuts carry

Both monomorphs' small sorts (`QsK.SsRng`, `QsK.SsUU`) place their cuts' ghosts and scratch alike, so their facts are
one, over the order `Le` and a key `key` that orders as it (`SmallP`'s lists and merge model are over a key).

The quicksort's slice holds `pre ++ cur`, `pre` done; the small sort sorts `cur`, at `v = rdi + 16 |pre|` (ghost 20),
its `n` elements (ghost 21), `h = n / 2` (ghost 31). The runtime stays at `σc`: the small sort calls nothing but
`sort8_stable`, whose `RtPost` keeps it. The scratch is `sp`.

- `Base`: the direction flag clear, the runtime now at `σc`, the slice's `pre` as it was. `Gs`: `v` and `n`.
- `P26`, `P34`: after the first `sort8_stable`, the scratch's first `8` sorted `cur`'s first; after the second, the
  scratch's `[h, h + 8)` too. `PS2`: below `8` elements, `cur` in place.
- `Pres p0`: the halves presorted, the scratch's first `p0` of each half insertion step `p0` of its elements;
  `PLp`, `PRp`: the left half's insertion, the right half's with the left half sorted.
- `Head`, `Hole`: an insertion's step `i` (ghost 22, `16 i` ghost 29) of a half from offset `o`: its head, `v[o + i]`
  (ghost 23) and the scratch's `[o + i - 1]` (ghost 24); its inner loop, the hole at `p` (`16 p` ghost 25 at `lb`),
  `L[p .. i)` one place right, `tmp = L[i]` (ghosts 26, 27) below `L[p - 1 .. i)`.
- `Halves W`, `Ends`: the merge's, as `SmallP`'s: the scratch holds the sorted halves `W`; after `k` steps from each end
  the slice's `V` has the merge's first and last `k`. `PMg`: the fronts (left ghost 36, right 35), the backs (left 39,
  right 38; each `16` below its run's rest), the output's front and back (37, 40), the steps left (41). `POd`: after
  `h` steps.
-/

namespace ProverAsm.Bus.X64.Sort.QsK.SsF

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs ProverAsm.Bus.X64.Sort.SmallP

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels] (Le : T → T → Prop) (key : T → Nat) (rt : Runtime) (S : Nat) (σ : RtState) (xs : List T)
  (m0 : MachineData) (σc : RtState) (pre cur : List T)

/-- `cur`'s address. -/
abbrev vC : BitVec 64 := off (reg m0 .rdi) (16 * pre.length)

/-- The direction flag clear, the runtime now at `σc`, `pre` as it was, `pre` done and the slice a permutation of
`xs` with `cur`. -/
def Base (d : MachineData) : Prop :=
  d.df = false ∧ RtNow 16 rt S σ xs m0 σc d ∧ EAt d (reg m0 .rdi) pre ∧ (pre ++ cur).Perm xs ∧
    Model.Sort.Done Le pre cur

/-- The small sort's ghosts: `v`, `n`, both as `cur` has them. -/
def Gs (g : Nat → BitVec 64) : Prop :=
  g 20 = vC m0 pre ∧ g 21 = BitVec.ofNat 64 cur.length ∧ cur.length < 33

/-- After the first `sort8_stable`: from `16` elements, the scratch's first `8` sorted `cur`'s first. -/
def P26 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base Le rt S σ xs m0 σc pre cur d ∧ Gs m0 pre cur g ∧ 16 ≤ cur.length ∧ EAt d (vC m0 pre) cur ∧
    ∃ Y, Y.Perm (cur.take 8) ∧ Y.Pairwise Le ∧ EAt d (sp m0) Y

/-- After the second: the scratch's `[h, h + 8)` sorted `cur`'s. -/
def P34 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  P26 Le rt S σ xs m0 σc pre cur g d ∧
    ∃ Y, Y.Perm ((cur.drop (hl cur)).take 8) ∧ Y.Pairwise Le ∧ EAt d (el (sp m0) (hl cur)) Y

/-- Below `8` elements, `h` (ghost 31). -/
def PS2 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base Le rt S σ xs m0 σc pre cur d ∧ Gs m0 pre cur g ∧ 2 ≤ cur.length ∧ cur.length < 8 ∧ EAt d (vC m0 pre) cur ∧
    g 31 = BitVec.ofNat 64 (hl cur)

/-- The right half presorted: the scratch's first `p0` of it `R`'s, insertion step `p0` of its elements; the
presorted count ghost 30, `h` and `n - h` ghosts 31 and 32. -/
def RPres (g : Nat → BitVec 64) (d : MachineData) (p0 : Nat) (R : List T) : Prop :=
  1 ≤ p0 ∧ p0 ≤ hl cur ∧ Ins key (srcR cur) R p0 ∧ EAt d (el (sp m0) (hl cur)) (R.take p0) ∧
    g 30 = BitVec.ofNat 64 p0 ∧ g 31 = BitVec.ofNat 64 (hl cur) ∧ g 32 = BitVec.ofNat 64 (cur.length - hl cur)

/-- The halves presorted: the left half's as `RPres` the right's. -/
def Pres (g : Nat → BitVec 64) (d : MachineData) (p0 : Nat) (L R : List T) : Prop :=
  RPres key m0 cur g d p0 R ∧ Ins key (srcL cur) L p0 ∧ EAt d (sp m0) (L.take p0)

/-- The left half's insertion, from the presorted `p0 < h`. -/
def PLp (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base Le rt S σ xs m0 σc pre cur d ∧ Gs m0 pre cur g ∧ 2 ≤ cur.length ∧ EAt d (vC m0 pre) cur ∧
    ∃ p0 L R, Pres key m0 cur g d p0 L R ∧ p0 < hl cur

/-- The left half `SL` sorted in the scratch. -/
def LSorted (d : MachineData) : Prop :=
  ∃ SL, SL.Perm (srcL cur) ∧ (SL.Pairwise fun x y => key x ≤ key y) ∧ EAt d (sp m0) SL

/-- The right half's insertion, the left half sorted. -/
def PRp (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base Le rt S σ xs m0 σc pre cur d ∧ Gs m0 pre cur g ∧ 2 ≤ cur.length ∧ EAt d (vC m0 pre) cur ∧
    (∃ p0 R, RPres key m0 cur g d p0 R) ∧ LSorted key m0 cur d

/-- What the insertions' cuts share. -/
def Cur (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base Le rt S σ xs m0 σc pre cur d ∧ Gs m0 pre cur g ∧ 2 ≤ cur.length ∧ g 31 = BitVec.ofNat 64 (hl cur) ∧
    g 32 = BitVec.ofNat 64 (cur.length - hl cur) ∧ EAt d (vC m0 pre) cur

/-- The head of a half's step `i`, the half from offset `o` of the elements `src`. -/
def Head (o : Nat) (src : List T) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i L, 1 ≤ i ∧ i < src.length ∧ Ins key src L i ∧ EAt d (el (sp m0) o) (L.take i) ∧
    g 22 = BitVec.ofNat 64 i ∧ g 29 = BitVec.ofNat 64 (16 * i) ∧ g 23 = el (vC m0 pre) (o + i) ∧
    g 24 = el (sp m0) (o + i - 1)

/-- The inner loop of a half's step `i`, the hole at `p`: `L[p .. i)` one place right, each above `tmp = L[i]` (ghosts
26, 27), as `L[p - 1]`. -/
def Hole (o : Nat) (src : List T) (g : Nat → BitVec 64) (d : MachineData) (p : Nat) : Prop :=
  ∃ i L, 1 ≤ i ∧ i < src.length ∧ Ins key src L i ∧ p ≤ i ∧
    EAt d (el (sp m0) o) ((holeAt L p i (L.getD p default)).take (i + 1)) ∧
    g 22 = BitVec.ofNat 64 i ∧ g 29 = BitVec.ofNat 64 (16 * i) ∧
    g 26 = BitVec.ofNat 64 (L.getD i default).1 ∧ g 27 = BitVec.ofNat 64 (L.getD i default).2 ∧
    ∀ r, p - 1 ≤ r → r < i → key (L.getD i default) < key (L.getD r default)

/-- The left half's: the right half presorted. -/
def LeftX (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ p0 R, RPres key m0 cur g d p0 R

/-- The right half's: the left half sorted, `v + 16 h` (ghost 33), the scratch's `[h]` (34). -/
def RightX (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  LSorted key m0 cur d ∧ g 33 = el (vC m0 pre) (hl cur) ∧ g 34 = el (sp m0) (hl cur)

/-- The left half's head. -/
def PLa (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Cur Le rt S σ xs m0 σc pre cur g d ∧ Head key m0 pre 0 (srcL cur) g d ∧ LeftX key m0 cur g d

/-- The left half's inner loop, the hole at `p ≥ 1` (`16 p` ghost 25), the scratch's `[p - 2]` at ghost 24. -/
def PLb (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Cur Le rt S σ xs m0 σc pre cur g d ∧
    (∃ p, 1 ≤ p ∧ Hole key m0 0 (srcL cur) g d p ∧ g 25 = BitVec.ofNat 64 (16 * p) ∧
      g 24 + BitVec.ofNat 64 16 = el (sp m0) (p - 1)) ∧ LeftX key m0 cur g d

/-- The left half's hole at `0`. -/
def PLz (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Cur Le rt S σ xs m0 σc pre cur g d ∧ Hole key m0 0 (srcL cur) g d 0 ∧ g 24 = sp m0 ∧ LeftX key m0 cur g d

/-- The right half's head. -/
def PRa (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Cur Le rt S σ xs m0 σc pre cur g d ∧ Head key m0 pre (hl cur) (srcR cur) g d ∧ RightX key m0 pre cur g d

/-- The right half's inner loop. -/
def PRb (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Cur Le rt S σ xs m0 σc pre cur g d ∧
    (∃ p, 1 ≤ p ∧ Hole key m0 (hl cur) (srcR cur) g d p ∧ g 25 = BitVec.ofNat 64 (16 * p) ∧
      g 24 + BitVec.ofNat 64 16 = el (sp m0) (hl cur + p - 1)) ∧
    RightX key m0 pre cur g d

/-- The right half's hole at `0`. -/
def PRz (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Cur Le rt S σ xs m0 σc pre cur g d ∧ Hole key m0 (hl cur) (srcR cur) g d 0 ∧ g 24 = el (sp m0) (hl cur) ∧
    RightX key m0 pre cur g d

/-! ## The merge -/

/-- The halves sorted in the scratch, `W`. -/
def Halves (d : MachineData) (W : List T) : Prop :=
  W.length = cur.length ∧ (W.take (hl cur)).Perm (srcL cur) ∧
    ((W.take (hl cur)).Pairwise fun x y => key x ≤ key y) ∧ (W.drop (hl cur)).Perm (srcR cur) ∧
    ((W.drop (hl cur)).Pairwise fun x y => key x ≤ key y) ∧ EAt d (sp m0) W

/-- After `k` steps from each end: the fronts at `a` of the left half and `b` of the right, the backs at `p` and `q`
(their counts left); the slice's `V`, its first and last `k` the merge's. -/
def Ends (W : List T) (k a b p q : Nat) (V : List T) (d : MachineData) : Prop :=
  a ≤ hl cur ∧ p ≤ hl cur ∧ b ≤ cur.length - hl cur ∧ q ≤ cur.length - hl cur ∧
    (mT key W (hl cur)).drop k = ((lT (hl cur)).drop a).merge ((rT (hl cur) cur.length).drop b) (tle key W) ∧
    (mT key W (hl cur)).take (cur.length - k) =
      ((lT (hl cur)).take p).merge ((rT (hl cur) cur.length).take q) (tle key W) ∧
    V.length = cur.length ∧ V.take k = (out key W (hl cur)).take k ∧
    V.drop (cur.length - k) = (out key W (hl cur)).drop (cur.length - k) ∧ EAt d (vC m0 pre) V

/-- The merge's loop after `k < h` steps. -/
def PMg (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base Le rt S σ xs m0 σc pre cur d ∧ Gs m0 pre cur g ∧ 2 ≤ cur.length ∧
    ∃ W k a b p q V, Halves key m0 cur d W ∧ k < hl cur ∧ Ends key m0 pre cur W k a b p q V d ∧
      g 36 = el (sp m0) a ∧ g 35 = el (sp m0) (hl cur + b) ∧ g 39 + BitVec.ofNat 64 16 = el (sp m0) p ∧
      g 38 + BitVec.ofNat 64 16 = el (sp m0) (hl cur + q) ∧ g 37 = el (vC m0 pre) k ∧
      g 40 = el (vC m0 pre) (cur.length - 1 - k) ∧ g 41 = BitVec.ofNat 64 (hl cur - k)

/-- After the loop, `h` steps from each end. -/
def POd (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base Le rt S σ xs m0 σc pre cur d ∧ Gs m0 pre cur g ∧ 2 ≤ cur.length ∧
    ∃ W a b p q V, Halves key m0 cur d W ∧ Ends key m0 pre cur W (hl cur) a b p q V d ∧
      g 36 = el (sp m0) a ∧ g 35 = el (sp m0) (hl cur + b) ∧ g 39 + BitVec.ofNat 64 16 = el (sp m0) p ∧
      g 38 + BitVec.ofNat 64 16 = el (sp m0) (hl cur + q) ∧ g 37 = el (vC m0 pre) (hl cur)

end

end

end ProverAsm.Bus.X64.Sort.QsK.SsF
