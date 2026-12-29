module

public import ProverAsm.Bus.X64.Sort.QsK.SsUU.Cuts
public import ProverAsm.Bus.X64.Sort.QsK.SsTop
public import ProverAsm.Bus.X64.Sort.QsK.Head
public import ProverAsm.Bus.X64.Sort.SmallP.Lists

/-!
# `quicksort<(usize, usize)>`'s small sort: the facts its cuts carry

The quicksort's slice holds `pre ++ cur`, `pre` done; the small sort sorts `cur`, at `v = rdi + 16 |pre|` (ghost 20),
its `n` elements (ghost 21), `h = n / 2` (ghost 31). The runtime stays at `σc`: the small sort calls nothing but
`sort8_stable`, whose `RtPost` keeps it. The scratch is `QsK.sp`, `16(%rsp)`.

On lists, the pairs ordered lexicographically are the naturals `keyUU` (`lexLe_key`): `SmallP`'s lists of any key
(`SmallP.Lists`, `SmallP.Model`) serve.

- `Base`: the direction flag clear, the runtime now at `σc`, the slice's `pre` as it was.
- `P26`, `P34`: after the first `sort8_stable`, the scratch's first `8` sorted `cur`'s first; after the second, the
  scratch's `[h, h + 8)` too.
- `PS2`: below `8` elements, `cur` in place.
- `Pres p0`: the halves presorted, the scratch's first `p0` of each half a sorted permutation of its first `p0`;
  `RPres` its right half, `PRp` with the left half sorted.
-/

namespace ProverAsm.Bus.X64.Sort.QsK.SsUU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs ProverAsm.Bus.X64.Sort.SmallP

set_option Elab.async false

@[expose] public section

/-- A pair as a natural: its first word, then its second. -/
def keyUU (x : T) : Nat := x.1 * 2 ^ 64 + x.2

/-- On words, the lexicographic order is the key's. -/
theorem lexLe_key {x y : T} (hx : x.2 < 2 ^ 64) (hy : y.2 < 2 ^ 64) : LexLe x y ↔ keyUU x ≤ keyUU y := by
  unfold LexLe keyUU
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · have : (x.1 + 1) * 2 ^ 64 ≤ y.1 * 2 ^ 64 := Nat.mul_le_mul_right _ h
      rw [Nat.succ_mul] at this
      omega
    · rw [h1]; omega
  · intro h
    rcases Nat.lt_trichotomy x.1 y.1 with h1 | h1 | h1
    · exact .inl h1
    · exact .inr ⟨h1, by rw [h1] at h; omega⟩
    · have : (y.1 + 1) * 2 ^ 64 ≤ x.1 * 2 ^ 64 := Nat.mul_le_mul_right _ h1
      rw [Nat.succ_mul] at this
      omega

section
variable [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (xs : List T) (m0 : MachineData) (σc : RtState)
  (pre cur : List T)

/-- `cur`'s address. -/
abbrev vC : BitVec 64 := off (reg m0 .rdi) (16 * pre.length)

/-- The direction flag clear, the runtime now at `σc`, `pre` as it was, `pre` done and the slice a permutation of
`xs` with `cur`. -/
def Base (d : MachineData) : Prop :=
  d.df = false ∧ RtNow 16 rt S σ xs m0 σc d ∧ EAt d (reg m0 .rdi) pre ∧ (pre ++ cur).Perm xs ∧
    Model.Sort.Done LexLe pre cur

/-- The small sort's ghosts: `v`, `n`, both as `cur` has them. -/
def Gs (g : Nat → BitVec 64) : Prop :=
  g 20 = vC m0 pre ∧ g 21 = BitVec.ofNat 64 cur.length ∧ cur.length < 33

/-- After the first `sort8_stable`: from `16` elements, the scratch's first `8` sorted `cur`'s first. -/
def P26 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base rt S σ xs m0 σc pre cur d ∧ Gs m0 pre cur g ∧ 16 ≤ cur.length ∧ EAt d (vC m0 pre) cur ∧
    ∃ Y, Y.Perm (cur.take 8) ∧ Y.Pairwise LexLe ∧ EAt d (sp m0) Y

/-- After the second: the scratch's `[h, h + 8)` sorted `cur`'s. -/
def P34 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  P26 rt S σ xs m0 σc pre cur g d ∧
    ∃ Y, Y.Perm ((cur.drop (hl cur)).take 8) ∧ Y.Pairwise LexLe ∧ EAt d (el (sp m0) (hl cur)) Y

/-- Below `8` elements, `h` (ghost 31). -/
def PS2 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base rt S σ xs m0 σc pre cur d ∧ Gs m0 pre cur g ∧ 2 ≤ cur.length ∧ cur.length < 8 ∧ EAt d (vC m0 pre) cur ∧
    g 31 = BitVec.ofNat 64 (hl cur)

/-- From `8` elements, below `16`: `h` (ghost 31), `v[h]` (25), the scratch (26) and its `[h]` (27). -/
def PS4 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base rt S σ xs m0 σc pre cur d ∧ Gs m0 pre cur g ∧ 8 ≤ cur.length ∧ cur.length < 16 ∧ EAt d (vC m0 pre) cur ∧
    g 31 = BitVec.ofNat 64 (hl cur) ∧ g 25 = el (vC m0 pre) (hl cur) ∧ g 26 = sp m0 ∧ g 27 = el (sp m0) (hl cur)

/-- The first `sort4_stable`'s picks (ghosts 22, 23, 24, 28). -/
def PQ1 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PS4 rt S σ xs m0 σc pre cur g d ∧ let s := s4 (ltI keyUU cur) 0
    g 22 = el (vC m0 pre) s.1 ∧ g 23 = el (vC m0 pre) s.2.1 ∧ g 24 = el (vC m0 pre) s.2.2.1 ∧
      g 28 = el (vC m0 pre) s.2.2.2

/-- The first group's three below its maximum (ghost 28) in the scratch; the second group's picks (22, 23, 24, 29). -/
def PQ2 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PS4 rt S σ xs m0 σc pre cur g d ∧ EAt d (sp m0) ((grp keyUU cur 0).take 3) ∧
    g 28 = el (vC m0 pre) (s4 (ltI keyUU cur) 0).2.2.2 ∧ let s := s4 (ltI keyUU cur) (hl cur)
    g 22 = el (vC m0 pre) s.1 ∧ g 23 = el (vC m0 pre) s.2.1 ∧ g 24 = el (vC m0 pre) s.2.2.1 ∧
      g 29 = el (vC m0 pre) s.2.2.2

/-- The halves presorted: the scratch's first `p0` of the left half and of the right `L`'s and `R`'s, insertion steps
`p0` of the halves; the presorted count ghost 30, `h` and `n - h` ghosts 31 and 32. -/
def Pres (g : Nat → BitVec 64) (d : MachineData) (p0 : Nat) (L R : List T) : Prop :=
  1 ≤ p0 ∧ p0 ≤ hl cur ∧ Ins keyUU (srcL cur) L p0 ∧ Ins keyUU (srcR cur) R p0 ∧ EAt d (sp m0) (L.take p0) ∧
    EAt d (el (sp m0) (hl cur)) (R.take p0) ∧ g 30 = BitVec.ofNat 64 p0 ∧ g 31 = BitVec.ofNat 64 (hl cur) ∧
    g 32 = BitVec.ofNat 64 (cur.length - hl cur)

/-- The left half's insertion, from the presorted `p0 < h`. -/
def PLp (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base rt S σ xs m0 σc pre cur d ∧ Gs m0 pre cur g ∧ 2 ≤ cur.length ∧ EAt d (vC m0 pre) cur ∧
    ∃ p0 L R, Pres m0 cur g d p0 L R ∧ p0 < hl cur

/-- The right half presorted: `Pres`'s right half, the presorted count, `h` and `n - h`. -/
def RPres (g : Nat → BitVec 64) (d : MachineData) (p0 : Nat) (R : List T) : Prop :=
  1 ≤ p0 ∧ p0 ≤ hl cur ∧ Ins keyUU (srcR cur) R p0 ∧ EAt d (el (sp m0) (hl cur)) (R.take p0) ∧
    g 30 = BitVec.ofNat 64 p0 ∧ g 31 = BitVec.ofNat 64 (hl cur) ∧ g 32 = BitVec.ofNat 64 (cur.length - hl cur)

/-- The right half's, the left half `SL` sorted in the scratch. -/
def PRp (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base rt S σ xs m0 σc pre cur d ∧ Gs m0 pre cur g ∧ 2 ≤ cur.length ∧ EAt d (vC m0 pre) cur ∧
    ∃ p0 R SL, RPres m0 cur g d p0 R ∧ SL.Perm (srcL cur) ∧ (SL.Pairwise fun x y => keyUU x ≤ keyUU y) ∧
      EAt d (sp m0) SL

omit [Kraken.Labels] in
/-- `Pres`'s right half. -/
theorem Pres.r {g : Nat → BitVec 64} {d : MachineData} {p0 : Nat} {L R : List T} (h : Pres m0 cur g d p0 L R) :
    RPres m0 cur g d p0 R :=
  ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

end

end

end ProverAsm.Bus.X64.Sort.QsK.SsUU
