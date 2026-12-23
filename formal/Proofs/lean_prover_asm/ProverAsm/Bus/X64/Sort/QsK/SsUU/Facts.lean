module

public import ProverAsm.Bus.X64.Sort.QsK.SsUU.Cuts
public import ProverAsm.Bus.X64.Sort.QsK.Head
public import ProverAsm.Bus.X64.Sort.SmallP.Lists

/-!
# `quicksort<(usize, usize)>`'s small sort: the facts its cuts carry

The quicksort's slice holds `pre ++ cur`, `pre` done; the small sort sorts `cur`, at `v = rdi + 16 |pre|` (ghost 20),
its `n` elements (ghost 21), `h = n / 2` (ghost 31). The runtime stays at `σc`: the small sort calls nothing but
`sort8_stable`, whose `RtPost` keeps it. The scratch `sp` is `824` bytes below the entry's RSP (`16(%rsp)`).

On lists, the pairs ordered lexicographically are the naturals `keyUU` (`lexLe_key`): `SmallP`'s lists of any key
(`SmallP.Lists`, `SmallP.Model`) serve.

- `Base`: the direction flag clear, the runtime now at `σc`, the slice's `pre` as it was.
- `P26`, `P34`: after the first `sort8_stable`, the scratch's first `8` sorted `cur`'s first; after the second, the
  scratch's `[h, h + 8)` too.
- `PS2`: below `8` elements, `cur` in place.
- `Pres p0`: the halves presorted, the scratch's first `p0` of each half a sorted permutation of its first `p0`.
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

/-- The scratch: `824` bytes below the entry's RSP. -/
def sp (m0 : MachineData) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 824

/-- Element `i` of an array of pairs at `a`. -/
abbrev el (a : BitVec 64) (i : Nat) : BitVec 64 := a + BitVec.ofNat 64 (16 * i)

/-- The pairs `L` at `a`. -/
abbrev EAt (d : MachineData) (a : BitVec 64) (L : List T) : Prop := ElemsAt PairAt 16 d.dmem a L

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

/-- The right half's, the left half sorted. -/
def PRp (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base rt S σ xs m0 σc pre cur d ∧ Gs m0 pre cur g ∧ 2 ≤ cur.length ∧ EAt d (vC m0 pre) cur ∧
    ∃ p0 L R, Pres m0 cur g d p0 L R ∧ L.Perm (srcL cur) ∧ L.Pairwise LexLe ∧ EAt d (sp m0) L

end

end

end ProverAsm.Bus.X64.Sort.QsK.SsUU
