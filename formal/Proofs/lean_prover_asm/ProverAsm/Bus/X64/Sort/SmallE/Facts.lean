module

public import ProverAsm.Bus.X64.Sort.SmallE.Walks
public import ProverAsm.Bus.X64.Sort.SmallP.Lists
public import ProverAsm.Bus.X64.Sort.Kit
public import ProverAsm.Bus.X64.Sort.UsizeE
public import ProverAsm.Contract.Sort.Unstable

/-!
# `small_sort_general<(usize, F192)>`: the facts its cuts carry

Over the slice `v` (RDI at the entry) of the `n ≤ 32` elements `xs`, `h = n / 2` (`hl`). Below the frame's `48` bytes,
the locals `lc` (RSP, `64` bytes) and the scratch `sp` (`1544` bytes) are the stack below the frame (`Out`). Element
`i` of an array at `a` is at `el a i`. The lists are `SmallP.Lists`' over the key `(·.1)` (`ueKey`).

- `Base`: the direction flag clear, the runtime's invariant.
- The presort (`PS8`, `PQ1`, `PQ2`, `PS2`): the slice holds `xs`; `sort4_stable` of `v[o..o + 4)` picks its elements'
  indices (`s4`).
- The insertions (`Head`, `Hole`): a half from offset `o` of the elements `src` (`srcL`, `srcR`): the scratch's first
  `i` of the half are `L.take i` (`Ins`), or the step's `holeAt`, `tmp = L[i]` in the ghosts `37` to `40` (`TmpIs`);
  the left half with the right half's presorted `p0` (`LeftX`), the right half with the left half sorted (`RightX`).
- The merge (`PMg`, `POd`): the scratch holds the sorted halves `W`; after `k` steps from each end the slice's first and
  last `k` are the merge's (`out W h`), the fronts and backs at `mT W h`'s merges of the halves' tags.
-/

namespace ProverAsm.Bus.X64.Sort.SmallE

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort ProverAsm.Bus.X64.Sort.IpnKey ProverAsm.Bus.X64.Sort.SmallP

set_option Elab.async false

@[expose] public section

/-- The precondition: `0` to `32` elements. -/
abbrev Pre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (xs : List TE) (m0 : MachineData) : Prop :=
  SortPre rt S σ UsizeEAt 32 0 xs m0 ∧ xs.length ≤ 32

/-- A cut of the function: the frame 48 bytes, the outer memory the stack below it, the heap part the slice. -/
abbrev AtP [Host] (k S : Nat) (xs : List TE) (m0 : MachineData) (c : Cut2)
    (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k m0 48 (Out S 48 m0) (Hs m0 32 xs.length) c P g st

/-- The locals: RSP, 1608 bytes below the frame. -/
def lc (m0 : MachineData) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 1656

/-- The scratch: 64 bytes past the locals. -/
def sp (m0 : MachineData) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 1592

/-- Element `i` of an array at `a`. -/
abbrev el (a : BitVec 64) (i : Nat) : BitVec 64 := a + BitVec.ofNat 64 (32 * i)

/-- The elements `L` at `a`. -/
abbrev EAt (d : MachineData) (a : BitVec 64) (L : List TE) : Prop := ElemsAt UsizeEAt 32 d.dmem a L

/-- `is_less` on `xs`' indices, by the `usize`. -/
scoped notation "ltE" => ltI ueKey.key

/-- `sort4_stable` of `xs[o..o + 4)`, by the `usize`. -/
scoped notation "grpE" => grp ueKey.key

/-- An insertion's step, by the `usize`. -/
scoped notation "InsE" => Ins ueKey.key

/-- The order. -/
abbrev LeE (x y : TE) : Prop := x.1 ≤ y.1

/-- `tmp`'s words, the ghosts `37` to `40`, are the element `x`: any 32 bytes they give hold `x`. -/
def TmpIs (g : Nat → BitVec 64) (x : TE) : Prop :=
  ∀ (d : DataMem) (a : BitVec 64), (∀ j < 32, d.get? (a + BitVec.ofNat 64 j) = some (byteOf (g (37 + j / 8)) (j % 8))) →
    UsizeEAt d a x

section
variable [Kraken.Labels] (rt : Runtime) (σ : RtState) (xs : List TE) (m0 : MachineData)

/-- What every cut keeps: the direction flag clear, the runtime's invariant. -/
def Base (d : MachineData) : Prop := d.df = false ∧ rt.Inv σ d.dmem

/-! ## The presort -/

/-- From `8` elements, before the presort. -/
def PS8 (_ : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base rt σ d ∧ EAt d (reg m0 .rdi) xs ∧ 8 ≤ xs.length

/-- Below `8` elements, before the copies. -/
def PS2 (_ : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base rt σ d ∧ EAt d (reg m0 .rdi) xs ∧ 2 ≤ xs.length ∧ xs.length < 8

/-- The first group's choices (ghosts 22 to 25). -/
def PQ1 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PS8 rt σ xs m0 g d ∧ let s := s4 (ltE xs) 0
    g 22 = el (reg m0 .rdi) s.1 ∧ g 23 = el (reg m0 .rdi) s.2.1 ∧ g 24 = el (reg m0 .rdi) s.2.2.1 ∧
      g 25 = el (reg m0 .rdi) s.2.2.2

/-- The first group's three below its maximum in the scratch, its maximum (ghost 28); the second group's choices
(29, 27, 26, 30). -/
def PQ2 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PS8 rt σ xs m0 g d ∧ EAt d (sp m0) ((grpE xs 0).take 3) ∧ g 28 = el (reg m0 .rdi) (s4 (ltE xs) 0).2.2.2 ∧
    let s := s4 (ltE xs) (hl xs)
    g 29 = el (reg m0 .rdi) s.1 ∧ g 27 = el (reg m0 .rdi) s.2.1 ∧ g 26 = el (reg m0 .rdi) s.2.2.1 ∧
      g 30 = el (reg m0 .rdi) s.2.2.2

/-! ## The insertions -/

/-- The head of a half's step `i`, the half from offset `o` of the elements `src`: `v[o + i]` (ghost 34), the
scratch's `[o + i - 1]` (35), `i` (32), `32 i` (33). -/
def Head (o : Nat) (src : List TE) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i L, 1 ≤ i ∧ i < src.length ∧ InsE src L i ∧ EAt d (el (sp m0) o) (L.take i) ∧
    g 32 = BitVec.ofNat 64 i ∧ g 33 = BitVec.ofNat 64 (32 * i) ∧ g 34 = el (reg m0 .rdi) (o + i) ∧
    g 35 = el (sp m0) (o + i - 1)

/-- The inner loop of a half's step `i`, the hole at `p - 1`: `L[p - 1 .. i)` one place right, each above
`tmp = L[i]` (its words the ghosts 37 to 40); the scratch's `[o + p - 2]` (35; `[o]` at `p = 1`). -/
def Hole (o : Nat) (src : List TE) (g : Nat → BitVec 64) (d : MachineData) (p : Nat) : Prop :=
  ∃ i L, 1 ≤ i ∧ i < src.length ∧ InsE src L i ∧ 1 ≤ p ∧ p ≤ i ∧
    EAt d (el (sp m0) o) ((holeAt L (p - 1) i (L.getD (p - 1) default)).take (i + 1)) ∧
    g 32 = BitVec.ofNat 64 i ∧ g 33 = BitVec.ofNat 64 (32 * i) ∧
    g 37 = BitVec.ofNat 64 (L.getD i default).1 ∧ TmpIs g (L.getD i default) ∧ g 35 = el (sp m0) (o + (p - 2)) ∧
    (p ≠ 1 → g 36 = BitVec.ofNat 64 (32 * p)) ∧
    ∀ r, p - 1 ≤ r → r < i → (L.getD i default).1 < (L.getD r default).1

/-- The left half's: the right half's presorted `p0` (ghost 31), `p0 ≤ i`. -/
def LeftX (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ p0 R, P0 xs p0 ∧ p0 ≤ (g 32).toNat ∧ g 31 = BitVec.ofNat 64 p0 ∧ InsE (srcR xs) R p0 ∧
    EAt d (el (sp m0) (hl xs)) (R.take p0)

/-- The right half's: the left half sorted; `v + 32 h` (ghost 41), the scratch's `[h]` (42). -/
def RightX (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ SL, SL.Perm (srcL xs) ∧ SL.Pairwise LeE ∧ EAt d (sp m0) SL ∧ g 41 = el (reg m0 .rdi) (hl xs) ∧
    g 42 = el (sp m0) (hl xs)

def PLa (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base rt σ d ∧ EAt d (reg m0 .rdi) xs ∧ Head m0 0 (srcL xs) g d ∧ LeftX xs m0 g d

def PLb (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base rt σ d ∧ EAt d (reg m0 .rdi) xs ∧ (∃ p, 2 ≤ p ∧ Hole m0 0 (srcL xs) g d p) ∧ LeftX xs m0 g d

def PLz (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base rt σ d ∧ EAt d (reg m0 .rdi) xs ∧ Hole m0 0 (srcL xs) g d 1 ∧ LeftX xs m0 g d

def PRa (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base rt σ d ∧ EAt d (reg m0 .rdi) xs ∧ Head m0 (hl xs) (srcR xs) g d ∧ RightX xs m0 g d

def PRb (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base rt σ d ∧ EAt d (reg m0 .rdi) xs ∧ (∃ p, 2 ≤ p ∧ Hole m0 (hl xs) (srcR xs) g d p) ∧ RightX xs m0 g d

def PRz (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base rt σ d ∧ EAt d (reg m0 .rdi) xs ∧ Hole m0 (hl xs) (srcR xs) g d 1 ∧ RightX xs m0 g d

/-! ## The merge -/

/-- The halves sorted in the scratch, `W`. -/
def Halves (d : MachineData) (W : List TE) : Prop :=
  W.length = xs.length ∧ (W.take (hl xs)).Perm (srcL xs) ∧ (W.take (hl xs)).Pairwise LeE ∧
    (W.drop (hl xs)).Perm (srcR xs) ∧ (W.drop (hl xs)).Pairwise LeE ∧ EAt d (sp m0) W

/-- After `k` steps from each end: the fronts at `a` of the left half and `b` of the right, the backs at `p` and `q`
(their counts left); the slice `V`, its first and last `k` the merge's. -/
def Ends (W : List TE) (k a b p q : Nat) (V : List TE) (d : MachineData) : Prop :=
  a ≤ hl xs ∧ p ≤ hl xs ∧ b ≤ xs.length - hl xs ∧ q ≤ xs.length - hl xs ∧
    (mT ueKey.key W (hl xs)).drop k =
      ((lT (hl xs)).drop a).merge ((rT (hl xs) xs.length).drop b) (tle ueKey.key W) ∧
    (mT ueKey.key W (hl xs)).take (xs.length - k) =
      ((lT (hl xs)).take p).merge ((rT (hl xs) xs.length).take q) (tle ueKey.key W) ∧
    V.length = xs.length ∧ V.take k = (out ueKey.key W (hl xs)).take k ∧
    V.drop (xs.length - k) = (out ueKey.key W (hl xs)).drop (xs.length - k) ∧ EAt d (reg m0 .rdi) V

/-- The merge's loop after `k < h` steps: the fronts (ghosts 43, 44), the backs (45, 46; each the element before its
run's rest), the output's front and back (47, 48), the steps left (49). -/
def PMg (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base rt σ d ∧ ∃ W k a b p q V, Halves xs m0 d W ∧ k < hl xs ∧ Ends xs m0 W k a b p q V d ∧
    g 43 = el (sp m0) a ∧ g 44 = el (sp m0) (hl xs + b) ∧ g 45 + BitVec.ofNat 64 32 = el (sp m0) p ∧
    g 46 + BitVec.ofNat 64 32 = el (sp m0) (hl xs + q) ∧ g 47 = el (reg m0 .rdi) k ∧
    g 48 = el (reg m0 .rdi) (xs.length - 1 - k) ∧ g 49 = BitVec.ofNat 64 (hl xs - k)

/-- After the loop, `h` steps from each end: the fronts (ghosts 50, 51), the backs (52, 53), the output's front (54). -/
def POd (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base rt σ d ∧ 1 ≤ hl xs ∧ ∃ W a b p q V, Halves xs m0 d W ∧ Ends xs m0 W (hl xs) a b p q V d ∧
    g 50 = el (sp m0) a ∧ g 51 = el (sp m0) (hl xs + b) ∧ g 52 + BitVec.ofNat 64 32 = el (sp m0) p ∧
    g 53 + BitVec.ofNat 64 32 = el (sp m0) (hl xs + q) ∧ g 54 = el (reg m0 .rdi) (hl xs)

end

end

end ProverAsm.Bus.X64.Sort.SmallE
