module

public import ProverAsm.Bus.X64.Products.RL.B.Win

/-!
# `RL`'s scalar message (part b): the `coarsen`s' loops' facts

Each inlined `coarsen` reads the runs of a source `Vec` (`Src`: the tree's runs for the first, the
first's for the second) from its pointer `P` to its end `E = P + 16 L` (ghost 1114, `EF`): the first
loop's run (1113) at `P + 16 i` with `16 (L - i)` bytes left (1112, `H1`), the next run (1118) and
the second loop's run (1119) at `P + 16 i` (`Pos`). `LI t i` is what tree `t`'s cut at directive `i`
holds of them. A run the loops read lies in the source's block (`run_win`).
-/

namespace ProverAsm.Bus.X64.Products.RL.B

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Commit.X64

@[expose] public section

/-- The ghost `j` at the source's `i`-th run. -/
def At16 (s : Src) (g : Nat → BitVec 64) (j i : Nat) : Prop := g j = g s.pp + BitVec.ofNat 64 (16 * i)

/-- The end (1114) past the source's last run; the runs' bytes below `2^63`. -/
def EF (s : Src) (g : Nat → BitVec 64) : Prop := At16 s g 1114 (g s.lp).toNat ∧ 16 * (g s.lp).toNat < 2 ^ 63

/-- The ghost `j` at one of the source's runs or its end. -/
def Pos (s : Src) (g : Nat → BitVec 64) (j : Nat) : Prop := ∃ i ≤ (g s.lp).toNat, At16 s g j i

/-- The first loop's head: the run (1113) at the `i`-th, `16 (L - i)` bytes left (1112). -/
def H1 (s : Src) (g : Nat → BitVec 64) : Prop :=
  EF s g ∧ ∃ i ≤ (g s.lp).toNat, At16 s g 1113 i ∧ g 1112 = BitVec.ofNat 64 (16 * ((g s.lp).toNat - i))

/-- **The loops' facts at a `coarsen`'s cut `k` past its first loop's head**, its source `s`: at the
first loop's head `H1`, at its body the bytes left not `0`; at the cuts holding the next run (1118) or
the second loop's (1119) where it is; at the second loop's body the run not the end. -/
def LO (s : Src) : Nat → (Nat → BitVec 64) → Prop
  | 0, g => H1 s g
  | 3, g => H1 s g ∧ g 1112 ≠ 0
  | 14, g | 18, g | 20, g | 40, g | 62, g | 63, g | 67, g | 73, g => EF s g ∧ Pos s g 1118
  | 25, g => EF s g ∧ Pos s g 1119
  | 28, g => EF s g ∧ Pos s g 1119 ∧ g 1119 ≠ g 1114
  | _, _ => True

/-- The loops' facts at a `coarsen`'s cut at directive `i`, its first loop's head `b`. -/
def LIg (s : Src) (b i : Nat) (g : Nat → BitVec 64) : Prop := if b ≤ i then LO s (i - b) g else True

/-- The loops' facts at tree `t`'s cut at directive `i`: the first `coarsen`'s (from 6413, over the
tree's runs) or the second's (from 6504, over the first's). -/
def LIc (t i : Nat) (g : Nat → BitVec 64) : Prop :=
  if i < 6504 then LIg (src1 t) 6413 i g else LIg src2 6504 i g

/-- At the push (6486, 6577) the slot (1125) at the `Vec`'s pointer plus `16 ·` its length. -/
def SA (i : Nat) (g : Nat → BitVec 64) : Prop := i = 6486 ∨ i = 6577 → g 1125 = g 1120 + (g 1121 <<< 4)

/-- **The loops' facts at tree `t`'s cut at directive `i`**. -/
def LI (t i : Nat) (g : Nat → BitVec 64) : Prop := LIc t i g ∧ SA i g

/-! ### The arithmetic -/

theorem ofNat_add16 (x : BitVec 64) (i : Nat) :
    x + BitVec.ofNat 64 (16 * i) + 16#64 = x + BitVec.ofNat 64 (16 * (i + 1)) := by
  rw [BitVec.add_assoc, Nat.mul_succ, BitVec.ofNat_add]

/-- `2^64 - 16` plus `16 (m + 1)`: `16 m`. -/
theorem neg16_add (m : Nat) :
    BitVec.ofNat 64 18446744073709551600 + BitVec.ofNat 64 (16 * (m + 1)) = BitVec.ofNat 64 (16 * m) := by
  rw [← BitVec.ofNat_add, Nat.mul_succ, Nat.add_comm (16 * m), ← Nat.add_assoc,
    show (18446744073709551600 + 16 : Nat) = 2 ^ 64 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, Nat.add_mod_left]

/-- `P + 16 i`, not wrapping. -/
theorem toNat_at16 {P : BitVec 64} {i : Nat} (h : P.toNat + 16 * i < 2 ^ 64) :
    (P + BitVec.ofNat 64 (16 * i)).toNat = P.toNat + 16 * i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 16 * i < 2 ^ 64 by omega), Nat.mod_eq_of_lt h]

/-- Two runs at one place are one, the source not wrapping. -/
theorem at16_inj {P : BitVec 64} {i j : Nat} (hi : P.toNat + 16 * i < 2 ^ 64) (hj : P.toNat + 16 * j < 2 ^ 64)
    (h : P + BitVec.ofNat 64 (16 * i) = P + BitVec.ofNat 64 (16 * j)) : i = j := by
  have := congrArg BitVec.toNat h
  rw [toNat_at16 hi, toNat_at16 hj] at this
  omega

/-- **A run in the source's block**: the run `i` of the source's `L` within its capacity `c`, its
block `(P, 16 c)` not wrapping, `i < L`: its 16 bytes are the block's. -/
theorem run_win {P : BitVec 64} {c L i : Nat} (hnw : P.toNat + 16 * c ≤ 2 ^ 64) (hL : L ≤ c) (hi : i < L) :
    P.toNat ≤ (P + BitVec.ofNat 64 (16 * i)).toNat ∧
      (P + BitVec.ofNat 64 (16 * i)).toNat + 16 ≤ P.toNat + 16 * c := by
  rw [toNat_at16 (by omega)]
  omega

/-- The `i`-th run before the end: `i < L`. -/
theorem lt_of_ne_end {P : BitVec 64} {L i : Nat} (hi : i ≤ L) (h : P + BitVec.ofNat 64 (16 * i) ≠ P + BitVec.ofNat 64 (16 * L)) : i < L := by
  rcases Nat.lt_or_ge i L with h' | h'
  · exact h'
  · exact absurd (by rw [show i = L by omega]) h

/-- Bytes left not `0`: `i < L`. -/
theorem lt_of_left_ne {L i : Nat} (h : BitVec.ofNat 64 (16 * (L - i)) ≠ 0) : i < L := by
  rcases Nat.lt_or_ge i L with h' | h'
  · exact h'
  · exact absurd (by rw [show L - i = 0 by omega]; rfl) h

/-! ### Along the edges -/

section
variable {s : Src} {g g' : Nat → BitVec 64}

theorem At16.congr {j i : Nat} (h : At16 s g j i) (hj : g' j = g j) (hp : g' s.pp = g s.pp) : At16 s g' j i := by
  unfold At16 at *; rw [hj, hp]; exact h

theorem EF.congr (h : EF s g) (h4 : g' 1114 = g 1114) (hp : g' s.pp = g s.pp) (hl : g' s.lp = g s.lp) : EF s g' := by
  unfold EF at *; rw [hl]; exact ⟨h.1.congr h4 hp, h.2⟩

theorem Pos.congr {j : Nat} (h : Pos s g j) (hj : g' j = g j) (hp : g' s.pp = g s.pp) (hl : g' s.lp = g s.lp) :
    Pos s g' j := by
  obtain ⟨i, hi, h⟩ := h
  exact ⟨i, by rw [hl]; exact hi, h.congr hj hp⟩

/-- `Pos` of a ghost the edge sets to another's value. -/
theorem Pos.copy {j j' : Nat} (h : Pos s g j) (hj : g' j' = g j) (hp : g' s.pp = g s.pp) (hl : g' s.lp = g s.lp) :
    Pos s g' j' := by
  obtain ⟨i, hi, h⟩ := h
  exact ⟨i, by rw [hl]; exact hi, by unfold At16 at *; rw [hj, hp]; exact h⟩

/-- `Pos` of a ghost the edge sets to a run before the end plus `16`: the next. -/
theorem Pos.next {j j' : Nat} {i : Nat} (hiL : i < (g s.lp).toNat) (h : At16 s g j i)
    (hj : g' j' = g j + 16#64) (hp : g' s.pp = g s.pp) (hl : g' s.lp = g s.lp) : Pos s g' j' :=
  ⟨i + 1, by rw [hl]; omega, by unfold At16 at *; rw [hj, h, hp, ofNat_add16]⟩

theorem H1.congr (h : H1 s g) (h2 : g' 1112 = g 1112) (h3 : g' 1113 = g 1113) (h4 : g' 1114 = g 1114)
    (hp : g' s.pp = g s.pp) (hl : g' s.lp = g s.lp) : H1 s g' := by
  obtain ⟨he, i, hi, h13, h12⟩ := h
  exact ⟨he.congr h4 hp hl, i, by rw [hl]; exact hi, h13.congr h3 hp, by rw [h2, hl]; exact h12⟩

/-- The first loop's next run (`b1 → h1`): 16 bytes on, 16 fewer left. -/
theorem H1.next (h : H1 s g) (hne : g 1112 ≠ 0) (h2 : g' 1112 = BitVec.ofNat 64 18446744073709551600 + g 1112)
    (h3 : g' 1113 = g 1113 + 16#64) (h4 : g' 1114 = g 1114) (hp : g' s.pp = g s.pp) (hl : g' s.lp = g s.lp) :
    H1 s g' := by
  obtain ⟨he, i, hi, h13, h12⟩ := h
  have hiL : i < (g s.lp).toNat := lt_of_left_ne (h12 ▸ hne)
  refine ⟨he.congr h4 hp hl, i + 1, by rw [hl]; omega, ?_, ?_⟩
  · unfold At16 at *; rw [h3, h13, hp, ofNat_add16]
  · rw [h2, h12, hl, show (g s.lp).toNat - i = (g s.lp).toNat - (i + 1) + 1 by omega, neg16_add]

/-- The first loop's run read (`b1 → mc`): the next (1118) 16 bytes on. -/
theorem H1.nx (h : H1 s g) (hne : g 1112 ≠ 0) (h8 : g' 1118 = g 1113 + 16#64) (h4 : g' 1114 = g 1114)
    (hp : g' s.pp = g s.pp) (hl : g' s.lp = g s.lp) : EF s g' ∧ Pos s g' 1118 := by
  obtain ⟨he, i, hi, h13, h12⟩ := h
  exact ⟨he.congr h4 hp hl, Pos.next (lt_of_left_ne (h12 ▸ hne)) h13 h8 hp hl⟩

end

end

end ProverAsm.Bus.X64.Products.RL.B
