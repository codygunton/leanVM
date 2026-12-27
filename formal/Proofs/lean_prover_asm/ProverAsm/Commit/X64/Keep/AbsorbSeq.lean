module

public import ProverAsm.Commit.X64.Absorb.AComplete
public import ProverAsm.Contract.Commit.MerklePre
import ProverAsm.Heavy

/-!
# Where `absorb`'s whole-call contract does not hold: the clause and why

`AbsorbPre` is `AbsorbPreW`, which a call of `commit_keeping`'s sink has while other claims are in the middle of their
blocks, and one clause more: `FlagsAt`, whose last part is the model's `Stage` (`absorbPre_iff`). `Stage` says that the
counter of each unit is the count of the blocks whose flags are set there, times the nodes that a block brings
(`flagsAt_counts`).

`absorb` sets its block's flag first (`xchgb`) and adds to the counter much later (`lock xadd`), after it hashed the
block. Between the two, the clause is false for each call that another thread starts: `not_absorbPre_claimed`. The
theorem says it for each builder and each set of done blocks. So no choice of the model's state repairs it, and
`absorb_spec_stack` does not apply to the calls of a dispatch with two claims at work.

A tree of one block has no counter to add to. There no second call exists.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder
open ProverAsm.Commit.X64.Absorb (AbsorbPreW)
open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-- **`absorb`'s precondition is the weak one and the flags' `Stage`.** -/
theorem absorbPre_iff [Kraken.Labels] {rt : Runtime} {S lanes : Nat} {σ : RtState} {st : Builder} {np up : BitVec 64}
    {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {first : Nat} {xs : List K}
    {m : MachineData} :
    AbsorbPre rt S lanes σ st np up ups fp done first xs m ↔
      AbsorbPreW rt S lanes σ st np up ups fp done first xs m ∧ FlagsAt m.dmem st fp done :=
  ⟨fun h ↦ ⟨Absorb.AbsorbPre.weak h, h.2.2.2.2.2.1⟩, fun ⟨⟨h1, h2, h3, h4, h5, _, h7⟩, hF⟩ ↦
    ⟨h1, h2, h3, h4, h5, hF, h7⟩⟩

/-- **The counters of the flags' `Stage`**: `n` flags, two at least, over a tree of `2^h` leaves. There are a level `j`
of the tree, a count `r` of blocks to a unit and a count `v` of nodes of a block, all positive, that depend on the
tree's shape alone. The counter of each unit `u` is `v` times the done blocks among its `r`. -/
theorem flagsAt_counts {d : DataMem} {st : Builder} {f : BitVec 64} {n : Nat} {done : Nat → Bool}
    (hF : FlagsAt d st (some (f, n)) done) {h : Nat} (hN : st.numLeaves = 2 ^ h) (hl0 : 0 < st.lanes)
    (hl : st.lanes ≤ 512) (hn : 1 < n) :
    ∃ b, n * 2 ^ b = st.numLeaves ∧
      let v := arrive st.lanes (2 ^ (b - st.cut))
      let r := unitAt st.numLeaves st.lanes st.cut (2 ^ (b - st.cut)) / v
      let j := st.cut + climbHeight st.lanes (2 ^ (b - st.cut))
      0 < v ∧ 0 < r ∧ j ≤ h ∧ r * v = min unitNodes (st.numLeaves >>> j) ∧
        (∀ g < n, g / r < Contract.Commit.Merkle.unitCount st j) ∧
        ∀ u, st.units j u = v * Builder.unitCount r done u := by
  obtain ⟨-, b, hnb, hcb, -, -, hS⟩ := hF
  have hbh : b < h := by
    refine Nat.lt_of_not_le fun hle ↦ ?_
    have h1 : 2 ^ h ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hle
    have h2 : 2 * 2 ^ b ≤ n * 2 ^ b := Nat.mul_le_mul_right _ hn
    have h3 := Nat.two_pow_pos b
    omega
  have hn2 : n = 2 ^ (h - b) := by
    rw [← Nat.pow_div (Nat.le_of_lt hbh) (by decide), ← hN, ← hnb, Nat.mul_div_cancel _ (Nat.two_pow_pos b)]
  have hne : 2 ^ (b - st.cut) ≠ st.numLeaves >>> st.cut := by
    rw [shiftRight_two_pow hN (by omega)]
    exact Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  rw [Stage, ite_eq_right hne] at hS
  obtain ⟨m, hHk, -, -, hmle, ham, harr, hunit', hunit⟩ :=
    unit_shape (level := st.cut) (k := b - st.cut) hN hl0 hl (by omega)
  refine ⟨b, hnb, ?_⟩
  dsimp only
  generalize climbHeight st.lanes (2 ^ (b - st.cut)) = H at hHk hmle ham harr hunit' hS ⊢
  have hr : 2 ^ m / 2 ^ (b - st.cut - H) = 2 ^ (m - (b - st.cut - H)) := Nat.pow_div ham (by decide)
  have hj : st.cut + H ≤ h := by omega
  rw [harr, hunit, hr] at hS ⊢
  refine ⟨Nat.two_pow_pos _, Nat.two_pow_pos _, hj, ?_, fun g hg ↦ ?_, hS.2.1⟩
  · rw [hunit', ← Nat.pow_add]; congr 1; omega
  · -- a block's unit is one of the level's
    rw [hn2] at hg
    have e : st.width (st.cut + H) = 2 ^ (h - (st.cut + H)) := by
      rw [Builder.width]; exact shiftRight_two_pow hN hj
    have e2 : min unitNodes (2 ^ (h - (st.cut + H))) = 2 ^ m := by rw [← shiftRight_two_pow hN hj]; exact hunit'
    have e3 : 2 ^ (h - b) = 2 ^ (h - (st.cut + H) - m) * 2 ^ (m - (b - st.cut - H)) := by
      rw [← Nat.pow_add]; congr 1; omega
    have h4 : g / 2 ^ (m - (b - st.cut - H)) < 2 ^ (h - (st.cut + H) - m) :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← e3]; exact hg)
    refine Nat.lt_of_lt_of_le h4 ?_
    unfold Contract.Commit.Merkle.unitCount
    rw [e, Nat.le_div_iff_mul_le (by decide)]
    have h5 : 2 ^ (h - (st.cut + H) - m) * 2 ^ m = 2 ^ (h - (st.cut + H)) := by
      rw [← Nat.pow_add]; congr 1; omega
    have h6 : 0 < 2 ^ (h - (st.cut + H) - m) := Nat.two_pow_pos _
    have hu0 : unitNodes = 1024 := rfl
    rcases Nat.le_total (2 ^ (h - (st.cut + H))) 1024 with h7 | h7
    · rw [hu0, Nat.min_eq_right h7] at e2
      have h8 : 2 ^ (h - (st.cut + H) - m) = 1 := by
        have h9 := Nat.two_pow_pos m
        rw [← e2] at h5 h9
        exact Nat.eq_of_mul_eq_mul_right h9 (by omega)
      have h9 := Nat.two_pow_pos (h - (st.cut + H))
      rw [h8, hu0]; omega
    · rw [hu0, Nat.min_eq_left h7] at e2
      rw [← e2] at h5
      rw [hu0]; omega

/-- A word that two memories hold in the same bytes is one number. -/
theorem usizeAt_same {d d' : DataMem} {a : BitVec 64} {x y : Nat} (hx : UsizeAt d a x) (hy : UsizeAt d' a y)
    (h : ∀ i < 8, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : y = x :=
  (wordOf_of_usizeAt hy).symm.trans ((wordOf_congr h).trans (wordOf_of_usizeAt hx))

/-- No block from the flags' count on is done. -/
theorem flagsAt_out {d : DataMem} {st : Builder} {f : BitVec 64} {n : Nat} {done : Nat → Bool}
    (hF : FlagsAt d st (some (f, n)) done) (i : Nat) (hi : n ≤ i) : done i = false := by
  obtain ⟨-, b, -, -, -, h, -⟩ := hF
  exact h i hi

/-- A flag's byte says if its block is done. -/
theorem flagsAt_byte {d : DataMem} {st : Builder} {f : BitVec 64} {n : Nat} {done : Nat → Bool}
    (hF : FlagsAt d st (some (f, n)) done) {i : Nat} (hi : i < n) {c : Bool}
    (h : d.get? (off f i) = some (if c then 1 else 0)) : c = done i := by
  obtain ⟨-, b, -, -, h1, -⟩ := hF
  have h2 := (h1 i hi).symm.trans h
  cases c <;> cases hd : done i <;> simp_all

/-- **Right after one claim's `xchgb`, no call has `absorb`'s precondition.** `absorb`'s precondition holds in `m` for a
tree of two blocks or more, its flags allocated, the block `g` not done. The memory of `m'` has the block's flag set. It
has the builder at the same address with the same buffers, and its header, counters and boxes as in `m`. Then
`AbsorbPre` holds of `m'` for no builder `st'`, no done blocks `done'`, no rows and no runtime state. -/
theorem not_absorbPre_claimed [Kraken.Labels] {rt rt' : Runtime} {S S' lanes : Nat} {σ σ' : RtState}
    {st st' : Builder} {np up : BitVec 64} {ups : List (BitVec 64)} {f : BitVec 64} {n : Nat} {done done' : Nat → Bool}
    {first first' : Nat} {xs xs' : List K} {m m' : MachineData} (hl0 : 0 < lanes) (hl : lanes ≤ 512) (hn : 1 < n)
    (h : AbsorbPre rt S lanes σ st np up ups (some (f, n)) done first xs m) {g : Nat} (hg : g < n)
    (hd : done g = false) (hp : reg m' .rdi = reg m .rdi)
    (hset : ∀ i < n, m'.dmem.get? (off f i) = some (if done i || i == g then 1 else 0))
    (hsame : ∀ q, InRange (reg m .rdi) builderBytes q ∨
      InRegions (builderRegions (reg m .rdi) np up ups none st).tail q →
      m'.dmem.get? q = m.dmem.get? q) :
    ¬ AbsorbPre rt' S' lanes σ' st' np up ups (some (f, n)) done' first' xs' m' := by
  rw [absorbPre_iff]
  rintro ⟨h', hF'⟩
  obtain ⟨hW, hF⟩ := absorbPre_iff.mp h
  have hB := Absorb.apre_b hW
  have hB' := Absorb.apre_b h'
  rw [hp] at hB'
  obtain ⟨e1, ⟨K, hK, -⟩, -, -, -, -, hN, hc, -, -, -, -, -, -, -, hlen, hcs, -⟩ := hB
  obtain ⟨e1', -, -, -, -, -, hN', hc', -, -, -, -, -, -, -, -, hcs', -⟩ := hB'
  -- the header's words are the same
  have hhdr : ∀ o, o + 8 ≤ builderBytes → ∀ i < 8, m'.dmem.get? (off (reg m .rdi) o + BitVec.ofNat 64 i) =
      m.dmem.get? (off (reg m .rdi) o + BitVec.ofNat 64 i) := fun o ho i hi ↦ by
    refine hsame _ (.inl ?_)
    unfold off
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ProverAsm.Runtime.inRange_add (by omega)
  have eN : st'.numLeaves = st.numLeaves := usizeAt_same hN hN' (hhdr 256 (by decide))
  have ec : st'.cut = st.cut := usizeAt_same hc hc' (hhdr 264 (by decide))
  -- the done blocks are the old ones and `g`
  have hout := flagsAt_out hF
  have hdone : done' = fun i ↦ done i || i == g := funext fun i ↦ by
    by_cases hi : i < n
    · exact (flagsAt_byte hF' hi (hset i hi)).symm
    · have h1 := hout i (Nat.le_of_not_lt hi)
      have h2 : (i == g) = false := beq_false_of_ne (by omega)
      rw [flagsAt_out hF' i (Nat.le_of_not_lt hi), h1, h2]
      rfl
  obtain ⟨b, hb, h1, h2, h3, -, h5, h6⟩ := flagsAt_counts hF hK (by rw [e1]; exact hl0) (by rw [e1]; exact hl) hn
  obtain ⟨b', hb', -, -, -, -, -, h6'⟩ :=
    flagsAt_counts hF' (eN.trans hK) (by rw [e1']; exact hl0) (by rw [e1']; exact hl) hn
  have eb : b' = b := by
    rw [eN, ← hb] at hb'
    exact Nat.pow_right_injective (Nat.le_refl 2) (Nat.eq_of_mul_eq_mul_left (by omega) hb')
  subst eb
  rw [eN, ec, e1', ← e1] at h6'
  generalize arrive st.lanes (2 ^ (b' - st.cut)) = v at h1 h2 h5 h6 h6'
  generalize unitAt st.numLeaves st.lanes st.cut (2 ^ (b' - st.cut)) / v = r at h2 h5 h6 h6'
  generalize st.cut + climbHeight st.lanes (2 ^ (b' - st.cut)) = j at h3 h5 h6 h6'
  -- the counter of the block's unit
  have hj : j < ups.length := by rw [hlen, hK, Nat.log2_two_pow]; omega
  have hu := h5 g hg
  have hu' : g / r < Contract.Commit.Merkle.unitCount st' j := by
    unfold Contract.Commit.Merkle.unitCount Builder.width at hu ⊢
    rw [eN]; exact hu
  have e := usizeAt_same ((hcs j hj).2.2 _ hu) ((hcs' j hj).2.2 _ hu') fun i hi ↦ by
    refine hsame _ (.inr ⟨(ups.getD j 0, 8 * Contract.Commit.Merkle.unitCount st j), ?_, ?_⟩)
    · have hm : (ups.getD j 0, 8 * Contract.Commit.Merkle.unitCount st j) ∈ (List.range ups.length).map
          fun j ↦ (ups.getD j 0, 8 * Contract.Commit.Merkle.unitCount st j) :=
        List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hm))
    · have eu : ups.getD j 0 = ups[j] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
      dsimp only
      rw [eu]
      unfold off
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact ProverAsm.Runtime.inRange_add (by omega)
  rw [h6, h6', hdone, unitCount_or h2 hd, Nat.mul_succ] at e
  omega

end

#guard_axioms absorbPre_iff
#guard_axioms flagsAt_counts
#guard_axioms not_absorbPre_claimed

end ProverAsm.Commit.X64.Keep
