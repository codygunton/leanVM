module

public import ProverAsm.Model.KeccakGkr.Witness.Equiv

/-!
# `block_lanes_into`'s padding block, as the machine computes it

`block_lanes_into(depth, &[], None)` runs the zero state through rounds `1 .. 24 - depth` and commits
lane `l` of the state after `depth · mm` rounds, for each segment `mm < 24 / depth`, into slot
`25 · mm + l` of its buffer. The machine sees the state word by word (`states`), and the `lanes`
closure writes each run of 64 words as the bit transpose of 64 state words. Here:

- `sliceIn_empty`: no inputs slice to the zero state;
- `blockLanesInto_col_eq`: word `p` of the padding block's lanes is `commitRows` of the segment,
  lane, word and instance `p` names;
- `commitRows_of_bits`: a word whose bit `c` is bit `z` of the state word `8·(64·l + c) + w` is
  `commitRows`' word.
-/

namespace ProverAsm.Witness.X64.BlockLanes

open ProverAsm.Model.KeccakGkr.Witness

@[expose] public section

/-- A property every step of a fold keeps holds of the fold. -/
theorem foldl_inv {α β : Type} (P : α → Prop) (f : α → β → α) (hs : ∀ a b, P a → P (f a b)) :
    ∀ (l : List β) (a : α), P a → P (l.foldl f a)
  | [], _, h => h
  | b :: l, a, h => foldl_inv P f hs l (f a b) (hs a b h)

/-- The transpose of 64 zero rows is zero. -/
theorem transpose64_zero (z : Nat) : transpose64 (fun _ ↦ 0) z = 0 :=
  UInt64.eq_of_bits fun r hr ↦ by
    rw [bit_transpose64 _ _ hr]
    rfl

/-- **No inputs slice to the zero state.** -/
theorem sliceIn_empty (k : Nat) : sliceIn #[] k = 0 := by
  have hrows : ∀ (w lane z : Nat),
      transpose64 (fun i ↦ inputLane #[] (64 * w + i) lane) z = 0 := fun w lane z ↦ by
    have : (fun i ↦ inputLane #[] (64 * w + i) lane) = fun _ ↦ (0 : UInt64) := by
      funext i
      simp [inputLane]
    rw [this, transpose64_zero]
  let P : Buf → Prop := fun st ↦ ∀ k, st k = 0
  have hupd : ∀ (st : Buf) (i : Nat) (x : UInt64), P st → x = 0 → P (upd st i x) :=
    fun st i x h hx k ↦ by
      unfold upd
      split
      · exact hx
      · exact h k
  have h : P (sliceIn #[]) := by
    unfold sliceIn
    refine foldl_inv P _ (fun st lane hst ↦ ?_) _ _ fun _ ↦ rfl
    refine foldl_inv P _ (fun st w hst ↦ ?_) _ _ hst
    exact foldl_inv P _ (fun st z hst ↦ hupd _ _ _ hst (hrows w lane z)) _ _ hst
  exact h k

/-- **The padding block's state before its rounds** is zero. -/
theorem states_empty_zero (k : Nat) : (states #[] 0).1 k = 0 := sliceIn_empty k

/-- **A word of the padding block's lanes**: word `p` below `blockLanesWords`' count is the commit
of segment `p / 12800`, lane `p / 512 mod 25`, word `p mod 512 / 64`, instance `p mod 64`. -/
theorem blockLanesInto_col_eq {depth p : Nat} (hd : 0 < depth) (hdv : depth ∣ 24)
    (hp : p < 25 * (24 / depth) * 512) (m : Mem) :
    (blockLanesInto depth #[] none m).col p =
      commitRows depth #[] (p / 512 / 25) (p / 512 % 25) (p % 512 / 64) (p % 64) := by
  obtain ⟨c, hc⟩ := hdv
  have hq : 24 / depth = c := by rw [hc, Nat.mul_div_cancel_left _ hd]
  rw [hq] at hp
  have hs : p / 512 / 25 < c := by
    rw [Nat.div_div_eq_div_mul]
    exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)
  have hlast : lastRound depth none = 24 - depth := rfl
  have hr : depth * (p / 512 / 25) + depth ≤ 24 := by
    have := Nat.mul_le_mul_left depth (show p / 512 / 25 + 1 ≤ c by omega)
    rw [Nat.mul_add, Nat.mul_one, ← hc] at this
    exact this
  have hmod : depth * (p / 512 / 25) % depth = 0 := Nat.mul_mod_right _ _
  have hdiv : depth * (p / 512 / 25) / depth = p / 512 / 25 := Nat.mul_div_cancel_left _ hd
  generalize depth * (p / 512 / 25) = R at hr hmod hdiv
  refine ((blockLanesInto_mwrites (depth := depth) (inputs := #[]) (slot := none)
    (fun _ h ↦ by cases h)) m p).1.1 ⟨R, by rw [hlast]; omega, ⟨hmod, by omega⟩, p / 512 % 25,
      Nat.mod_lt _ (by decide), p % 512 / 64, by omega, p % 64, Nat.mod_lt _ (by decide), ?_⟩
  rw [hdiv]
  omega

/-- **A committed word from its bits**: the word whose bit `c` is bit `z` of the state word
`8·(64·l + c) + w` after `depth · mm` rounds is `commitRows`' word `z`. -/
theorem commitRows_of_bits {depth mm l w z : Nat} {v : BitVec 64}
    (hbits : ∀ c < 64, v.getLsbD c =
      ((states #[] (depth * mm)).1 (8 * (64 * l + c) + w)).toBitVec.getLsbD z) :
    v = (commitRows depth #[] mm l w z).toBitVec :=
  BitVec.eq_of_getLsbD_eq fun c hc ↦ by
    rw [hbits c hc, commitRows, bit_transpose64 _ _ hc]

end

end ProverAsm.Witness.X64.BlockLanes
