module

public import ProverAsm.Layout.X64.Build.S3.Wins

/-!
# The memory's and the bytecode's windows are unwritten before their fills

`build` writes the columns `0` to `4` last. `Clear w b`: no slot of the window `w` is written in `b`. The windows of
`split_stack` are apart (`carve_apart`),
so `split_stack`'s tail, `place` and the tables' fills leave the five windows clear (`back_clear`), and the memory's
fill the fifth (`mem_clear`).
-/

namespace ProverAsm.Layout.X64.Build.Back

open ProverAsm.Model.Witness.Columns LeanVM.Protocol.Verifier LeanVM.Parameters
open ProverAsm.Layout.X64.Build.S3 ProverAsm.Layout.X64.Build.Jobs.PadTail

@[expose] public section

/-- Slot `p` of `buf` is in the window `w`. -/
def In (w : Win) (buf : Buf) (p : Nat) : Prop := buf = w.buf ∧ w.off ≤ p ∧ p < w.off + w.len

/-- No slot of `w` is written. -/
def Clear (w : Win) (b : Bufs) : Prop := ∀ buf p, In w buf p → b.get buf p = none

/-- Two windows share no slot. -/
def Off (w w' : Win) : Prop := ∀ buf p, In w buf p → ¬ In w' buf p

end

public section

theorem in_empty {buf : Buf} {p : Nat} : ¬ In Win.empty buf p := fun ⟨_, h1, h2⟩ ↦ by
  simp only [Win.empty] at h1 h2
  omega

/-- **The windows of `carve` are pairwise apart** and below the slots placed. -/
theorem carve_apart {n : Nat} : ∀ {l : List (Nat × Placement)} {wins wins' : Array Win} {p p' : Nat}, carve n l wins p =
    some (wins', p') →
    (∀ c buf x, In (wins.getD c Win.empty) buf x → buf = .stack ∧ x < p) →
    (∀ c c', c ≠ c' → Off (wins.getD c Win.empty) (wins.getD c' Win.empty)) →
    (∀ c buf x, In (wins'.getD c Win.empty) buf x → buf = .stack ∧ x < p') ∧
      ∀ c c', c ≠ c' → Off (wins'.getD c Win.empty) (wins'.getD c' Win.empty)
  | [], _, _, _, _, h, h1, h2 => by obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h); exact ⟨h1, h2⟩
  | (i, q) :: l, wins, wins', p, p', h, h1, h2 => by
    unfold carve at h
    split at h
    · by_cases hi : i < wins.size
      · refine carve_apart h (fun c buf x hx ↦ ?_) fun c c' hne buf x hx hx' ↦ ?_
        · rw [getD_set hi] at hx
          split at hx
          · obtain ⟨rfl, -, h4⟩ := hx
            exact ⟨rfl, h4⟩
          · have := h1 c buf x hx
            exact ⟨this.1, Nat.lt_add_right _ this.2⟩
        · rw [getD_set hi] at hx hx'
          split at hx <;> split at hx'
          · omega
          · have h3 := h1 c' buf x hx'
            obtain ⟨-, h4, -⟩ := hx
            exact absurd h3.2 (Nat.not_lt.2 h4)
          · have h3 := h1 c buf x hx
            obtain ⟨-, h4, -⟩ := hx'
            exact absurd h3.2 (Nat.not_lt.2 h4)
          · exact h2 c c' hne buf x hx hx'
      · have : wins.set! i ⟨.stack, p, 2 ^ q.variableCount⟩ = wins := by
          rw [Array.set!_eq_setIfInBounds, Array.setIfInBounds_eq_of_size_le (by omega)]
        rw [this] at h
        exact carve_apart h (fun c buf x hx ↦ ⟨(h1 c buf x hx).1, Nat.lt_add_right _ (h1 c buf x hx).2⟩) h2
    · cases h

/-- **`split_stack`**: its windows are pairwise apart, and clear. -/
theorem split_clear {n steps : Nat} {b : Bufs} {pl : List (Option Placement)} {wins : Array Win}
    (h : splitStack (bufs0 n steps) pl = some (b, wins)) :
    (∀ c c', c ≠ c' → Off (wins.getD c Win.empty) (wins.getD c' Win.empty)) ∧ ∀ c, Clear (wins.getD c Win.empty) b := by
  unfold splitStack at h
  split at h
  · rename_i w p hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    have h0 : ∀ c, (Array.replicate pl.length Win.empty).getD c Win.empty = Win.empty := fun c ↦ by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
      split <;> rfl
    obtain ⟨h1, h2⟩ := carve_apart hc (fun c buf x hx ↦ by rw [h0] at hx; exact absurd hx in_empty) fun c c' _ buf x
        hx ↦ by
      rw [h0] at hx; exact absurd hx in_empty
    refine ⟨h2, fun c buf x hx ↦ ?_⟩
    have h3 := h1 c buf x hx
    cases hg : (zeroTail (bufs0 n steps) p).get buf x with
    | none => rfl
    | some v => exact absurd (zeroTail_bufs0 _ _ _ hg).2.1 (Nat.not_le.2 h3.2)
  · cases h

/-- A write off a clear window. -/
theorem Clear.write {w w' : Win} {b : Bufs} (h : Clear w b) {j : Nat} {v : K} (hj : ¬ In w w'.buf (w'.off + j)) :
    Clear w (b.write w' j v) :=
  fun buf p hp ↦ by
    rw [Bufs.get_write]
    split
    · rename_i hc
      obtain ⟨rfl, rfl, -⟩ := hc
      exact absurd hp hj
    · exact h buf p hp

theorem Clear.writeRun {w w' : Win} {b : Bufs} (h : Clear w b) {n : Nat} {val : Nat → K} (hj : ∀ j < n, ¬ In w w'.buf
    (w'.off + j)) :
    Clear w (b.writeRun w' n val) := fun buf p hp ↦ by
  rw [Bufs.get_writeRun]
  split
  · rename_i hc
    obtain ⟨rfl, h1, h2, -⟩ := hc
    have := hj (p - w'.off) (by omega)
    rw [Nat.add_sub_cancel' h1] at this
    exact absurd hp this
  · exact h buf p hp

theorem Clear.fold {w : Win} {b : Bufs} (h : Clear w b) {n : Nat} {f : (i : Nat) → i < n → Bufs → Bufs}
    (hf : ∀ i hi b, Clear w b → Clear w (f i hi b)) :
    Clear w (Nat.fold n f b) := fold_inv (fun _ b ↦ Clear w b) n f b h fun i hi a ha ↦ hf i hi a ha

/-- **`build`'s windows**, column by column: a slot of column `c`'s is in `q_keccak`'s window, in a word's buffer, or
in
`split_stack`'s window of `c`. -/
theorem wins_in {steps : Nat} {wins : Array Win} (hsz : wins.size = 210) (h5 : 50 * steps ≤ (wins.getD 5 Win.empty).len)
    (k : Nat) (hk : k ≤ nSp steps (wins.getD 5 Win.empty)) (c : Nat) (buf : Buf) (p : Nat)
    (hp : In ((winsK steps (wins.getD 5 Win.empty) (winsV steps wins) k).getD c Win.empty) buf p) :
    In (wins.getD 5 Win.empty) buf p ∨ buf ≠ .stack ∨ c ≠ 5 ∧ In (wins.getD c Win.empty) buf p := by
  induction k with
  | zero =>
    rw [show winsK steps (wins.getD 5 Win.empty) (winsV steps wins) 0 = winsV steps wins by
        unfold winsK; rw [Nat.fold_zero], winsV_getD _ _ hsz] at hp
    split at hp
    · exact absurd hp in_empty
    · split at hp
      · exact .inr (.inl (by rw [hp.1]; exact nofun))
      · split at hp
        · exact .inr (.inl (by rw [hp.1]; exact nofun))
        · exact .inr (.inr ⟨by assumption, hp⟩)
  | succ k ih =>
    rw [winsK_succ] at hp
    by_cases hlt : col3 k < (winsK steps (wins.getD 5 Win.empty) (winsV steps wins) k).size
    · rw [getD_set hlt] at hp
      split at hp
      · left
        obtain ⟨h1, h2, h3⟩ := hp
        have h2 : (wins.getD 5 Win.empty).off + qkeccakSlots * steps + k * steps ≤ p := h2
        have h3 : p < (wins.getD 5 Win.empty).off + qkeccakSlots * steps + k * steps + steps := h3
        have hm : (k + 1) * steps ≤ (wins.getD 5 Win.empty).len - 50 * steps := by
          have h4 := Nat.mul_le_mul_right steps hk
          have h5 : nSp steps (wins.getD 5 Win.empty) * steps ≤ (wins.getD 5 Win.empty).len - qkeccakSlots * steps :=
              Nat.div_mul_le_self _ _
          rw [qkeccakSlots_eq] at h5
          omega
        rw [Nat.add_mul, Nat.one_mul] at hm
        rw [qkeccakSlots_eq] at h2 h3
        exact ⟨h1, by omega, by omega⟩
      · exact ih (by omega) hp
    · rw [Array.set!_eq_setIfInBounds, Array.setIfInBounds_eq_of_size_le (by omega)] at hp
      exact ih (by omega) hp

/-- Columns `0` to `4` keep `split_stack`'s windows. -/
theorem wins_low {steps : Nat} {wins : Array Win} (hsz : wins.size = 210) (qk : Win) (k : Nat) {c : Nat} (hc : c < 5) :
    (winsK steps qk (winsV steps wins) k).getD c Win.empty = wins.getD c Win.empty := by
  induction k with
  | zero =>
    rw [show winsK steps qk (winsV steps wins) 0 = winsV steps wins by unfold winsK; rw [Nat.fold_zero], winsV_getD _ _
        hsz,
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  | succ k ih =>
    rw [winsK_succ]
    by_cases hlt : col3 k < (winsK steps qk (winsV steps wins) k).size
    · rw [getD_set hlt, ite_eq_right (by unfold col3; omega), ih]
    · rw [Array.set!_eq_setIfInBounds, Array.setIfInBounds_eq_of_size_le (by omega), ih]

/-- **The five windows are clear before the memory's fill**, and pairwise apart. -/
theorem back_clear {n steps rows : Nat} {b bP : Bufs} {pl : List (Option Placement)} {wins : Array Win}
    (h : splitStack (bufs0 n steps) pl = some (b, wins)) (hsz : wins.size = 210)
    (h5 : 50 * steps ≤ (wins.getD 5 Win.empty).len)
    {blocks : Array (Vector UInt64 25)}
    (hp : place b ⟨(wins.getD 5 Win.empty).buf, (wins.getD 5 Win.empty).off, qkeccakSlots * steps⟩ blocks rows = some
    bP) (fill : Nat → Nat → Array K) :
    ∀ c < 5, (spareWindows (winsV steps wins) (wins.getD 5 Win.empty) steps).getD c Win.empty = wins.getD c Win.empty ∧
      Clear (wins.getD c Win.empty) (fillTables bP (spareWindows (winsV steps wins) (wins.getD 5 Win.empty) steps) fill)
          := fun c hc ↦ by
  obtain ⟨hap, hcl⟩ := split_clear h
  have hst : ∀ c, (wins.getD c Win.empty).buf = .stack := fun c ↦ (split_win h c).1
  refine ⟨wins_low hsz _ _ hc, ?_⟩
  have hin : ∀ c', 5 ≤ c' → ∀ buf p, In ((spareWindows (winsV steps wins) (wins.getD 5 Win.empty) steps).getD c'
      Win.empty) buf p →
      ¬ In (wins.getD c Win.empty) buf p := fun c' hc' buf p hx hw ↦ by
    rcases wins_in hsz h5 _ (Nat.le_refl _) c' buf p hx with hy | hy | ⟨-, hy⟩
    · exact hap c 5 (by omega) buf p hw hy
    · exact hy (hw.1.trans (hst c))
    · exact hap c c' (by omega) buf p hw hy
  have hP : Clear (wins.getD c Win.empty) bP := by
    unfold place at hp
    dsimp only at hp
    split at hp
    · rename_i hw
      obtain rfl := Option.some.inj hp
      have hw : qkeccakSlots * steps = qkeccakSlots * 2 ^ nStepsLog rows := hw.2
      refine (hcl c).fold fun x hx b hb ↦ ?_
      unfold placeStep
      refine hb.fold fun k hk b hb ↦ hb.write fun hi ↦ ?_
      refine hap c 5 (by omega) _ _ hi ⟨rfl, ?_, ?_⟩
      · show (wins.getD 5 Win.empty).off ≤ (wins.getD 5 Win.empty).off + _
        omega
      · show (wins.getD 5 Win.empty).off + (k * 2 ^ nStepsLog rows + x) < (wins.getD 5 Win.empty).off +
          (wins.getD 5 Win.empty).len
        have h1 : (k + 1) * 2 ^ nStepsLog rows ≤ qkeccakSlots * 2 ^ nStepsLog rows := Nat.mul_le_mul_right _ hk
        rw [Nat.add_mul, Nat.one_mul, ← hw, qkeccakSlots_eq] at h1
        omega
    · cases hp
  unfold fillTables
  refine hP.fold fun t ht b hb ↦ ?_
  unfold fillTable
  refine hb.fold fun i _ b hb ↦ ?_
  unfold fillColumn
  refine hb.writeRun fun j hj ↦ hin _ ?_ _ _ ⟨rfl, Nat.le_add_right _ _, Nat.add_lt_add_left hj _⟩
  have : ∀ t < 6, 5 ≤ globalColumnBases.getD t 0 := by decide
  exact Nat.le_trans (this t ht) (Nat.le_add_right _ _)

/-- **The memory's fill leaves the bytecode's window clear.** -/
theorem mem_clear {wins : Array Win} {b : Bufs} (h : Clear (wins.getD 4 Win.empty) b) {gpow : Array K} {mem : Memory}
    (hap : ∀ c < 4, Off (wins.getD 4 Win.empty) (wins.getD c Win.empty)) (hlen : ∀ c < 4, (wins.getD c Win.empty).len =
    mem.len) (hdvd : block ≤ mem.len → block ∣ mem.len) :
    Clear (wins.getD 4 Win.empty) (if mem.len < block then fillMemorySmall b wins gpow mem else fillMemoryLarge 1 b wins
        gpow mem) := by
  have off : ∀ c < 4, ∀ i < mem.len, ¬ In (wins.getD 4 Win.empty) (wins.getD c Win.empty).buf
      ((wins.getD c Win.empty).off + i) := fun c hc i hi hx ↦
    hap c hc _ _ hx ⟨rfl, Nat.le_add_right _ _, by rw [hlen c hc]; omega⟩
  split
  · unfold fillMemorySmall
    refine h.fold fun i hi b hb ↦ ?_
    unfold writeCell
    exact hb.fold fun c hc b hb ↦ hb.write (off c hc i hi)
  · rename_i hge
    obtain ⟨m, hm⟩ := hdvd (Nat.not_lt.1 hge)
    have hn : mem.len / block = m := by rw [hm, Nat.mul_div_cancel_left _ (by decide)]
    unfold fillMemoryLarge
    dsimp only
    refine h.fold fun k hk b hb ↦ ?_
    unfold fillBlocks
    refine hb.fold fun d hd b hb ↦ ?_
    unfold fillBlock
    dsimp only
    refine hb.fold fun l hl b hb ↦ ?_
    unfold fillLine
    refine hb.fold fun c hc b hb ↦ hb.fold fun j hj b hb ↦ hb.write (off c hc _ ?_)
    rw [hn] at hk hd
    simp only [block, line] at hl hj hm ⊢
    have : (k * 1 + d + 1) * 2 ^ 10 ≤ m * 2 ^ 10 := Nat.mul_le_mul_right _ (by omega)
    omega

end

end ProverAsm.Layout.X64.Build.Back
