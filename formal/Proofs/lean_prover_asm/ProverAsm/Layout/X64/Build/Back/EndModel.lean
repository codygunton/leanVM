module

public import ProverAsm.Layout.X64.Build.Back.Facts

/-!
# `build`'s witness from the buffers at the build's end

- `SameLen`: the fills keep the buffers' lengths. `model_len`: the lengths of the buffers at the end.
- `model_build`: when `build` is a witness, its stack and words are the buffers at the end, each slot written.
-/

namespace ProverAsm.Layout.X64.Build.Back

open ProverAsm.Model.Witness.Columns LeanVM.Protocol.Verifier LeanVM.Parameters
open ProverAsm.Contract.Layout
open ProverAsm.Layout.X64.Build.S3

set_option Elab.async false

@[expose] public section

/-- Buffers of the same lengths. -/
def SameLen (b b' : Bufs) : Prop := (∀ buf, b'.len buf = b.len buf) ∧ b'.words.size = b.words.size ∧
    b'.inputs.size = b.inputs.size

end

public section

theorem SameLen.refl (b : Bufs) : SameLen b b := ⟨fun _ ↦ rfl, rfl, rfl⟩

theorem SameLen.trans {b b' b'' : Bufs} (h : SameLen b b') (h' : SameLen b' b'') : SameLen b b'' :=
  ⟨fun buf ↦ (h'.1 buf).trans (h.1 buf), h'.2.1.trans h.2.1, h'.2.2.trans h.2.2⟩

theorem SameLen.write {b0 b : Bufs} (h : SameLen b0 b) (w : Win) (j : Nat) (v : K) : SameLen b0 (b.write w j v) :=
  h.trans ⟨Bufs.len_write b w j v, Bufs.sizes_write b w j v⟩

theorem SameLen.fold {b0 b : Bufs} (h : SameLen b0 b) {n : Nat} {f : (i : Nat) → i < n → Bufs → Bufs}
    (hf : ∀ i hi b, SameLen b0 b → SameLen b0 (f i hi b)) : SameLen b0 (Nat.fold n f b) :=
  fold_inv (fun _ b ↦ SameLen b0 b) n f b h fun i hi a ha ↦ hf i hi a ha

theorem SameLen.writeRun {b0 b : Bufs} (h : SameLen b0 b) (w : Win) (n : Nat) (val : Nat → K) :
    SameLen b0 (b.writeRun w n val) :=
  h.fold fun j _ _ hb ↦ hb.write w j (val j)

theorem SameLen.fillTables {b0 b : Bufs} (h : SameLen b0 b) (wins : Array Win) (fill : Nat → Nat → Array K) :
    SameLen b0 (fillTables b wins fill) :=
    by
  refine h.fold fun t _ b hb ↦ ?_
  unfold fillTable
  refine hb.fold fun i _ b hb ↦ ?_
  unfold fillColumn
  exact hb.writeRun _ _ _

theorem SameLen.memF {b0 b : Bufs} (h : SameLen b0 b) (a : BuildArgs) (W : Array Win) : SameLen b0 (memF a W b) := by
  unfold Back.memF
  split
  · unfold fillMemorySmall
    refine h.fold fun i _ b hb ↦ ?_
    unfold writeCell
    exact hb.fold fun c _ b hb ↦ hb.write _ _ _
  · unfold fillMemoryLarge
    dsimp only
    refine h.fold fun k _ b hb ↦ ?_
    unfold fillBlocks
    refine hb.fold fun d _ b hb ↦ ?_
    unfold fillBlock
    dsimp only
    refine hb.fold fun l _ b hb ↦ ?_
    unfold fillLine
    exact hb.fold fun c _ b hb ↦ hb.fold fun j _ b hb ↦ hb.write _ _ _

theorem SameLen.bcF {b0 b : Bufs} (h : SameLen b0 b) (a : BuildArgs) (W : Array Win) : SameLen b0 (bcF a W b) := by
  unfold Back.bcF fillBytecode
  exact (h.memF a W).writeRun _ _ _

theorem place_same {b0 b b' : Bufs} (h : SameLen b0 b) {w : Win} {blocks : Array (Vector UInt64 25)} {rows : Nat}
    (hp : place b w blocks rows = some b') :
    SameLen b0 b' ∧ blocks.size = rows ∧ w.len = qkeccakSlots * 2 ^ nStepsLog rows := by
  unfold place at hp
  dsimp only at hp
  split at hp
  · rename_i hc
    obtain rfl := Option.some.inj hp
    refine ⟨h.fold fun x _ b hb ↦ ?_, hc⟩
    unfold placeStep
    exact hb.fold fun k _ b hb ↦ hb.write _ _ _
  · cases hp

theorem split_same {n steps : Nat} {b : Bufs} {pl : List (Option Placement)} {wins : Array Win}
    (h : splitStack (bufs0 n steps) pl = some (b, wins)) :
    SameLen (bufs0 n steps) b := by
  unfold splitStack at h
  split at h
  · rename_i w p hc
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
    have hst := (zeroTail_stage (T := fun _ _ ↦ 0) (bufs0 n steps) p fun _ _ _ ↦ rfl).1
    exact ⟨hst.len, hst.sizes⟩
  · cases h

/-- **The buffers' lengths at the end**, the steps' number and its log. -/
theorem model_len {a : BuildArgs} {n : Nat} {wins : Array Win} {b : Bufs} (h : ModelAt a n wins b) (W : Array Win) :
    (bcF a W b).q.size = n ∧ (bcF a W b).words.size = 36 ∧ (∀ w < 36, ((bcF a W b).words.getD w #[]).size = stepsOf a) ∧
      (bcF a W b).inputs.size = 27 ∧ (∀ v < 27, ((bcF a W b).inputs.getD v #[]).size = stepsOf a) ∧
          a.blocks.size = a.trace.keccak.size ∧
      2 ^ nStepsLog a.trace.keccak.size = stepsOf a ∧ stepsOf a ≤ n := by
  obtain ⟨⟨b0, bP, h1, h2, rfl⟩, -, h5⟩ := h
  obtain ⟨p1, p2, p3⟩ := place_same (split_same h1) h2
  have hk : 0 < qkeccakSlots := by decide
  have hn := (split_win h1 5).2
  rw [show (bufs0 n (stepsOf a)).q.size = n from Array.size_replicate ..] at hn
  have hle : stepsOf a ≤ qkeccakSlots * stepsOf a := Nat.le_mul_of_pos_left _ hk
  obtain ⟨s1, s2, s3⟩ := (p1.fillTables (winsB a wins) a.fill).bcF a W
  have h36 : keccakOutputWords = 36 := by decide
  have h27 : keccakInputWords = 27 := by decide
  refine ⟨(s1 .stack).trans (Array.size_replicate ..), s2.trans (by simp [bufs0, h36]), fun w hw ↦ (s1 (.word w)).trans
      ?_, s3.trans
    (by simp [bufs0, h27]),
    fun v hv ↦ (s1 (.input v)).trans ?_, p2, (Nat.eq_of_mul_eq_mul_left hk p3).symm, by omega⟩
  · simp [Bufs.len, bufs0, h36, Array.getD_eq_getD_getElem?, hw]
  · simp [Bufs.len, bufs0, h27, Array.getD_eq_getD_getElem?, hv]

/-- The blocks of buffers of the same lengths. -/
theorem blocksE_same {b b' : Bufs} (h : SameLen b b') (g : Nat → BitVec 64) (ba : BufAddrs) :
    blocksE g ba b' = blocksE g ba b := by
  obtain ⟨h1, h2, h3⟩ := h
  have e1 : b'.q.size = b.q.size := h1 .stack
  have e2 : ∀ w, (b'.words.getD w #[]).size = (b.words.getD w #[]).size := fun w ↦ h1 (.word w)
  have e3 : ∀ w, (b'.inputs.getD w #[]).size = (b.inputs.getD w #[]).size := fun w ↦ h1 (.input w)
  simp only [blocksE, BufAddrs.blocks, e1, e2, e3, h2, h3]

/-! ## The witness -/

theorem list_mapM {α β : Type} {f : α → Option β} : ∀ {l : List α} {rs : List β}, l.mapM f = some rs →
    rs.length = l.length ∧ ∀ (i : Nat) (h : i < rs.length) (h' : i < l.length), f l[i] = some rs[i]
  | [], rs, h => by
    obtain rfl : [] = rs := Option.some.inj h
    exact ⟨rfl, fun i h ↦ absurd h (Nat.not_lt_zero _)⟩
  | x :: l, rs, h => by
    rw [List.mapM_cons] at h
    cases hf : f x with
    | none => rw [hf] at h; cases h
    | some y =>
      cases hl : l.mapM f with
      | none => rw [hf, hl] at h; cases h
      | some ys =>
        rw [hf, hl] at h
        obtain rfl : y :: ys = rs := Option.some.inj h
        obtain ⟨e1, e2⟩ := list_mapM hl
        refine ⟨congrArg (· + 1) e1, fun i h h' ↦ ?_⟩
        cases i with
        | zero => exact hf
        | succ i => exact e2 i (Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ h')

theorem array_mapM {α β : Type} {f : α → Option β} {l : Array α} {rs : Array β} (h : l.mapM f = some rs) :
    rs.size = l.size ∧ ∀ (i : Nat) (h : i < rs.size) (h' : i < l.size), f l[i] = some rs[i] := by
  rw [Array.mapM_eq_mapM_toList] at h
  cases hl : l.toList.mapM f with
  | none => rw [hl] at h; cases h
  | some ys =>
    rw [hl] at h
    obtain rfl : ys.toArray = rs := Option.some.inj h
    obtain ⟨e1, e2⟩ := list_mapM hl
    exact ⟨by simpa using e1, fun i h h' ↦ (congrArg f (Array.getElem_toList h')).symm.trans (e2 i (by simpa using h)
        h')⟩

/-- A buffer whose slots are all written, slot by slot. -/
theorem slots_mapM {l : Array (Option K)} {r : Array K} (h : l.mapM id = some r) : r.size = l.size ∧
    ∀ (i : Nat) (hi : i < r.size), l[i]? = some
    (some r[i]) := by
  obtain ⟨h1, h2⟩ := array_mapM h
  refine ⟨h1, fun i hi ↦ ?_⟩
  rw [Array.getElem?_eq_getElem (h1 ▸ hi)]
  exact congrArg some (h2 i hi (h1 ▸ hi))

theorem words_mapM {l : Array (Array (Option K))} {r : Array (Array K)} (h : l.mapM (·.mapM id) = some r) :
    r.size = l.size ∧ ∀ (w : Nat) (hw : w < r.size), r[w].size = (l.getD w #[]).size ∧ ∀ (i : Nat) (hi : i < r[w].size),
        (l.getD w #[])[i]? = some
      (some r[w][i]) := by
  obtain ⟨h1, h2⟩ := array_mapM h
  refine ⟨h1, fun w hw ↦ ?_⟩
  have e : l.getD w #[] = l[w]'(h1 ▸ hw) := by simp [Array.getD_eq_getD_getElem?, h1 ▸ hw]
  rw [e]
  exact slots_mapM (h2 w hw (h1 ▸ hw))

/-- **`build`'s witness is the buffers at the end.** -/
theorem model_build {a : BuildArgs} {n : Nat} {wins : Array Win} {b : Bufs} (hq : committedLen a.stackLayout.mu
    a.stackLayout.nLanes = some n)
    (h : ModelAt a n wins b) {w : StackWitness} (hw : build 1 a.fill a.run a.stackLayout = some w) :
    (bcF a (winsB a wins) b).q.mapM id = some w.q ∧ (bcF a (winsB a wins) b).words.mapM (·.mapM id) = some w.words ∧
      (bcF a (winsB a wins) b).inputs.mapM (·.mapM id) = some w.inputs := by
  obtain ⟨⟨b0, bP, h1, h2, rfl⟩, hsz, h5⟩ := h
  have hv : (virtualWindows wins (stepsOf a)).getD qkeccak Win.empty = wins.getD 5 Win.empty :=
    virtualWindows_getD_low wins (stepsOf a) (by rw [hsz]; decide) (by decide)
  unfold build at hw
  obtain ⟨n', hn, hw⟩ := Option.bind_eq_some_iff.1 hw
  obtain rfl : n = n' := Option.some.inj (hq.symm.trans hn)
  obtain ⟨⟨b1, wins1⟩, hs, hw⟩ := Option.bind_eq_some_iff.1 hw
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (h1.symm.trans hs))
  dsimp only at hw
  split at hw
  · cases (show (none : Option StackWitness) = some w from hw)
  obtain ⟨b2, hp, hw⟩ := Option.bind_eq_some_iff.1 hw
  rw [← hv] at h2
  obtain rfl : bP = b2 := Option.some.inj (h2.symm.trans hp)
  split at hw
  · cases (show (none : Option StackWitness) = some w from hw)
  obtain ⟨q, e1, hw⟩ := Option.bind_eq_some_iff.1 hw
  obtain ⟨ws, e2, hw⟩ := Option.bind_eq_some_iff.1 hw
  obtain ⟨is, e3, hw⟩ := Option.bind_eq_some_iff.1 hw
  obtain rfl := Option.some.inj hw
  have e : winsB a wins = spareWindows ((virtualWindows wins (stepsOf a)).set! qkeccak Win.empty)
      ((virtualWindows wins (stepsOf a)).getD qkeccak Win.empty) (stepsOf a) := by
    rw [hv]
    rfl
  rw [e]
  exact ⟨e1, e2, e3⟩

end

#guard_axioms model_build

end ProverAsm.Layout.X64.Build.Back
