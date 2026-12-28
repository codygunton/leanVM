module

public import ProverAsm.Layout.X64.Build.S4.Facts
public import ProverAsm.Layout.X64.Build.S4.Args
public import ProverAsm.Layout.X64.Build.Back.Fill

/-!
# The tables' fills (S4): the windows in memory

- `LinkP.fit`, `LinkP.apart`, `LinkP.height`, `LinkP.lanesEmpty`, `LinkP.states`: `build`'s windows lie in their
buffers, share no slot, are empty or of
  their table's height, are empty on the `KECCAK` input lanes, and share no slot with `q_keccak`'s states.
- `LinkP.lanes`: after each fill `q_keccak`'s states hold the `KECCAK` fill's input lanes.
- `win_block`: a window's bytes are in its buffer's block. `win_apart`: windows that share no slot share no byte.
- `BufMem.table`: a table's fill in memory.
-/

namespace ProverAsm.Layout.X64.Build.S4

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (FreshK)
open LeanVM.Parameters LeanVM.Protocol.Verifier
open ProverAsm.Model.Witness.Columns
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.S3 ProverAsm.Layout.X64.Build.Back

set_option Elab.async false

@[expose] public section

/-- A buffer's place in `BufAddrs.blocks`: the stack first, then the output words, then the input words. -/
def bufIdx (b : Bufs) : Buf → Nat
  | .stack => 0
  | .word w => 1 + w
  | .input v => 1 + b.words.size + v

/-- `b` with no slot written. -/
def blank (b : Bufs) : Bufs :=
  ⟨Array.replicate b.q.size none, b.words.map fun w ↦ Array.replicate w.size none, b.inputs.map fun w ↦
      Array.replicate w.size none⟩

end

public section

theorem pos_getD {a : Array (Array (Option K))} {w : Nat} (h : 0 < (a.getD w #[]).size) : w < a.size := by
  by_contra hc
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (show a.size ≤ w by omega)] at h
  simp at h

/-- **A nonempty buffer's block** is `BufAddrs.blocks`' at its place. -/
theorem blocks_get (ba : BufAddrs) {b : Bufs} {buf : Buf} (hv : 0 < b.len buf) :
    (ba.blocks b)[bufIdx b buf]? = some (ba.at buf, 8 * b.len buf) := by
  cases buf with
  | stack => simp [BufAddrs.blocks, bufIdx, BufAddrs.at, Bufs.len]
  | word w =>
    have hw : w < b.words.size := pos_getD hv
    rw [BufAddrs.blocks, List.getElem?_append_left (by simp [bufIdx]; omega), bufIdx, show 1 + w = w + 1 by omega,
      List.getElem?_cons_succ, List.getElem?_map, List.getElem?_range hw]
    rfl
  | input v =>
    have hv' : v < b.inputs.size := pos_getD hv
    rw [BufAddrs.blocks, List.getElem?_append_right (by simp [bufIdx]; omega)]
    simp only [List.length_cons, List.length_map, List.length_range, bufIdx]
    rw [show 1 + b.words.size + v - (b.words.size + 1) = v by omega, List.getElem?_map, List.getElem?_range hv']
    rfl

/-- **Two nonempty buffers' blocks** share no byte. -/
theorem bufs_apart {ba : BufAddrs} {b : Bufs} (hpw : (ba.blocks b).Pairwise BlockApart) {buf buf' : Buf}
    (hne : buf ≠ buf') (h1 : 0 < b.len buf) (h2 : 0 < b.len buf') {q : BitVec 64}
    (hq1 : InRange (ba.at buf) (8 * b.len buf) q) (hq2 : InRange (ba.at buf') (8 * b.len buf') q) : False := by
  have e1 := blocks_get ba h1
  have e2 := blocks_get ba h2
  have hij : bufIdx b buf ≠ bufIdx b buf' := by
    intro he
    apply hne
    cases buf <;> cases buf' <;> simp only [bufIdx] at he
    all_goals first
      | rfl
      | (congr 1; omega)
      | (have := pos_getD (a := b.words) h1; omega)
      | (have := pos_getD (a := b.words) h2; omega)
  obtain ⟨hl1, g1⟩ := List.getElem?_eq_some_iff.mp e1
  obtain ⟨hl2, g2⟩ := List.getElem?_eq_some_iff.mp e2
  have hp := List.pairwise_iff_getElem.mp hpw
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · have := hp _ _ hl1 hl2 hlt
    rw [g1, g2] at this
    exact this q hq1 hq2
  · have := hp _ _ hl2 hl1 hlt
    rw [g1, g2] at this
    exact this q hq2 hq1

theorem blank_same (b : Bufs) : SameLen b (blank b) := by
  have key : ∀ (a : Array (Array (Option K))) (w : Nat),
      ((a.map fun w ↦ Array.replicate w.size none).getD w (#[] : Array (Option K))).size = (a.getD w #[]).size :=
          fun a w ↦ by
    rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_map]
    cases a[w]? <;> simp
  refine ⟨fun buf ↦ ?_, Array.size_map .., Array.size_map ..⟩
  cases buf with
  | stack => exact Array.size_replicate ..
  | word w => exact key b.words w
  | input w => exact key b.inputs w

theorem blank_get (b : Bufs) (buf : Buf) (p : Nat) : (blank b).get buf p = none := by
  have rep : ∀ (n p : Nat), (Array.replicate n (none : Option K)).getD p none = none := fun n p ↦ by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
    split <;> rfl
  have key : ∀ (a : Array (Array (Option K))) (w : Nat),
      ((a.map fun w ↦ Array.replicate w.size none).getD w (#[] : Array (Option K))).getD p none = none := fun a w ↦ by
    rw [Array.getD_eq_getD_getElem? (xs := a.map _), Array.getElem?_map]
    cases a[w]? with
    | none => simp
    | some x => exact rep x.size p
  cases buf with
  | stack => exact rep _ p
  | word w => exact key b.words w
  | input w => exact key b.inputs w

/-- **`Blocks::place`'s slots**: each holds its state's word, whatever was there. -/
theorem place_slots (b : Bufs) (w : Win) (n : Nat) (v : Nat → Vector K qkeccakSlots) (Tg : Nat → K)
    (hT : ∀ x < n, ∀ (k : Nat) (hk : k < qkeccakSlots), (v x)[k] = Tg (k * n + x))
    (hl : ∀ x < n, ∀ k < qkeccakSlots, w.off + (k * n + x) < b.len w.buf) :
    ∀ x < n, ∀ k < qkeccakSlots,
      (Nat.fold n (fun x _ b ↦ placeStep w n (v x) x b) b).get w.buf (w.off + (k * n + x)) = some (Tg (k * n + x)) := by
  -- a write of a target's word keeps the targets that are there, and puts its own
  have wr : ∀ (c : Bufs) (j p : Nat) (u : K), c.len w.buf = b.len w.buf → u = Tg j → w.off + p < b.len w.buf →
      p = j ∨ c.get w.buf (w.off + p) = some (Tg p) → (c.write w j u).get w.buf (w.off + p) = some (Tg p) :=
          fun c j p u hc hu hp h ↦ by
    rw [Bufs.get_write]
    by_cases e : p = j
    · subst e
      rw [ite_eq_left ⟨rfl, rfl, by rw [hc]; exact hp⟩, hu]
    · rw [ite_eq_right (fun h ↦ e (Nat.add_left_cancel h.2.1))]
      exact h.resolve_left e
  refine (fold_inv (fun i (c : Bufs) ↦ c.len w.buf = b.len w.buf ∧ ∀ x < i, ∀ k < qkeccakSlots,
    x < n → c.get w.buf (w.off + (k * n + x)) = some (Tg (k * n + x))) n _ b ⟨rfl, fun _ h ↦
        absurd h (Nat.not_lt_zero _)⟩ fun i hi c hc ↦ ?_).2 |>
      fun h x hx k hk ↦ h x hx k hk hx
  have h2 := fold_inv (fun q (c : Bufs) ↦ c.len w.buf = b.len w.buf ∧ (∀ x < i, ∀ k < qkeccakSlots,
    x < n → c.get w.buf (w.off + (k * n + x)) = some (Tg (k * n + x))) ∧ ∀ k < q, k < qkeccakSlots →
      c.get w.buf (w.off + (k * n + i)) = some (Tg (k * n + i))) qkeccakSlots (fun k hk c ↦ c.write w (k * n + i)
          (v i)[k]) c
    ⟨hc.1, hc.2, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩ fun q hq c ⟨c1, c2, c3⟩ ↦
      ⟨(Bufs.len_write ..).trans c1, fun x hx k hk hn ↦ wr c _ _ _ c1 (hT i hi q hq) (hl x hn k hk)
          (.inr (c2 x hx k hk hn)),
        fun k hk hk' ↦ wr c _ _ _ c1 (hT i hi q hq) (hl i hi k hk') (by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
          · exact .inr (c3 k h hk')
          · exact .inl (by rw [h]))⟩
  refine ⟨h2.1, fun x hx k hk hn ↦ ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | h
  · exact h2.2.1 x h k hk hn
  · subst h
    exact h2.2.2 k hk hk

/-! ## `build`'s windows -/

section
variable {a : BuildArgs} {n t : Nat} {wins : Array Win} {bP : Bufs}

theorem steps_pos (a : BuildArgs) : 0 < stepsOf a := Nat.two_pow_pos _

/-- `q_keccak`'s window among the redirected ones is `split_stack`'s. -/
theorem qk_win (steps : Nat) (wins : Array Win) : (virtualWindows wins steps).getD qkeccak Win.empty = wins.getD 5
    Win.empty :=
  virtual_low wins steps (by decide)

theorem LinkP.qk_ne (H : LinkP a n wins bP) : (wins.getD 5 Win.empty).len ≠ 0 := by
  have h1 := H.states
  have h2 : 0 < qkeccakSlots * stepsOf a := Nat.mul_pos (by decide) (steps_pos a)
  omega

/-- **Each window lies in its buffer.** -/
theorem LinkP.fit (H : LinkP a n wins bP) (c : Nat) : ((winsB a wins).getD c Win.empty).Fits n (stepsOf a) := by
  obtain ⟨b0, h1, -⟩ := H.ex
  have hw := fun c ↦ split_win h1 c
  rw [show (bufs0 n (stepsOf a)).q.size = n from Array.size_replicate ..] at hw
  refine fits_windows (fun c ↦ ?_) (hw 5).1 (hw 5).2 c
  unfold Win.Fits
  rw [(hw c).1]
  exact (hw c).2

/-- **Two windows share no slot.** -/
theorem LinkP.apart (H : LinkP a n wins bP) : WinsApart (winsB a wins) := by
  obtain ⟨b0, h1, -⟩ := H.ex
  have h := splitStack_winsApart h1 (stepsOf a) (by rw [qk_win]; exact H.qk_ne)
  rwa [qk_win] at h

/-- **Each table's windows are empty or of its height.** -/
theorem LinkP.height (H : LinkP a n wins bP) (hv : TableVars a.layout) : HWins a.layout.taus.toList (winsB a wins) := by
  obtain ⟨b0, h1, -⟩ := H.ex
  have h := splitStack_hwins (taus := a.layout.taus.toList) hv h1 (steps := stepsOf a) rfl
  rwa [qk_win] at h

/-- **Each window shares no slot with `q_keccak`'s states.** -/
theorem LinkP.statesApart (H : LinkP a n wins bP) {c : Nat} (hl : ((winsB a wins).getD c Win.empty).len ≠ 0) :
    ((winsB a wins).getD c Win.empty).Apart ⟨(wins.getD 5 Win.empty).buf, (wins.getD 5 Win.empty).off, qkeccakSlots *
    stepsOf a⟩ := by
  obtain ⟨b0, h1, -⟩ := H.ex
  have h := splitStack_states h1 (steps := stepsOf a) (steps_pos a) (by rw [qk_win]; exact H.states) (c := c)
  rw [qk_win] at h
  exact h hl

/-- **The `KECCAK` input lanes' windows are empty.** -/
theorem LinkP.lanesEmpty (H : LinkP a n wins bP) (hpl : ∀ c, 91 ≤ c → c < 116 → a.layout.placements.getD c none = none)
    {c : Nat} (h1 : 91 ≤ c)
    (h2 : c < 116) : ((winsB a wins).getD c Win.empty).len = 0 := by
  obtain ⟨b0, hs, -⟩ := H.ex
  have e : ∀ c, LaneCol c ↔ 91 ≤ c ∧ c < 116 := fun c ↦ by
    unfold LaneCol
    rw [show keccakBase + keccakIn = 91 by decide, show keccakBase + keccakOut = 116 by decide]
  have h := splitStack_lanes (pl := a.stackLayout.placements) (fun c hc ↦ hpl c ((e c).1 hc).1 ((e c).1 hc).2) hs
      (stepsOf a) c ((e c).2 ⟨h1, h2⟩)
  rwa [qk_win] at h

/-- The buffers' lengths. -/
theorem LinkP.lens (H : LinkP a n wins bP) : bP.len .stack = n ∧ (∀ w < keccakOutputWords, bP.len (.word w) = stepsOf a)
    ∧
    ∀ v < keccakInputWords, bP.len (.input v) = stepsOf a := by
  obtain ⟨b0, h1, h2⟩ := H.ex
  obtain ⟨p1, -, -⟩ := place_same (split_same h1) h2
  refine ⟨(p1.1 .stack).trans (Array.size_replicate ..), fun w hw ↦ (p1.1 (.word w)).trans ?_, fun v hv ↦
      (p1.1 (.input v)).trans ?_⟩
  · show ((Array.replicate keccakOutputWords (Array.replicate (stepsOf a) none)).getD w #[]).size = _
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, ite_eq_left hw]
    exact Array.size_replicate ..
  · show ((Array.replicate keccakInputWords (Array.replicate (stepsOf a) none)).getD v #[]).size = _
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, ite_eq_left hv]
    exact Array.size_replicate ..

/-- A window's slots are its buffer's. -/
theorem LinkP.fits (H : LinkP a n wins bP) (c : Nat) :
    ((winsB a wins).getD c Win.empty).off + ((winsB a wins).getD c Win.empty).len ≤ bP.len ((winsB a wins).getD c
    Win.empty).buf := by
  have h := H.fit c
  obtain ⟨l1, l2, l3⟩ := H.lens
  unfold Win.Fits at h
  cases hb : ((winsB a wins).getD c Win.empty).buf with
  | stack => rw [hb] at h; rw [l1]; exact h
  | word w => rw [hb] at h; rw [l2 w h.1]; exact h.2
  | input v => rw [hb] at h; rw [l3 v h.1]; exact h.2

/-- **`q_keccak`'s states hold the `KECCAK` fill's input lanes** after the fills of tables `0` to `t - 1`. -/
theorem LinkP.lanes (H : LinkP a n wins bP) (fill : Nat → Nat → Array K) (t : Nat) :
    (wins.getD 5 Win.empty).off + (keccakInputsOf a.blocks (stepsOf a)).size ≤ bP.len (wins.getD 5 Win.empty).buf ∧
    ∀ j (hj : j < (keccakInputsOf a.blocks (stepsOf a)).size), (fillsTo bP (winsB a wins) fill t).get
        (wins.getD 5 Win.empty).buf
      ((wins.getD 5 Win.empty).off + j) = some (keccakInputsOf a.blocks (stepsOf a))[j] := by
  have hsz : (keccakInputsOf a.blocks (stepsOf a)).size = qkeccakSlots * stepsOf a := Array.size_ofFn
  have hs0 := steps_pos a
  obtain ⟨b0, h1, h2⟩ := id H.ex
  have h5 := H.states
  have hw := split_win h1 5
  rw [show (bufs0 n (stepsOf a)).q.size = n from Array.size_replicate ..] at hw
  have hle : (wins.getD 5 Win.empty).off + qkeccakSlots * stepsOf a ≤ bP.len (wins.getD 5 Win.empty).buf := by
    rw [hw.1, H.lens.1]
    omega
  refine ⟨by rw [hsz]; exact hle, fun j hj ↦ ?_⟩
  rw [hsz] at hj
  rw [fillsTo_get_apart (fun c hc hl hb hin ↦ ?_) t]
  · -- `place` writes the states' slots
    obtain ⟨-, -, hn⟩ := place_same (split_same h1) h2
    have hn : stepsOf a = 2 ^ nStepsLog a.trace.keccak.size := Nat.eq_of_mul_eq_mul_left (by decide) hn
    have hlen : ∀ buf, bP.len buf = b0.len buf := (place_same (SameLen.refl b0) h2).1.1
    unfold place at h2
    dsimp only at h2
    split at h2
    swap
    · cases h2
    rw [← hn] at h2
    obtain rfl := Option.some.inj h2
    set off := (wins.getD 5 Win.empty).off
    set buf := (wins.getD 5 Win.empty).buf
    have hdm : ∀ x < stepsOf a, ∀ k < qkeccakSlots, k * stepsOf a + x < qkeccakSlots * stepsOf a := fun x hx k hk ↦ by
      have := Nat.mul_le_mul_right (stepsOf a) (Nat.succ_le_of_lt hk)
      rw [Nat.succ_mul] at this
      omega
    have hj2 : j / stepsOf a < qkeccakSlots := (Nat.div_lt_iff_lt_mul hs0).2 hj
    have hje : j / stepsOf a * stepsOf a + j % stepsOf a = j := by rw [Nat.mul_comm]; exact Nat.div_add_mod j _
    have h := place_slots b0 ⟨buf, off, qkeccakSlots * stepsOf a⟩ (stepsOf a) (stateSlotsAt a.blocks)
      (fun p ↦ (keccakInputsOf a.blocks (stepsOf a)).getD p 0) (fun x hx k hk ↦ by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [hsz]; exact hdm x hx k hk), Option.getD_some]
        simp only [keccakInputsOf, Array.getElem_ofFn]
        rw [show (k * stepsOf a + x) % stepsOf a = x by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx],
          show (k * stepsOf a + x) / stepsOf a = k by
              rw [Nat.mul_comm, Nat.mul_add_div hs0, Nat.div_eq_of_lt hx, Nat.add_zero],
          Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [Vector.size_toArray]; exact hk),
              Option.getD_some]
        rfl) (fun x hx k hk ↦ by
        show off + (k * stepsOf a + x) < b0.len buf
        have := hdm x hx k hk
        rw [← hlen buf]
        omega) (j % stepsOf a) (Nat.mod_lt _ hs0) (j / stepsOf a) hj2
    rw [hje] at h
    refine h.trans (congrArg some ?_)
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [hsz]; exact hj), Option.getD_some]
  · have hx := H.statesApart (c := c) (by rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hc]; exact hl)
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hc, Option.getD_some] at hx
    rcases hx with hx | hx | hx
    · exact hx hb
    · have hx : (winsB a wins)[c].off + (winsB a wins)[c].len ≤ (wins.getD 5 Win.empty).off := hx
      omega
    · have hx : (wins.getD 5 Win.empty).off + qkeccakSlots * stepsOf a ≤ (winsB a wins)[c].off := hx
      omega

end

/-! ## The windows' bytes -/

section
variable [Host] {S k T cd : Nat} {rt : Runtime} {pool wp cell tb : BitVec 64} {σ0 σ σ' : RtState} {sc : Scratches}
    {a : BuildArgs}
  {m0 d d' : MachineData} {t : Nat} {fr : List (BitVec 64 × Nat)} {wins W : Array Win} {bP b : Bufs}
      {l : Nat → BitVec 64 × Nat} {ba : BufAddrs}
  {g g' : Nat → BitVec 64} {q : BitVec 64}

/-- **A byte of the window `w`'s slots**, the buffers at `ba`. -/
abbrev WinQ (ba : BufAddrs) (w : Win) (q : BitVec 64) : Prop := InRange (ba.at w.buf + BitVec.ofNat 64 (8 * w.off))
    (8 * w.len) q

omit [Host] in
/-- **A window's bytes** are in its buffer's block. -/
theorem win_block {w : Win} (hf : w.off + w.len ≤ b.len w.buf) (hq : WinQ ba w q) :
    0 < b.len w.buf ∧ (ba.at w.buf, 8 * b.len w.buf) ∈ ba.blocks b ∧ InRange (ba.at w.buf) (8 * b.len w.buf) q := by
  obtain ⟨j, hj, rfl⟩ := inRange_eq hq
  rw [add_ofNat_add]
  exact ⟨by omega, at_block ba b (by omega), inR _ (by omega)⟩

omit [Host] in
/-- **Two windows that share no slot share no byte.** -/
theorem win_apart (hpw : (ba.blocks b).Pairwise BlockApart) (hn : ∀ x ∈ ba.blocks b, 0 < x.2 → NoWrap x.1 x.2)
    {w w' : Win}
    (hf : w.off + w.len ≤ b.len w.buf) (hf' : w'.off + w'.len ≤ b.len w'.buf) (ha : w.Apart w') (hq : WinQ ba w q)
    (hq' : WinQ ba w' q) : False := by
  obtain ⟨h1, h2, h3⟩ := win_block hf hq
  obtain ⟨h1', h2', h3'⟩ := win_block hf' hq'
  by_cases hb : w.buf = w'.buf
  · rcases ha with ha | ha
    · exact ha hb
    · have hnw : (ba.at w.buf).toNat + 8 * b.len w.buf ≤ 2 ^ 64 := hn _ h2 (by show 0 < 8 * _; omega)
      unfold WinQ at hq hq'
      have l1 : 0 < w.len := by unfold InRange at hq; omega
      have l2 : 0 < w'.len := by unfold InRange at hq'; omega
      rw [← hb] at hq' hf'
      rw [Sym.inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hq hq'
      omega
  · exact bufs_apart hpw hb h1 h1' h3 h3'

omit [Host] in
/-- The fill of a table writes no buffer's size. -/
theorem fillTable_same {b0 : Bufs} (h : SameLen b0 b) (W : Array Win) (fill : Nat → Nat → Array K) (t : Nat) :
    SameLen b0 (fillTable W fill t b) := by
  unfold fillTable
  refine h.fold fun i _ b hb ↦ ?_
  unfold fillColumn
  exact hb.writeRun _ _ _

/-- **A table's fill in memory**: each window's slots its column's words, every other byte of the buffers as before. -/
theorem _root_.ProverAsm.Layout.X64.Build.BufMem.table {fill : Nat → Nat → Array K} (hb : BufMem σ0 m0 a g ba b W σ d)
    (hf : ∀ c, (W.getD c Win.empty).off + (W.getD c Win.empty).len ≤ b.len (W.getD c Win.empty).buf)
    (hcol : ∀ i < tableWidths.getD t 0, ∀ j < (tableWin W t i).len,
      KsAt d'.dmem (off (ba.at (tableWin W t i).buf) (8 * ((tableWin W t i).off + j))) [(fill t i).getD j 0])
    (hla : LiveApart σ' d'.dmem) (hl : ∀ x ∈ blocksE g ba b, 0 < x.2 → x ∈ σ'.live)
    (hs : ∀ x ∈ blocksE g ba b, ∀ q, InRange x.1 x.2 q → (∀ i < tableWidths.getD t 0, ¬ WinQ ba (tableWin W t i) q) →
      d'.dmem.get? q = d.dmem.get? q) (he : ∀ j < 200, g' j = g j) :
    BufMem σ0 m0 a g' ba (fillTable W fill t b) W σ' d' := by
  have hbs := blank_same b
  have hee := blocksE_same hbs g ba
  have hft : ∀ i, (tableWin W t i).off + (tableWin W t i).len ≤ b.len (tableWin W t i).buf := fun i ↦ hf _
  -- all but the words: the fill on the buffers with no slot written
  have hN : BufMem σ0 m0 a g ba (blank b) W σ d := by
    refine ⟨hb.q, hb.words, hb.inputs, by rw [hee]; exact hb.fresh, by rw [hee]; exact hb.apart, hb.wins, bufsAt_iff.2
        fun buf p v h ↦ ?_⟩
    rw [blank_get] at h
    cases h
  have h4 : ba.blocks (blank b) = ba.blocks b := List.append_cancel_left (as := [gbOf g, (g 98, 864), (g 99, 648),
      (g 173, 16 * nCols)]) hee
  have hN' := hN.fill (g' := g') (Bufs.Stage.refl _ _) (Wr := fun q ↦ ∃ i < tableWidths.getD t 0, WinQ ba
      (tableWin W t i) q)
    (fun q ⟨i, _, hq⟩ ↦ by
      obtain ⟨-, hx, hin⟩ := win_block (hft i) hq
      rw [h4]
      exact ⟨_, hx, hin⟩)
    (fun buf p h ↦ by rw [blank_get] at h; cases h)
    (fun x hx q hq hw ↦ hs x (hee ▸ hx) q hq fun i hi hin ↦ hw ⟨i, hi, hin⟩) hla (fun x hx h0 ↦ hl x (hee ▸ hx) h0) he
  have hf' : SameLen b (fillTable W fill t b) := fillTable_same (SameLen.refl b) W fill t
  have hge : blocksE g' ba (blank b) = blocksE g' ba (fillTable W fill t b) :=
      (blocksE_same hbs g' ba).trans (blocksE_same hf' g' ba).symm
  refine ⟨hN'.q, hN'.words, hN'.inputs, by rw [← hge]; exact hN'.fresh, by rw [← hge]; exact hN'.apart, hN'.wins, ?_⟩
  -- the words
  refine bufsAt_fillTable hb.bufs (fun i hi j hj _ ↦ hcol i hi j hj) fun buf j v hv hno hd ↦ ?_
  have hj := get_lt hv
  have hm : (ba.at buf, 8 * b.len buf) ∈ ba.blocks b := at_block ba b (by omega)
  have hm : (ba.at buf, 8 * b.len buf) ∈ blocksE g ba b := List.mem_append_right [gbOf g, (g 98, 864), (g 99, 648),
      (g 173, 16 * nCols)] hm
  have hv2 : (ba.at buf).toNat + 8 * b.len buf ≤ 2 ^ 64 := (hla.2.2 _ (hl _ hm (by show 0 < 8 * _; omega))).2.1
  have hrg : ∀ i < 8, InRange (ba.at buf) (8 * b.len buf) (ba.at buf + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 i) :=
      fun i hi ↦ by
    rw [add_ofNat_add]
    exact inR _ (by omega)
  refine ksAt_agree hd fun i hi ↦ hs _ hm _ (hrg i (by simpa using hi)) fun c hc hin ↦ ?_
  have hi8 : i < 8 := by simpa using hi
  obtain ⟨h1, -, h3⟩ := win_block (hft c) hin
  have hfc := hft c
  have hpw : (ba.blocks b).Pairwise BlockApart :=
    (List.pairwise_append.1 (show ([gbOf g, (g 98, 864), (g 99, 648), (g 173, 16 * nCols)] ++ ba.blocks b).Pairwise
    BlockApart from hb.apart)).2.1
  by_cases hbe : (tableWin W t c).buf = buf
  · -- the same buffer: slot `j` in the window
    refine hno c hc ⟨hbe.symm, ?_⟩
    unfold WinQ at hin
    have l1 : 0 < (tableWin W t c).len := by unfold InRange at hin; omega
    rw [hbe] at hin hfc
    rw [Sym.inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega), add_ofNat_add,
      toNat_add_ofNat _ _ (by omega)] at hin
    exact ⟨by omega, by omega, hj⟩
  · exact bufs_apart hpw hbe h1 (by omega) h3 (hrg i hi8)

end

#guard_axioms LinkP.fits
#guard_axioms LinkP.lanes
#guard_axioms ProverAsm.Layout.X64.Build.BufMem.table

end

end ProverAsm.Layout.X64.Build.S4
