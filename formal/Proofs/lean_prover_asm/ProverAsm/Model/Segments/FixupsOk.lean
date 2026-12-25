module

public import ProverAsm.Model.Segments.SegWalk
public import ProverAsm.Model.Segments.Frame
public import ProverAsm.Model.Execute.Equiv
public import ProverAsm.Model.Execute.EmitKeccak

/-!
# A segment's fixups are well formed

`finish` (`segments.rs:449`) adds each fixup's delta to the count `rows.count(table, row, field)`
and reads its cell's overlay entry (`seg.overlay[&f.cell]`). Neither panics when the table is one of
the six, the row one the table recorded, the count's place within the row's counts (`Row::count`,
`trace.rs:75`) and the cell in the overlay (`FixupsOk`). `segWalk_fixOk`: a segment's walk from its
start (`segInit`) ends with such fixups; `segOut_fixOk` is the same for a segment's result.
`segWalk_overKeys`: it ends with its overlay's cells listed, by the same invariant.

`SegMem.row` makes the fixups, of the table it is called with and its next row, from the pending
counts `SegMem.bump` recorded, each with its place among the row's counts (`nbump`) and an overlay
cell. No other operation touches the fixups, the pending counts, their number or the rows, and the
overlay only grows (`SegFix.Same`). So `SegFix.W b` (the fixups pass, each pending count's place is
below `nbump` and its cell in the overlay, and `nbump ≤ b`) is kept by every operation but `read` and
`bump`, which take `W b` to `W (b + 1)`, and `row t`, which takes `W b` to `W 0` when `t` is one of
the six tables and every place below `b` is within its rows' counts. The hints count nothing; an
instruction (`runOpS`) starts at `nbump = 0` and counts at most as many places before its row as the
row has counts: `XOR` and `MUL` three (two reads and the counted put), `SET` one, `DEREF` three, `JUMP`
three, `KECCAK` seventeen reads and at most thirteen counted puts (`written_le`).
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (WalkState Plan Run Cell ExecError GPowTable MachineM PresS Fault Op RHint
  walkStepM stepAtS runOpS runHintS runArithS keccakReadsS keccakWriteS heapBaseS bitsBaseS putRunS
  putEachS allocateS log2CeilWordS keccakInputOf mapM_length written_le)
open ProverAsm.Model.Execute.Machine (ensureS writtenS getS readS putS bumpS derefCellS rowS gNoteS
  gGrowS gPowS gNotePowS gGrowPowS gLogBelowS putCountedS gLogOrS)

@[expose] public section

/-- `Row::count`'s bound on a count's place `i` in a row of table `t` (`trace.rs:75`): below
`ROW_CELLS` (`30`) for a `Krow`, below `3` for the three-count rows, none for a `Srow`; the bound
`ProverAsm.Runtime.FieldOk` states for `finish`. -/
def fieldBound (t i : Nat) : Prop := if t = 2 then True else if t = 5 then i < 30 else i < 3

/-- **A segment's fixups are well formed**: each names a table below `6`, a row below the rows
recorded in that table, a count's place within the row's counts (`fieldBound`), and a cell the
overlay holds. -/
def FixupsOk (g : Segment) : Prop :=
  ∀ i (h : i < g.fixups.size), g.fixups[i].table < 6 ∧ g.fixups[i].row < g.rows g.fixups[i].table ∧
    fieldBound g.fixups[i].table g.fixups[i].field ∧ (g.overlay g.fixups[i].cell).isSome

theorem fieldBound_two {i : Nat} : fieldBound 2 i := by simp [fieldBound]

theorem fieldBound_five {i : Nat} (h : i < 30) : fieldBound 5 i := by simpa [fieldBound] using h

theorem fieldBound_lt3 {t i : Nat} (h2 : t ≠ 2) (h5 : t ≠ 5) (h : i < 3) : fieldBound t i := by
  simpa [fieldBound, h2, h5] using h

namespace SegFix

variable {T : Type}

/-! ## The invariant -/

/-- Every overlay entry's cell is listed (`Segment.overlayKeys`). -/
def KeysOk (s : SegMem T) : Prop := ∀ c, (s.seg.overlay c).isSome → c ∈ s.seg.overlayKeys

/-- The fixups pass, each pending count's place is below `nbump` and its cell in the overlay, and the
overlay's cells are listed. -/
def FixInv (s : SegMem T) : Prop :=
  (∀ f ∈ s.seg.fixups, f.table < 6 ∧ f.row < s.seg.rows f.table ∧ fieldBound f.table f.field ∧
      (s.seg.overlay f.cell).isSome) ∧
    (∀ q ∈ s.seg.pending, q.1 < s.seg.nbump ∧ (s.seg.overlay q.2).isSome) ∧ KeysOk s

/-- `FixInv`, with at most `b` places counted since the last row. -/
def W (b : Nat) (s : SegMem T) : Prop := FixInv s ∧ s.seg.nbump ≤ b

theorem W.mono {b b' : Nat} {s : SegMem T} (h : W b s) (hb : b ≤ b') : W b' s :=
  ⟨h.1, Nat.le_trans h.2 hb⟩

/-- `s'` has `s`'s fixups, pending counts, their number and rows, and at least its overlay's cells,
listed if `s`'s are. -/
def Same (s s' : SegMem T) : Prop :=
  s'.seg.fixups = s.seg.fixups ∧ s'.seg.pending = s.seg.pending ∧ s'.seg.nbump = s.seg.nbump ∧
    s'.seg.rows = s.seg.rows ∧ (∀ c, (s.seg.overlay c).isSome → (s'.seg.overlay c).isSome) ∧
    (KeysOk s → KeysOk s')

theorem Same.refl (s : SegMem T) : Same s s := ⟨rfl, rfl, rfl, rfl, fun _ h ↦ h, id⟩

theorem Same.trans {s s' s'' : SegMem T} (h : Same s s') (h' : Same s' s'') : Same s s'' :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.1.trans h.2.2.2.1,
    fun c hc ↦ h'.2.2.2.2.1 c (h.2.2.2.2.1 c hc), h'.2.2.2.2.2 ∘ h.2.2.2.2.2⟩

theorem Same.of_eq {s s' : SegMem T} (hf : s'.seg.fixups = s.seg.fixups)
    (hp : s'.seg.pending = s.seg.pending) (hn : s'.seg.nbump = s.seg.nbump)
    (hr : s'.seg.rows = s.seg.rows) (ho : s'.seg.overlay = s.seg.overlay)
    (hk : s'.seg.overlayKeys = s.seg.overlayKeys) : Same s s' :=
  ⟨hf, hp, hn, hr, fun c hc ↦ by rw [ho]; exact hc, fun h c hc ↦ by
    rw [hk]; rw [ho] at hc; exact h c hc⟩

theorem Same.w {s s' : SegMem T} (h : Same s s') {b : Nat} (hw : W b s) : W b s' := by
  obtain ⟨hf, hp, hn, hr, ho, hk⟩ := h
  obtain ⟨⟨h1, h2, h4⟩, h3⟩ := hw
  refine ⟨⟨fun f hm ↦ ?_, fun q hm ↦ ?_, hk h4⟩, by rw [hn]; exact h3⟩
  · rw [hf] at hm
    obtain ⟨a1, a2, a3, a4⟩ := h1 f hm
    exact ⟨a1, by rw [hr]; exact a2, a3, ho _ a4⟩
  · rw [hp] at hm
    obtain ⟨a1, a2⟩ := h2 q hm
    exact ⟨by rw [hn]; exact a1, ho _ a2⟩

theorem setAt_isSome {α : Type} {f : Nat → Option α} {c d : Nat} {v : Option α}
    (hd : (f d).isSome) (hv : (f c).isSome → v.isSome) : (setAt f c v d).isSome := by
  show (if d = c then v else f d).isSome = true
  split
  · rename_i h
    subst h
    exact hv hd
  · exact hd

/-! ## The operations but `read`, `bump` and `row` keep it -/

theorem abandon_same (s : SegMem T) : Same s s.abandon := .of_eq rfl rfl rfl rfl rfl rfl
theorem event_same (s : SegMem T) (e : Event) : Same s (s.event e) := .of_eq rfl rfl rfl rfl rfl rfl
theorem ensure_same (s : SegMem T) (c : Nat) : Same s (s.ensure c) := .of_eq rfl rfl rfl rfl rfl rfl

theorem over_same (s : SegMem T) (c : Nat) : Same s (s.over c).2 := by
  unfold SegMem.over
  dsimp only
  generalize hs : (if s.foreign c = true then s.abandon else s) = s1
  have h1 : Same s s1 := by
    subst hs; split
    · exact abandon_same s
    · exact .refl s
  split
  · exact h1
  · refine h1.trans ⟨rfl, rfl, rfl, rfl, fun _ hd ↦ setAt_isSome hd fun _ ↦ rfl, fun hk d hd ↦ ?_⟩
    by_cases e : d = c
    · exact List.mem_append_right _ (List.mem_singleton.mpr e)
    · refine List.mem_append_left _ (hk d ?_)
      simpa only [setAt, e, ↓reduceIte] using hd

theorem slot_same (s : SegMem T) (c : Nat) : Same s (s.slot c).2 := by
  unfold SegMem.slot; split
  · exact .refl s
  · exact over_same s c

theorem setSlot_same (s : SegMem T) (c : Nat) (x : Cell) : Same s (s.setSlot c x) := by
  unfold SegMem.setSlot; split
  · exact .of_eq rfl rfl rfl rfl rfl rfl
  · refine ⟨rfl, rfl, rfl, rfl, fun _ hd ↦ setAt_isSome hd fun h ↦ by simpa using h,
      fun hk d hd ↦ hk d ?_⟩
    by_cases e : d = c
    · subst e
      simpa only [setAt, ↓reduceIte, Option.isSome_map] using hd
    · simpa only [setAt, e, ↓reduceIte] using hd

theorem observe_same (s : SegMem T) (c : Nat) : Same s (s.observe c).2 := by
  unfold SegMem.observe
  dsimp only
  have h := slot_same s c
  revert h
  rcases s.slot c with ⟨x, s1⟩
  intro h
  dsimp only
  split
  · exact h
  · exact h
  · exact h.trans (abandon_same _)
  · split
    · exact h.trans (abandon_same _)
    · exact h.trans (event_same _ _)
  · exact h.trans (event_same _ _)

theorem store_same (s : SegMem T) (c : Nat) (v : E) : Same s (s.store c v).2 := by
  unfold SegMem.store
  dsimp only
  have h := slot_same s c
  revert h
  rcases s.slot c with ⟨x, s1⟩
  intro h
  dsimp only
  split
  · exact h.trans (abandon_same _)
  · have h2 := h.trans (setSlot_same s1 c { x with word := v, state := .written })
    split
    · exact h2.trans (event_same _ _)
    · exact h2

theorem spreadTo_same (v : E) : ∀ (ps : List Nat) (acc : List Nat × SegMem T),
    Same acc.2 (SegMem.spreadTo v ps acc).2
  | [], acc => .refl _
  | p :: ps, (todo, s) => by
    unfold SegMem.spreadTo
    dsimp only
    have h := store_same s p v
    revert h
    rcases s.store p v with ⟨l, s1⟩
    intro h
    exact h.trans (spreadTo_same v ps _)

theorem spreadLoop_same (v : E) : ∀ (n : Nat) (todo : List Nat) (s : SegMem T),
    Same s (SegMem.spreadLoop v n todo s)
  | 0, _, s => .refl s
  | _ + 1, [], s => .refl s
  | n + 1, c :: todo, s => by
    unfold SegMem.spreadLoop
    dsimp only
    have h := spreadTo_same v (s.seg.links c) (todo, { s with seg.links := setAt s.seg.links c [] })
    revert h
    rcases SegMem.spreadTo v (s.seg.links c) (todo, { s with seg.links := setAt s.seg.links c [] }) with
      ⟨todo', s1⟩
    intro h
    exact (Same.of_eq rfl rfl rfl rfl rfl rfl).trans (h.trans (spreadLoop_same v n todo' s1))

theorem spread_same (s : SegMem T) (c : Nat) (v : E) : Same s (s.spread c v) :=
  spreadLoop_same v _ _ s

theorem linkTo_same (s : SegMem T) (x y : Nat) : Same s (s.linkTo x y) := by
  unfold SegMem.linkTo
  dsimp only
  have h := (ensure_same s x).trans (slot_same (s.ensure x) x)
  revert h
  rcases (s.ensure x).slot x with ⟨cx, s1⟩
  intro h
  dsimp only
  refine h.trans (Same.trans ?_ (.of_eq rfl rfl rfl rfl rfl rfl))
  split
  · exact setSlot_same _ _ _
  · exact .refl _

theorem link_same (s : SegMem T) (a b : Nat) : Same s (s.link a b) :=
  (linkTo_same s a b).trans (linkTo_same _ b a)

theorem put_same (s : SegMem T) (c : Nat) (v : E) : Same s (s.put c v) := by
  unfold SegMem.put
  dsimp only
  have h := (ensure_same s c).trans (store_same (s.ensure c) c v)
  revert h
  rcases (s.ensure c).store c v with ⟨l, s1⟩
  intro h
  dsimp only
  split
  · exact h.trans (spread_same _ _ _)
  · exact h

theorem derefCell_same (s : SegMem T) (a2 a3 : Nat) : Same s (s.derefCell a2 a3) := by
  unfold SegMem.derefCell
  dsimp only
  generalize hs : (if (!(s.own a2 && s.own a3)) = true then s.event (.link a2 a3) else s) = s0
  have h0 : Same s s0 := by
    subst hs; split
    · exact event_same _ _
    · exact .refl _
  have h1 := h0.trans (slot_same s0 a2)
  revert h1
  rcases s0.slot a2 with ⟨c2, s1⟩
  intro h1
  have h2 := h1.trans (slot_same s1 a3)
  revert h2
  rcases s1.slot a3 with ⟨c3, s2⟩
  intro h2
  dsimp only
  split
  · exact h2.trans (put_same _ _ _)
  · split
    · exact h2.trans (put_same _ _ _)
    · exact h2.trans (link_same _ _ _)

/-! ## `bump`, `read` and `row` -/

theorem over_isSome (s : SegMem T) (c : Nat) : ((s.over c).2.seg.overlay c).isSome := by
  unfold SegMem.over
  dsimp only
  generalize (if s.foreign c = true then s.abandon else s) = s1
  cases ho : s1.seg.overlay c with
  | none => simp [setAt]
  | some o => simp [ho]

theorem slot_isSome (s : SegMem T) (c : Nat) (h : s.own c = false) :
    ((s.slot c).2.seg.overlay c).isSome := by
  unfold SegMem.slot
  rw [h]
  exact over_isSome s c

/-- `bump` counts one more place, and a cell not its own goes to the pending counts with the place
before it, entered in the overlay. -/
theorem bump_w {b : Nat} (s : SegMem T) (c : Nat) (h : W b s) : W (b + 1) (s.bump c).2 := by
  unfold SegMem.bump
  dsimp only
  have h1 := (ensure_same s c).trans (slot_same (s.ensure c) c)
  have hin := slot_isSome (s.ensure c) c
  revert h1 hin
  rcases (s.ensure c).slot c with ⟨x, s1⟩
  intro h1 hin
  dsimp only
  have h2 := h1.trans (setSlot_same s1 c { x with count := x.count + 1 })
  have hin2 : (s.ensure c).own c = false →
      ((s1.setSlot c { x with count := x.count + 1 }).seg.overlay c).isSome :=
    fun ho ↦ (setSlot_same s1 c _).2.2.2.2.1 c (hin ho)
  obtain ⟨⟨hf, hp, hk⟩, hn⟩ := h2.w h
  split
  · exact ⟨⟨hf, fun q hq ↦ ⟨Nat.lt_add_one_of_lt (hp q hq).1, (hp q hq).2⟩, hk⟩,
      Nat.add_le_add_right hn 1⟩
  · rename_i ho
    refine ⟨⟨hf, fun q hq ↦ ?_, hk⟩, Nat.add_le_add_right hn 1⟩
    rcases Array.mem_push.1 hq with hq | rfl
    · exact ⟨Nat.lt_add_one_of_lt (hp q hq).1, (hp q hq).2⟩
    · exact ⟨Nat.lt_add_one _, hin2 (Bool.eq_false_iff.2 ho)⟩

theorem read_w {b : Nat} (s : SegMem T) (c : Nat) (h : W b s) : W (b + 1) (s.read c).2.2 := by
  unfold SegMem.read
  dsimp only
  have h1 := (ensure_same s c).trans (slot_same (s.ensure c) c)
  revert h1
  rcases (s.ensure c).slot c with ⟨x, s1⟩
  intro h1
  dsimp only
  have h2 : W b (if x.state ≠ .written then s1.abandon else s1) := by
    split
    · exact (h1.trans (abandon_same _)).w h
    · exact h1.w h
  have h3 := bump_w _ c h2
  revert h3
  rcases (if x.state ≠ .written then s1.abandon else s1).bump c with ⟨n, s2⟩
  intro h3
  exact h3

theorem row_fixups_mem {s : SegMem T} {t : Nat} {f : Fixup} (h : f ∈ (s.row t).seg.fixups) :
    f ∈ s.seg.fixups ∨ ∃ q ∈ s.seg.pending, f = ⟨t, s.seg.rows t, q.1, q.2⟩ := by
  simp only [SegMem.row, Array.mem_append, Array.mem_map] at h
  rcases h with h | ⟨⟨a, k⟩, hq, rfl⟩
  · exact .inl h
  · exact .inr ⟨(a, k), hq, rfl⟩

theorem row_rows_ge (s : SegMem T) (t k : Nat) : s.seg.rows k ≤ (s.row t).seg.rows k := by
  show s.seg.rows k ≤ (if k = t then s.seg.rows t + 1 else s.seg.rows k)
  split
  · rename_i h
    subst h
    exact Nat.le_add_right _ 1
  · exact Nat.le_refl _

theorem row_lt (s : SegMem T) (t : Nat) : s.seg.rows t < (s.row t).seg.rows t := by
  show s.seg.rows t < (if t = t then s.seg.rows t + 1 else s.seg.rows t)
  simp

/-- `row t` turns the pending counts into fixups of table `t`'s next row: they pass when `t` is one
of the six tables and every place counted is within its rows' counts. -/
theorem row_w {b t : Nat} (s : SegMem T) (ht : t < 6) (hb : ∀ i < b, fieldBound t i) (h : W b s) :
    W 0 (s.row t) := by
  obtain ⟨⟨hf, hp, hk⟩, hn⟩ := h
  refine ⟨⟨fun f hm ↦ ?_, fun q hm ↦ (Array.not_mem_empty q hm).elim, hk⟩, Nat.le_refl 0⟩
  rcases row_fixups_mem hm with hm | ⟨q, hq, rfl⟩
  · obtain ⟨a1, a2, a3, a4⟩ := hf f hm
    exact ⟨a1, Nat.lt_of_lt_of_le a2 (row_rows_ge s t _), a3, a4⟩
  · obtain ⟨a1, a2⟩ := hp q hq
    exact ⟨ht, row_lt s t, hb _ (Nat.lt_of_lt_of_le a1 hn), a2⟩

/-- A segment's start has no fixups, no pending counts and an empty overlay. -/
theorem W_init (s : WalkState T) (p : Prediction Arg) (bs : List Nat) (c : Nat) :
    W 0 (toSegMem (segInit s p bs c)) :=
  ⟨⟨fun f h ↦ (Array.not_mem_empty f h).elim, fun q h ↦ (Array.not_mem_empty q h).elim,
    fun _ h ↦ by cases h⟩, Nat.le_refl 0⟩

section Inst

variable [GPowTable T] [SharedGPowTable T]


theorem gNote_same (s : SegMem T) (k : Nat) : Same s (s.gNote k) := by
  unfold SegMem.gNote; split
  · exact .of_eq rfl rfl rfl rfl rfl rfl
  · exact abandon_same s

omit [GPowTable T] in
theorem gGrow_same (s : SegMem T) (k : Nat) : Same s (s.gGrow k) := by
  unfold SegMem.gGrow; split
  · exact .refl s
  · exact abandon_same s

theorem gPow_same (s : SegMem T) (k : Nat) : Same s (s.gPow k).2 := by
  unfold SegMem.gPow; split
  · exact .refl s
  · exact abandon_same s

omit [GPowTable T] in
theorem gLogBelow_same (s : SegMem T) (x : K) (b : Nat) : Same s (s.gLogBelow x b).2 := by
  unfold SegMem.gLogBelow
  split
  · exact .refl s
  · split
    · exact .refl s
    · exact .of_eq rfl rfl rfl rfl rfl rfl

theorem written_same (m : SegMem T) (c : Nat) : Same m (Execute.Machine.written m c).2 := by
  show Same m (match m.observe c with | (x, s) => (x.state == Execute.CellState.written, s)).2
  have := observe_same m c
  revert this
  rcases m.observe c with ⟨x, s1⟩
  exact id

theorem get_same (m : SegMem T) (c : Nat) : Same m (Execute.Machine.get m c).2 := by
  show Same m (match m.observe c with | (x, s) => (x.word, s)).2
  have := observe_same m c
  revert this
  rcases m.observe c with ⟨x, s1⟩
  exact id


end Inst

/-! ## Over any machine: computations that keep `W b`, and those that count

The rest runs over an arbitrary machine `M` whose operations act on a family `W` as `SegMem`'s act
on `SegFix.W` (`Counts`), as `Preserve.lean` does for one property: no step can then unfold the
segment's operations. -/

section Generic

variable {M : Type}

/-- From `P`, where `x` succeeds, `Q`. -/
def Hoare {α : Type} (P : M → Prop) (x : MachineM M α) (Q : M → Prop) : Prop :=
  ∀ m a m', P m → x m = .ok (a, m') → Q m'

theorem Hoare.ofPres {W : Nat → M → Prop} {b : Nat} {α : Type} {x : MachineM M α}
    (h : PresS (W b) x) : Hoare (W b) x (W b) := h

theorem Hoare.conseq {P Q Q' : M → Prop} {α : Type} {x : MachineM M α}
    (h : Hoare P x Q) (hq : ∀ m, Q m → Q' m) : Hoare P x Q' :=
  fun m a m' hm hx ↦ hq m' (h m a m' hm hx)

theorem Hoare.throw {P Q : M → Prop} {α : Type} (e : Fault) :
    Hoare P (MonadExcept.throw e : MachineM M α) Q := by
  intro _ _ _ _ h; cases h

theorem Hoare.bind {P Q R : M → Prop} {α β : Type} {x : MachineM M α}
    {f : α → MachineM M β} (hx : Hoare P x Q) (hf : ∀ a, Hoare Q (f a) R) :
    Hoare P (x >>= f) R := by
  intro m b m' hm h
  rw [Execute.MachineM.bind_apply] at h
  cases hxm : x m with
  | error => rw [hxm] at h; cases h
  | ok p => rw [hxm] at h; exact hf p.1 p.2 b m' (hx m p.1 p.2 hm hxm) h

theorem Hoare.throw_bind {P R : M → Prop} {α β : Type} (e : Fault) (f : α → MachineM M β) :
    Hoare P ((MonadExcept.throw e : MachineM M α) >>= f) R :=
  Hoare.bind (Q := fun _ ↦ False) (Hoare.throw e) fun _ _ _ _ h _ ↦ h.elim

theorem Hoare.bind_assoc {P R : M → Prop} {α β γ : Type} {x : MachineM M α}
    {f : α → MachineM M β} {g : β → MachineM M γ}
    (h : Hoare P (x >>= fun a ↦ f a >>= g) R) : Hoare P ((x >>= f) >>= g) R := by
  intro m c m' hm hx
  rw [LawfulMonad.bind_assoc] at hx
  exact h m c m' hm hx

theorem Hoare.bind_lift {P Q : M → Prop} {α β : Type} {x : Except Fault α}
    {f : α → MachineM M β} (hf : ∀ a, x = .ok a → Hoare P (f a) Q) :
    Hoare P (MonadLiftT.monadLift x >>= f) Q := by
  intro m b m' hm h
  rw [Execute.MachineM.bind_apply, Execute.MachineM.monadLift_apply] at h
  revert h
  cases hx : x with
  | error => intro h; cases h
  | ok a => intro h; exact hf a hx m b m' hm h

/-- A lifted `mapM` over `List.range n` gives `n` results. -/
theorem Hoare.bind_lift_range {P Q : M → Prop} {α β : Type} {n : Nat}
    {g : Nat → Except Fault α} {f : List α → MachineM M β}
    (hf : ∀ a : List α, a.length = n → Hoare P (f a) Q) :
    Hoare P (MonadLiftT.monadLift ((List.range n).mapM g) >>= f) Q :=
  Hoare.bind_lift fun a ha ↦ hf a (by rw [mapM_length ha, List.length_range])

variable [Execute.Machine M]

/-- The machine's operations on the family `W`: `W b` is weaker as `b` grows; `read` and `bump`
take `W b` to `W (b + 1)`; `row t` takes `W b` to `W 0` when `t` is one of the six tables and every
place below `b` within its rows' counts; every other operation keeps `W b`. -/
structure Counts (W : Nat → M → Prop) : Prop where
  mono : ∀ {b b' : Nat} {m : M}, W b m → b ≤ b' → W b' m
  ensure : ∀ {b : Nat} (m : M) c, W b m → W b (Execute.Machine.ensure m c)
  written : ∀ {b : Nat} (m : M) c, W b m → W b (Execute.Machine.written m c).2
  get : ∀ {b : Nat} (m : M) c, W b m → W b (Execute.Machine.get m c).2
  put : ∀ {b : Nat} (m : M) c v m', W b m → Execute.Machine.put m c v = .ok m' → W b m'
  derefCell : ∀ {b : Nat} (m : M) a2 a3 m', W b m → Execute.Machine.derefCell m a2 a3 = .ok m' → W b m'
  gNote : ∀ {b : Nat} (m : M) k, W b m → W b (Execute.Machine.gNote m k)
  gGrow : ∀ {b : Nat} (m : M) k, W b m → W b (Execute.Machine.gGrow m k)
  gPow : ∀ {b : Nat} (m : M) k, W b m → W b (Execute.Machine.gPow m k).2
  gLogBelow : ∀ {b : Nat} (m : M) x bnd, W b m → W b (Execute.Machine.gLogBelow m x bnd).2
  read : ∀ {b : Nat} (m : M) c, W b m → W (b + 1) (Execute.Machine.read m c).2.2
  bump : ∀ {b : Nat} (m : M) c, W b m → W (b + 1) (Execute.Machine.bump m c).2
  row : ∀ {b t : Nat} (m : M), t < 6 → (∀ i < b, fieldBound t i) → W b m → W 0 (Execute.Machine.row m t)

omit [Execute.Machine M] in
/-- A primitive's step, as `Prod.snd` of its result. -/
private theorem snd_eq {α : Type} {m' : M} {a : α} {p : α × M}
    (h : (Except.ok p : Except Fault _) = .ok (a, m')) : m' = p.2 :=
  (congrArg Prod.snd (Except.ok.inj h)).symm

variable {W : Nat → M → Prop} (hW : Counts W)
include hW

theorem w_ensureS (c : Nat) {b : Nat} : PresS (W b) (ensureS c : MachineM M Unit) := by
  intro m _ m' hm h; rw [snd_eq h]; exact hW.ensure m c hm
theorem w_writtenS (c : Nat) {b : Nat} : PresS (W b) (writtenS c : MachineM M Bool) := by
  intro m _ m' hm h; rw [snd_eq h]; exact hW.written m c hm
theorem w_getS (c : Nat) {b : Nat} : PresS (W b) (getS c : MachineM M E) := by
  intro m _ m' hm h; rw [snd_eq h]; exact hW.get m c hm
theorem w_putS (c : Nat) (v : E) {b : Nat} : PresS (W b) (putS c v : MachineM M Unit) := by
  intro m _ m' hm h
  simp only [Execute.Machine.putS] at h
  rcases hp : Execute.Machine.put m c v with _ | m1
  · rw [hp] at h; cases h
  · rw [hp] at h; rw [snd_eq h]; exact hW.put m c v m1 hm hp
theorem w_derefCellS (a2 a3 : Nat) {b : Nat} :
    PresS (W b) (derefCellS a2 a3 : MachineM M Unit) := by
  intro m _ m' hm h
  simp only [Execute.Machine.derefCellS] at h
  rcases hp : Execute.Machine.derefCell m a2 a3 with _ | m1
  · rw [hp] at h; cases h
  · rw [hp] at h; rw [snd_eq h]; exact hW.derefCell m a2 a3 m1 hm hp
theorem w_gNoteS (k : Nat) {b : Nat} : PresS (W b) (gNoteS k : MachineM M Unit) := by
  intro m _ m' hm h; rw [snd_eq h]; exact hW.gNote m k hm
theorem w_gGrowS (k : Nat) {b : Nat} : PresS (W b) (gGrowS k : MachineM M Unit) := by
  intro m _ m' hm h; rw [snd_eq h]; exact hW.gGrow m k hm
theorem w_gPowS (k : Nat) {b : Nat} : PresS (W b) (gPowS k : MachineM M K) := by
  intro m _ m' hm h; rw [snd_eq h]; exact hW.gPow m k hm
theorem w_gNotePowS (k : Nat) {b : Nat} : PresS (W b) (gNotePowS k : MachineM M K) := by
  intro m _ m' hm h; rw [snd_eq h]; exact hW.gPow _ k (hW.gNote m k hm)
theorem w_gGrowPowS (k : Nat) {b : Nat} : PresS (W b) (gGrowPowS k : MachineM M K) := by
  intro m _ m' hm h; rw [snd_eq h]; exact hW.gPow _ k (hW.gGrow m k hm)
theorem w_gLogBelowS (x : K) (bnd : Nat) {b : Nat} :
    PresS (W b) (gLogBelowS x bnd : MachineM M (Option Nat)) := by
  intro m _ m' hm h; rw [snd_eq h]; exact hW.gLogBelow m x bnd hm

theorem h_readS (c : Nat) {b : Nat} : Hoare (W b) (readS c : MachineM M E) (W (b + 1)) := by
  intro m _ m' hm h; rw [snd_eq h]; exact hW.read m c hm
theorem h_bumpS (c : Nat) {b : Nat} : Hoare (W b) (bumpS c : MachineM M Unit) (W (b + 1)) := by
  intro m _ m' hm h; rw [snd_eq h]; exact hW.bump m c hm
theorem h_putCountedS (c : Nat) (v : E) {b : Nat} :
    Hoare (W b) (putCountedS c v : MachineM M Unit) (W (b + 1)) := by
  unfold putCountedS
  exact Hoare.bind (Hoare.ofPres (w_putS hW c v)) fun _ ↦ h_bumpS hW c
theorem h_rowS {t b : Nat} (ht : t < 6) (hb : ∀ i < b, fieldBound t i) :
    Hoare (W b) (rowS t : MachineM M Unit) (W 0) := by
  intro m _ m' hm h; rw [snd_eq h]; exact hW.row m ht hb hm

/-- A loop whose every pass counts one place counts as many as it has passes. -/
theorem h_forM {γ : Type} {f : γ → MachineM M PUnit}
    (hf : ∀ a (b : Nat), Hoare (W b) (f a) (W (b + 1))) :
    ∀ (l : List γ) (b : Nat), Hoare (W b) (l.forM f) (W (b + l.length))
  | [], _ => Hoare.conseq (Hoare.ofPres (Execute.PresS.pure _)) fun _ hm ↦
      hW.mono hm (Nat.le_add_right _ _)
  | a :: l, b => Hoare.bind (hf a b) fun _ ↦
      Hoare.conseq (h_forM hf l (b + 1)) fun _ hm ↦ hW.mono hm (by rw [List.length_cons]; omega)

/-! ## The hints count nothing -/

/-- One step of `fix_pres`: a primitive, a combinator, or a split. -/
local syntax "fstep" : tactic

set_option hygiene false in
local macro_rules | `(tactic| fstep) => `(tactic| first
  | split
  | dsimp only
  | with_reducible exact Execute.PresS.pure _ | with_reducible exact Execute.PresS.throw _
  | with_reducible exact Execute.PresS.lift _
  | with_reducible exact w_ensureS hW _ | with_reducible exact w_writtenS hW _
  | with_reducible exact w_getS hW _ | with_reducible exact w_putS hW _ _
  | with_reducible exact w_derefCellS hW _ _
  | with_reducible exact w_gNoteS hW _ | with_reducible exact w_gGrowS hW _
  | with_reducible exact w_gNotePowS hW _ | with_reducible exact w_gGrowPowS hW _
  | with_reducible exact w_gPowS hW _ | with_reducible exact w_gLogBelowS hW _ _
  | with_reducible refine Execute.PresS.bind ?_ fun _ ↦ ?_
  | with_reducible refine Execute.PresS.map ?_
  | with_reducible refine Execute.PresS.discard ?_
  | with_reducible refine Execute.PresS.forM (fun _ ↦ ?_) _
  | with_reducible refine Execute.PresS.foldlM (fun _ _ ↦ ?_) _ _
  | with_reducible refine Execute.PresS.mapM (fun _ ↦ ?_) _)

/-- Close a goal `PresS (W b) x` by `x`'s structure, or a goal `Hoare` once its rules are in. -/
local macro "fix_pres" : tactic => `(tactic| repeat' fstep)

theorem w_gLogOrS (x : K) (bnd : Nat) (f : Fault) {b : Nat} :
    PresS (W b) (gLogOrS x bnd f : MachineM M Nat) := by
  unfold gLogOrS; fix_pres

set_option hygiene false in
local macro_rules | `(tactic| fstep) => `(tactic| with_reducible exact w_gLogOrS hW _ _ _)

theorem w_heapBaseS (c : Nat) {b : Nat} : PresS (W b) (heapBaseS c : MachineM M Nat) := by
  unfold heapBaseS; fix_pres

set_option hygiene false in
local macro_rules | `(tactic| fstep) => `(tactic| with_reducible exact w_heapBaseS hW _)

theorem w_bitsBaseS (fp : Nat) (d : Exec.BitsDest) (len : Nat) {b : Nat} :
    PresS (W b) (bitsBaseS fp d len : MachineM M Nat) := by
  unfold bitsBaseS; fix_pres

theorem w_putRunS (base : Nat) (vs : List E) {b : Nat} :
    PresS (W b) (putRunS base vs : MachineM M Unit) := by
  unfold putRunS; fix_pres

theorem w_putEachS (base n : Nat) (f : Nat → E) {b : Nat} :
    PresS (W b) (putEachS base n f : MachineM M Unit) := by
  unfold putEachS; fix_pres

theorem w_allocateS (r : Run) (ptr size : Nat) {b : Nat} :
    PresS (W b) (allocateS r ptr size : MachineM M Run) := by
  unfold allocateS; fix_pres

theorem w_log2CeilWordS (base nbits : Nat) {b : Nat} :
    PresS (W b) (log2CeilWordS base nbits : MachineM M Nat) := by
  unfold log2CeilWordS; fix_pres

set_option hygiene false in
local macro_rules | `(tactic| fstep) => `(tactic| first
  | with_reducible exact w_bitsBaseS hW _ _ _ | with_reducible exact w_putRunS hW _ _
  | with_reducible exact w_putEachS hW _ _ _ | with_reducible exact w_allocateS hW _ _ _
  | with_reducible exact w_log2CeilWordS hW _ _)

/-! One lemma a hint, each within its own heartbeats. -/

theorem w_rh_frameAddress (r : Run) (o sid : Nat) {b : Nat} :
    PresS (W b) (runHintS r (.frameAddress o) sid : MachineM M Run) := by
  unfold runHintS; fix_pres
theorem w_rh_allocFrames (r : Run) (ptr size stop : Nat) (si : K) (tail sid : Nat) {b : Nat} :
    PresS (W b) (runHintS r (.allocFrames ptr size stop si tail) sid : MachineM M Run) := by
  unfold runHintS; fix_pres
theorem w_rh_alloc (r : Run) (ptr size sid : Nat) {b : Nat} :
    PresS (W b) (runHintS r (.alloc ptr size) sid : MachineM M Run) := by
  unfold runHintS; fix_pres
theorem w_rh_allocDyn (r : Run) (ptr size sid : Nat) {b : Nat} :
    PresS (W b) (runHintS r (.allocDyn ptr size) sid : MachineM M Run) := by
  unfold runHintS; fix_pres
theorem w_rh_allocArm (r : Run) (ptr sel : Nat) (sizes : List Nat) (sid : Nat) {b : Nat} :
    PresS (W b) (runHintS r (.allocArm ptr sel sizes) sid : MachineM M Run) := by
  unfold runHintS; fix_pres
theorem w_rh_cellAddress (r : Run) (ptr cell sid : Nat) {b : Nat} :
    PresS (W b) (runHintS r (.cellAddress ptr cell) sid : MachineM M Run) := by
  unfold runHintS; fix_pres
theorem w_rh_witnessStack (r : Run) (name : String) (base len sid : Nat) {b : Nat} :
    PresS (W b) (runHintS r (.witnessStack name base len) sid : MachineM M Run) := by
  unfold runHintS; fix_pres
theorem w_rh_witnessHeap (r : Run) (name : String) (ptr lo len sid : Nat) {b : Nat} :
    PresS (W b) (runHintS r (.witnessHeap name ptr lo len) sid : MachineM M Run) := by
  unfold runHintS; fix_pres
theorem w_rh_log2Ceil (r : Run) (bits : Exec.BitsDest) (dst nbits floor sid : Nat) {b : Nat} :
    PresS (W b) (runHintS r (.log2Ceil bits dst nbits floor) sid : MachineM M Run) := by
  unfold runHintS; fix_pres
theorem w_rh_bitDecompose (r : Run) (value : Nat) (bits : Exec.BitsDest) (nbits sid : Nat) {b : Nat} :
    PresS (W b) (runHintS r (.bitDecompose value bits nbits) sid : MachineM M Run) := by
  unfold runHintS; fix_pres
theorem w_rh_bitDecomposeExp (r : Run) (value : Nat) (bits : Exec.BitsDest) (nbits sid : Nat)
    {b : Nat} :
    PresS (W b) (runHintS r (.bitDecomposeExp value bits nbits) sid : MachineM M Run) := by
  unfold runHintS; fix_pres
theorem w_rh_digitDecomposeExp (r : Run) (value : Nat) (dst : Exec.BitsDest)
    (nbits ndigits digitBits start : Nat) (startCell : Option Nat) (sid : Nat) {b : Nat} :
    PresS (W b) (runHintS r (.digitDecomposeExp value dst nbits ndigits digitBits start startCell) sid :
      MachineM M Run) := by
  unfold runHintS; fix_pres
theorem w_rh_windowsExp (r : Run) (value : Nat) (dest : Exec.BitsDest) (pos start width count sid : Nat)
    {b : Nat} :
    PresS (W b) (runHintS r (.windowsExp value dest pos start width count) sid :
      MachineM M Run) := by
  unfold runHintS; fix_pres
theorem w_rh_fieldLimbs (r : Run) (value base len sid : Nat) {b : Nat} :
    PresS (W b) (runHintS r (.fieldLimbs value base len) sid : MachineM M Run) := by
  unfold runHintS; fix_pres
theorem w_rh_inverse (r : Run) (value dst sid : Nat) {b : Nat} :
    PresS (W b) (runHintS r (.inverse value dst) sid : MachineM M Run) := by
  unfold runHintS; fix_pres
theorem w_rh_print (r : Run) (cell sid : Nat) {b : Nat} :
    PresS (W b) (runHintS r (.print cell) sid : MachineM M Run) := by
  unfold runHintS; fix_pres

theorem w_runHintS (r : Run) (h : RHint) (sid : Nat) {b : Nat} :
    PresS (W b) (runHintS r h sid : MachineM M Run) := by
  cases h
  · exact w_rh_frameAddress hW _ _ _
  · exact w_rh_allocFrames hW _ _ _ _ _ _ _
  · exact w_rh_alloc hW _ _ _ _
  · exact w_rh_allocDyn hW _ _ _ _
  · exact w_rh_allocArm hW _ _ _ _ _
  · exact w_rh_cellAddress hW _ _ _ _
  · exact w_rh_witnessStack hW _ _ _ _ _
  · exact w_rh_witnessHeap hW _ _ _ _ _ _
  · exact w_rh_log2Ceil hW _ _ _ _ _ _
  · exact w_rh_bitDecompose hW _ _ _ _ _
  · exact w_rh_bitDecomposeExp hW _ _ _ _ _
  · exact w_rh_digitDecomposeExp hW _ _ _ _ _ _ _ _ _
  · exact w_rh_windowsExp hW _ _ _ _ _ _ _ _
  · exact w_rh_fieldLimbs hW _ _ _ _ _
  · exact w_rh_inverse hW _ _ _ _
  · exact w_rh_print hW _ _ _

/-! ## An instruction counts at most its row's counts, then the row -/

/-- A row's side goal: a count's place within the row's counts. -/
local macro "field_ok" : tactic => `(tactic| first
  | exact fieldBound_two
  | exact fieldBound_five (by omega)
  | exact fieldBound_lt3 (by omega) (by omega) (by omega))

/-- A row's table is one of the six. -/
local macro "row_lt" : tactic => `(tactic| first | omega | (split <;> omega))

/-- Every place counted is within the row's counts. -/
local macro "row_field" : tactic => `(tactic| first | field_ok | (split <;> field_ok))

set_option hygiene false in
local macro_rules | `(tactic| fstep) => `(tactic| first
  | with_reducible refine Hoare.bind (h_readS hW _) fun _ ↦ ?_
  | with_reducible refine Hoare.bind (h_bumpS hW _) fun _ ↦ ?_
  | with_reducible refine Hoare.bind (h_putCountedS hW _ _) fun _ ↦ ?_
  | with_reducible refine Hoare.bind (h_rowS hW (by row_lt) (fun _ _ ↦ by row_field)) fun _ ↦ ?_
  | with_reducible exact Hoare.throw _
  | with_reducible exact Hoare.throw_bind _ _
  | with_reducible refine Hoare.bind_lift_range fun _ _ ↦ ?_
  | with_reducible refine Hoare.bind_lift fun _ _ ↦ ?_
  | with_reducible refine Hoare.bind_assoc ?_
  | with_reducible refine Hoare.bind (Hoare.ofPres ?_) fun _ ↦ ?_
  | with_reducible exact Hoare.ofPres (Execute.PresS.pure _)
  | dsimp only
  | split)

theorem h_keccakReadsS : ∀ (cs : List Nat) (b : Nat),
    Hoare (W b) (keccakReadsS cs : MachineM M (List (K × K))) (W (b + cs.length))
  | [], _ => Hoare.conseq (Hoare.ofPres (Execute.PresS.pure _)) fun _ hm ↦
      hW.mono hm (Nat.le_add_right _ _)
  | c :: cs, b => by
    have ih := h_keccakReadsS cs (b + 1)
    unfold keccakReadsS
    refine Hoare.conseq (Q := W (b + 1 + cs.length)) ?_ fun _ hm ↦
      hW.mono hm (by rw [List.length_cons]; omega)
    repeat' (first | with_reducible refine Hoare.bind ih fun _ ↦ ?_ | fstep)

theorem h_keccakWriteS (base : Nat) (flags : KeccakFlags) (output : KeccakState) (b : Nat) :
    Hoare (W b) (keccakWriteS base flags output : MachineM M Unit)
      (W (b + flags.written)) := by
  unfold keccakWriteS
  split
  · refine Hoare.bind_lift_range fun _ _ ↦ ?_
    refine Hoare.bind (Hoare.ofPres ?_) fun _ ↦ ?_
    · fix_pres
    refine Hoare.conseq (h_forM hW (fun x _ ↦ ?_) _ b) fun _ hm ↦ hW.mono hm ?_
    · rcases x with ⟨a, w0, w1⟩
      exact h_putCountedS hW a _
    · rw [List.length_zip]
      omega
  · refine Hoare.conseq (h_forM hW (fun _ _ ↦ ?_) _ b) fun _ hm ↦ hW.mono hm (by simp)
    exact Hoare.bind_lift fun a _ ↦ h_putCountedS hW a _

theorem h_runArith_true (r : Run) (a b c : Nat) :
    Hoare (W 0) (runArithS true r a b c : MachineM M Run) (W 0) := by
  unfold runArithS; fix_pres

theorem h_runArith_false (r : Run) (a b c : Nat) :
    Hoare (W 0) (runArithS false r a b c : MachineM M Run) (W 0) := by
  unfold runArithS; fix_pres

theorem h_runArithS (isXor : Bool) (r : Run) (a b c : Nat) :
    Hoare (W 0) (runArithS isXor r a b c : MachineM M Run) (W 0) := by
  cases isXor
  · exact h_runArith_false hW r a b c
  · exact h_runArith_true hW r a b c

set_option hygiene false in
local macro_rules | `(tactic| fstep) => `(tactic| first
  | with_reducible refine Hoare.bind (h_keccakReadsS hW _ _) fun _ ↦ ?_
  | with_reducible refine Hoare.bind (h_keccakWriteS hW _ _ _ _) fun _ ↦ ?_)

/-! One lemma an instruction, each within its own heartbeats. -/

theorem h_op_xor (plan : Plan) (ks : Array KeccakState) (r : Run) (a b c : Nat) :
    Hoare (W 0) (runOpS plan ks r (.xor a b c) : MachineM M (Run × Array KeccakState))
      (W 0) := by
  unfold runOpS
  exact Hoare.bind (h_runArithS hW true r a b c) fun _ ↦ Hoare.ofPres (Execute.PresS.pure _)

theorem h_op_mul (plan : Plan) (ks : Array KeccakState) (r : Run) (a b c : Nat) :
    Hoare (W 0) (runOpS plan ks r (.mul a b c) : MachineM M (Run × Array KeccakState))
      (W 0) := by
  unfold runOpS
  exact Hoare.bind (h_runArithS hW false r a b c) fun _ ↦ Hoare.ofPres (Execute.PresS.pure _)

theorem h_op_set (plan : Plan) (ks : Array KeccakState) (r : Run) (o : Nat) (k : E) :
    Hoare (W 0) (runOpS plan ks r (.set o k) : MachineM M (Run × Array KeccakState))
      (W 0) := by
  unfold runOpS; fix_pres

theorem h_op_deref (plan : Plan) (ks : Array KeccakState) (r : Run) (o1 o2 o3 : Nat)
    (mode : DerefMode) :
    Hoare (W 0) (runOpS plan ks r (.deref o1 o2 o3 mode) :
      MachineM M (Run × Array KeccakState)) (W 0) := by
  unfold runOpS; fix_pres

theorem h_op_jump (plan : Plan) (ks : Array KeccakState) (r : Run) (oc od of : Nat) :
    Hoare (W 0) (runOpS plan ks r (.jump oc od of) : MachineM M (Run × Array KeccakState))
      (W 0) := by
  unfold runOpS; fix_pres

/-- `KECCAK`: seventeen reads and at most thirteen counted puts. Its input (`keccakInputOf`) is
generalized, so that no step evaluates it or the permutation. -/
theorem h_op_keccak (plan : Plan) (ks : Array KeccakState) (r : Run) (m : Vector Nat 4)
    (tail b8 cap out : Nat) (x : Vector Nat 2) (flags : KeccakFlags) :
    Hoare (W 0) (runOpS plan ks r (.keccak m tail b8 cap out x flags) :
      MachineM M (Run × Array KeccakState)) (W 0) := by
  have _hw := written_le flags
  unfold runOpS
  refine Hoare.bind_lift_range fun cells _ ↦ ?_
  refine Hoare.bind (h_keccakReadsS hW cells 0) fun reads ↦ ?_
  generalize keccakInputOf flags reads = o
  cases o with
  | none => exact Hoare.throw _
  | some _ => fix_pres

/-- **An instruction keeps `W 0`**: it counts at most as many places as its row has counts before
the row, which starts over. -/
theorem h_runOpS (plan : Plan) (ks : Array KeccakState) (r : Run) (op : Op) :
    Hoare (W 0) (runOpS plan ks r op : MachineM M (Run × Array KeccakState)) (W 0) := by
  cases op
  · exact h_op_xor hW _ _ _ _ _ _
  · exact h_op_mul hW _ _ _ _ _ _
  · exact h_op_set hW _ _ _ _ _
  · exact h_op_deref hW _ _ _ _ _ _ _
  · exact h_op_jump hW _ _ _ _ _ _
  · exact h_op_keccak hW _ _ _ _ _ _ _ _ _ _

theorem h_stepAtS (plan : Plan) (ks : Array KeccakState) (r : Run) :
    Hoare (W 0) (stepAtS plan ks r : MachineM M (Run × Array KeccakState)) (W 0) := by
  unfold stepAtS
  refine Hoare.bind (Hoare.ofPres ?_) fun _ ↦ ?_
  · exact Execute.PresS.foldlM (fun _ _ ↦ w_runHintS hW _ _ _) _ _
  exact Hoare.bind (Hoare.ofPres (w_gGrowS hW _)) fun _ ↦ h_runOpS hW _ _ _ _

theorem walkStepM_w {plan : Plan} {ks : Array KeccakState} {m : M} {r : Run}
    {y : M × Run × Array KeccakState} (hm : W 0 m) (hy : walkStepM plan ks m r = .ok y) :
    W 0 y.1 := by
  unfold walkStepM at hy
  split at hy
  · cases hy
  · split at hy
    · cases hy
    · rename_i r' ks' m' heq
      cases hy
      exact h_stepAtS hW plan ks r m _ m' hm heq

end Generic

variable [GPowTable T] [SharedGPowTable T]

/-- `SegMem`'s operations act on `W` as `Counts` asks. -/
theorem counts : Counts (M := SegMem T) W where
  mono h hb := h.mono hb
  ensure m c h := (ensure_same m c).w h
  written m c h := (written_same m c).w h
  get m c h := (get_same m c).w h
  put m c v m' h e := by cases e; exact (put_same m c v).w h
  derefCell m a2 a3 m' h e := by cases e; exact (derefCell_same m a2 a3).w h
  gNote m k h := (gNote_same m k).w h
  gGrow m k h := (gGrow_same m k).w h
  gPow m k h := (gPow_same m k).w h
  gLogBelow m x bnd h := (gLogBelow_same m x bnd).w h
  read m c h := read_w m c h
  bump m c h := bump_w m c h
  row m ht hb h := row_w m ht hb h

/-- `W 0` is kept to a segment's walk's end. -/
theorem segWalk_w {plan : Plan} {stop : Stop} {x y : WalkState T × SegOut} {b : Bool}
    (h : Walk (segInterp (T := T) plan) stop x (.ok (b, y))) (hx : W 0 (toSegMem x)) :
    W 0 (toSegMem y) := by
  generalize hr : (Except.ok (b, y) : Except ExecError (Bool × (WalkState T × SegOut))) = r at h
  induction h with
  | halt => cases hr; exact hx
  | fault => cases hr
  | stopped => cases hr; exact hx
  | fail => cases hr
  | next _ _ hst _ ih =>
    obtain ⟨y', hw, hz, -⟩ := segStep_eq hst
    exact ih (hz ▸ walkStepM_w counts hx hw) hr

end SegFix

variable {T : Type} [GPowTable T] [SharedGPowTable T]

/-- **A segment's walk from its start ends with well-formed fixups.** -/
theorem segWalk_fixOk {plan : Plan} {stop : Stop} {s : WalkState T} {p : Prediction Arg}
    {bs : List Nat} {c : Nat} {b : Bool} {y : WalkState T × SegOut}
    (h : Walk (segInterp (T := T) plan) stop (segInit s p bs c) (.ok (b, y))) :
    FixupsOk y.2.2.1 := by
  obtain ⟨⟨hf, -⟩, -⟩ := SegFix.segWalk_w h (SegFix.W_init s p bs c)
  intro i hi
  exact hf _ (Array.getElem_mem hi)

/-- **A segment's result has well-formed fixups**, in the form `SegRan.fixups` consumes. -/
theorem segOut_fixOk {plan : Plan} {stop : Stop} {s : WalkState T} {p : Prediction Arg}
    {bs : List Nat} {c : Nat} {r : Except ExecError (Bool × (WalkState T × SegOut))}
    (hw : Walk (segMachine (T := T) plan).interp stop ((segMachine plan).init s p bs c) r)
    {g : SegOut} (hg : (segOut (segMachine plan) r).map (·.2) = some g) : FixupsOk g.2.1 := by
  rcases ho : segOut (segMachine plan) r with _ | ⟨s', g'⟩
  · rw [ho] at hg; cases hg
  · rw [ho] at hg
    cases hg
    obtain ⟨rfl, -⟩ := segOut_some ho
    exact segWalk_fixOk hw

/-- **A segment's walk from its start ends with its overlay's cells listed** (`Segment.overlayKeys`). -/
theorem segWalk_overKeys {plan : Plan} {stop : Stop} {s : WalkState T} {p : Prediction Arg}
    {bs : List Nat} {c : Nat} {b : Bool} {y : WalkState T × SegOut}
    (h : Walk (segInterp (T := T) plan) stop (segInit s p bs c) (.ok (b, y))) :
    ∀ k, (y.2.2.1.overlay k).isSome → k ∈ y.2.2.1.overlayKeys :=
  (SegFix.segWalk_w h (SegFix.W_init s p bs c)).1.2.2

end

end ProverAsm.Model.Segments
