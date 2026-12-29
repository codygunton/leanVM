module

import ProverAsm.Heavy
public import ProverAsm.Model.Segments.E3Links
public import ProverAsm.Model.Segments.ReadyOf
public import ProverAsm.Model.Segments.SegAt
public import ProverAsm.Model.Segments.EmitSim
public import ProverAsm.Model.Segments.SegEmits
public import ProverAsm.Model.Segments.SegEmitsMore

/-!
# A segment's walk does not read another segment's cells

The model runs a dispatch's segments one after another (`RunSegs`: segment `c + 1` starts from the
memory segment `c` left), the machine in any order, each from the dispatch's memory (`SegRan`: the
walk from `segInit yp p bs c`). The two agree: a segment's machine reads memory only at its own
cells and at cells below `low` or below every segment's cells (`SegMem.fresh` answers `unwritten`
for any other), and no other segment owns one of those (`owns_unique`, `parLo_le`).

- `Same A`: two segment machines that differ only in cells outside `A`; every operation gives the
  same result on both and keeps it (`same_simulates`);
- `segWalk_same`: a walk to its stop that does not give up is a walk from any such machine;
- `segWalk_total`: every walk ends (`MAX_STEPS`);
- `runSegs_some`, `runSegs_none`, `runSegs_walk`: the segments' runs from the walks from the
  dispatch's memory, and back, with the cells each segment owns;
- `segRows_same`, `runSegs_rows`: the same for the rows a segment pushes.
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover

open ProverAsm.Model.Execute (WalkState Plan Run Mem Cell CellState GPowTable LawfulGPowTable
  Machine Simulates Preserves Arms ExecError walkStepM walkStepM_sim walkStepM_pres walkStepM_steps
  maxSteps maxIndex)

/-- What a segment's machine reads of memory beside its cells. -/
public structure RestEq {T : Type} (m n : Mem T) : Prop where
  used : m.used = n.used
  pages : m.pages = n.pages
  counts : m.counts = n.counts
  g : m.g = n.g

/-- **Two segment machines that differ only in cells outside `A`**, where `A` holds the segment's own
cells and those below `low` or `parLo`. -/
public structure Same {T : Type} (A : Nat → Prop) (m n : SegMem T) : Prop where
  seg : m.seg = n.seg
  rest : RestEq m.mem n.mem
  cells : ∀ k, A k → m.mem.cells k = n.mem.cells k
  own : ∀ k, m.own k = true → A k
  low : ∀ k, ¬ (low ≤ k ∧ m.seg.parLo ≤ k) → A k

section Ops

variable {T : Type} {A : Nat → Prop} {m n : SegMem T}

public theorem RestEq.symm {m n : Mem T} (h : RestEq m n) : RestEq n m := ⟨h.used.symm, h.pages.symm, h.counts.symm, h.g.symm⟩

public theorem RestEq.trans {a b c : Mem T} (h : RestEq a b) (h' : RestEq b c) : RestEq a c :=
  ⟨h.used.trans h'.used, h.pages.trans h'.pages, h.counts.trans h'.counts, h.g.trans h'.g⟩

/-- Memories that agree but for their cells. -/
public theorem RestEq.of_cells {m n : Mem T} (h : { m with cells := n.cells } = n) : RestEq m n := by
  rw [← h]
  exact ⟨rfl, rfl, rfl, rfl⟩

namespace Same

theorem symm (h : Same A m n) : Same A n m :=
  ⟨h.seg.symm, h.rest.symm, fun k hk ↦ (h.cells k hk).symm,
    fun k hk ↦ h.own k (by simpa only [SegMem.own, h.seg] using hk),
    fun k hk ↦ h.low k (by simpa only [h.seg] using hk)⟩

theorem own_eq (h : Same A m n) (c : Nat) : m.own c = n.own c := by
  simp only [SegMem.own, h.seg]

theorem used (h : Same A m n) : m.mem.used = n.mem.used := h.rest.used

theorem pages (h : Same A m n) : m.mem.pages = n.mem.pages := h.rest.pages

theorem g (h : Same A m n) : m.mem.g = n.mem.g := h.rest.g

/-- An update of the segment that keeps its ranges. -/
theorem upd (h : Same A m n) {g g' : Segment} (e : g = g') (ho : g.own = m.seg.own)
    (hp : g.parLo = m.seg.parLo) : Same A ⟨m.mem, g⟩ ⟨n.mem, g'⟩ := by
  subst e
  exact ⟨rfl, h.rest, h.cells, fun k hk ↦ h.own k (by simpa only [SegMem.own, ho] using hk),
    fun k hk ↦ h.low k (by simpa only [hp] using hk)⟩

theorem abandon (h : Same A m n) : Same A m.abandon n.abandon :=
  h.upd (by rw [h.seg]) rfl rfl

theorem event (h : Same A m n) (e : Event) : Same A (m.event e) (n.event e) :=
  h.upd (by rw [h.seg]) rfl rfl

theorem ensure (h : Same A m n) (c : Nat) : Same A (m.ensure c) (n.ensure c) :=
  h.upd (by rw [h.seg]) rfl rfl

theorem fresh (h : Same A m n) (c : Nat) : m.fresh c = n.fresh c := by
  by_cases hA : A c
  · unfold SegMem.fresh SegMem.foreign
    rw [h.seg, h.pages, h.cells c hA]
  · have hc : Segments.low ≤ c ∧ m.seg.parLo ≤ c := by
      by_contra hc
      exact hA (h.low c hc)
    have h1 : Nat.ble Segments.low c = true := Nat.ble_eq.mpr hc.1
    have h2 : Nat.ble n.seg.parLo c = true := Nat.ble_eq.mpr (h.seg ▸ hc.2)
    simp only [SegMem.fresh, SegMem.foreign, h.seg, h1, h2, Bool.and_true, Bool.or_not_self,
      ↓reduceIte]

theorem over (h : Same A m n) (c : Nat) :
    (m.over c).1 = (n.over c).1 ∧ Same A (m.over c).2 (n.over c).2 := by
  have hf : m.foreign c = n.foreign c := by simp only [SegMem.foreign, h.seg]
  have h1 : Same A (if n.foreign c = true then m.abandon else m)
      (if n.foreign c = true then n.abandon else n) := by
    split
    · exact h.abandon
    · exact h
  unfold SegMem.over
  dsimp only
  rw [hf]
  revert h1
  generalize (if n.foreign c = true then m.abandon else m) = m1
  generalize (if n.foreign c = true then n.abandon else n) = n1
  intro h1
  have ho : m1.seg.overlay c = n1.seg.overlay c := by rw [h1.seg]
  rw [ho]
  cases n1.seg.overlay c with
  | some o => exact ⟨rfl, h1⟩
  | none =>
    dsimp only
    rw [h1.fresh c]
    exact ⟨rfl, h1.upd (by rw [h1.seg]) rfl rfl⟩

theorem slot (h : Same A m n) (c : Nat) :
    (m.slot c).1 = (n.slot c).1 ∧ Same A (m.slot c).2 (n.slot c).2 := by
  unfold SegMem.slot
  rw [h.own_eq c]
  split
  · rename_i ho
    exact ⟨h.cells c (h.own c ((h.own_eq c).trans ho)), h⟩
  · exact h.over c

theorem setSlot (h : Same A m n) (c : Nat) (x : Cell) : Same A (m.setSlot c x) (n.setSlot c x) := by
  unfold SegMem.setSlot
  rw [h.own_eq c]
  split
  · refine ⟨h.seg, ⟨h.rest.used, h.rest.pages, h.rest.counts, h.rest.g⟩, fun k hk ↦ ?_, h.own, h.low⟩
    show (if k = c then x else m.mem.cells k) = if k = c then x else n.mem.cells k
    rw [h.cells k hk]
  · exact h.upd (by rw [h.seg]) rfl rfl

theorem observe (h : Same A m n) (c : Nat) :
    (m.observe c).1 = (n.observe c).1 ∧ Same A (m.observe c).2 (n.observe c).2 := by
  have h1 := h.slot c
  unfold SegMem.observe
  dsimp only
  rw [h.own_eq c]
  generalize n.own c = o
  revert h1
  rcases m.slot c with ⟨x, m1⟩
  rcases n.slot c with ⟨y, n1⟩
  intro h1
  obtain ⟨hx, h1⟩ := h1
  dsimp only at hx h1 ⊢
  subst hx
  rw [h1.seg]
  cases x.state <;> cases o <;> dsimp only
  case linked.false =>
    split
    · exact ⟨rfl, h1.abandon⟩
    · exact ⟨rfl, h1.event _⟩
  all_goals first
    | exact ⟨rfl, h1⟩
    | exact ⟨rfl, h1.abandon⟩
    | exact ⟨rfl, h1.event _⟩

theorem store (h : Same A m n) (c : Nat) (v : E) :
    (m.store c v).1 = (n.store c v).1 ∧ Same A (m.store c v).2 (n.store c v).2 := by
  have h1 := h.slot c
  unfold SegMem.store
  dsimp only
  rw [h.own_eq c]
  revert h1
  rcases m.slot c with ⟨x, m1⟩
  rcases n.slot c with ⟨y, n1⟩
  intro h1
  obtain ⟨hx, h1⟩ := h1
  dsimp only at hx h1 ⊢
  subst hx
  split
  · exact ⟨rfl, h1.abandon⟩
  · refine ⟨rfl, ?_⟩
    dsimp only
    split
    · exact (h1.setSlot _ _).event _
    · exact h1.setSlot _ _

theorem spreadTo (v : E) : ∀ (ps todo : List Nat) {m n : SegMem T}, Same A m n →
    (SegMem.spreadTo v ps (todo, m)).1 = (SegMem.spreadTo v ps (todo, n)).1 ∧
      Same A (SegMem.spreadTo v ps (todo, m)).2 (SegMem.spreadTo v ps (todo, n)).2
  | [], _, _, _, h => ⟨rfl, h⟩
  | p :: ps, todo, m, n, h => by
    have h1 := h.store p v
    unfold SegMem.spreadTo
    dsimp only
    revert h1
    rcases m.store p v with ⟨x, m1⟩
    rcases n.store p v with ⟨y, n1⟩
    intro h1
    obtain ⟨hx, h1⟩ := h1
    dsimp only at hx h1 ⊢
    subst hx
    exact spreadTo v ps _ h1

theorem spreadLoop (v : E) : ∀ (k : Nat) (todo : List Nat) {m n : SegMem T}, Same A m n →
    Same A (SegMem.spreadLoop v k todo m) (SegMem.spreadLoop v k todo n)
  | 0, _, _, _, h => h
  | _ + 1, [], _, _, h => h
  | k + 1, c :: todo, m, n, h => by
    have h0 : Same A { m with seg.links := setAt m.seg.links c [] }
        { n with seg.links := setAt n.seg.links c [] } := h.upd (by rw [h.seg]) rfl rfl
    have h1 := spreadTo v (n.seg.links c) todo h0
    have hl : m.seg.links c = n.seg.links c := by rw [h.seg]
    unfold SegMem.spreadLoop
    dsimp only
    rw [hl]
    revert h1
    rcases SegMem.spreadTo v (n.seg.links c)
      (todo, { m with seg.links := setAt m.seg.links c [] }) with ⟨x, m1⟩
    rcases SegMem.spreadTo v (n.seg.links c)
      (todo, { n with seg.links := setAt n.seg.links c [] }) with ⟨y, n1⟩
    intro h1
    obtain ⟨hx, h1⟩ := h1
    dsimp only at hx h1 ⊢
    subst hx
    exact spreadLoop v k _ h1

theorem spread (h : Same A m n) (c : Nat) (v : E) : Same A (m.spread c v) (n.spread c v) := by
  unfold SegMem.spread
  rw [h.used, show m.seg.used = n.seg.used by rw [h.seg]]
  exact spreadLoop v _ _ h

theorem linkTo (h : Same A m n) (x y : Nat) : Same A (m.linkTo x y) (n.linkTo x y) := by
  have h1 := (h.ensure x).slot x
  unfold SegMem.linkTo
  dsimp only
  revert h1
  rcases (m.ensure x).slot x with ⟨c, m1⟩
  rcases (n.ensure x).slot x with ⟨c', n1⟩
  intro h1
  obtain ⟨hx, h1⟩ := h1
  dsimp only at hx h1 ⊢
  subst hx
  split
  · have h2 := h1.setSlot x { c with state := .linked }
    exact h2.upd (by rw [h2.seg]) rfl rfl
  · exact h1.upd (by rw [h1.seg]) rfl rfl

theorem link (h : Same A m n) (a b : Nat) : Same A (m.link a b) (n.link a b) :=
  (h.linkTo a b).linkTo b a

theorem put (h : Same A m n) (c : Nat) (v : E) : Same A (m.put c v) (n.put c v) := by
  have h1 := (h.ensure c).store c v
  unfold SegMem.put
  dsimp only
  revert h1
  rcases (m.ensure c).store c v with ⟨x, m1⟩
  rcases (n.ensure c).store c v with ⟨y, n1⟩
  intro h1
  obtain ⟨hx, h1⟩ := h1
  dsimp only at hx h1 ⊢
  subst hx
  split
  · exact h1.spread c v
  · exact h1

theorem bump (h : Same A m n) (c : Nat) :
    (m.bump c).1 = (n.bump c).1 ∧ Same A (m.bump c).2 (n.bump c).2 := by
  have h1 := (h.ensure c).slot c
  unfold SegMem.bump
  dsimp only
  rw [(h.ensure c).own_eq c]
  revert h1
  rcases (m.ensure c).slot c with ⟨x, m1⟩
  rcases (n.ensure c).slot c with ⟨y, n1⟩
  intro h1
  obtain ⟨hx, h1⟩ := h1
  dsimp only at hx h1 ⊢
  subst hx
  refine ⟨rfl, ?_⟩
  have h2 := h1.setSlot c { x with count := x.count + 1 }
  split
  · exact h2.upd (by rw [h2.seg]) rfl rfl
  · exact h2.upd (by rw [h2.seg]) rfl rfl

theorem read (h : Same A m n) (c : Nat) :
    (m.read c).1 = (n.read c).1 ∧ Same A (m.read c).2.2 (n.read c).2.2 := by
  have h1 := (h.ensure c).slot c
  unfold SegMem.read
  dsimp only
  revert h1
  rcases (m.ensure c).slot c with ⟨x, m1⟩
  rcases (n.ensure c).slot c with ⟨y, n1⟩
  intro h1
  obtain ⟨hx, h1⟩ := h1
  dsimp only at hx h1 ⊢
  subst hx
  refine ⟨rfl, ?_⟩
  split
  · exact (h1.abandon.bump c).2
  · exact (h1.bump c).2

theorem derefCell (h : Same A m n) (a b : Nat) : Same A (m.derefCell a b) (n.derefCell a b) := by
  have h0 : Same A (if (!(n.own a && n.own b)) = true then m.event (.link a b) else m)
      (if (!(n.own a && n.own b)) = true then n.event (.link a b) else n) := by
    split
    · exact h.event _
    · exact h
  unfold SegMem.derefCell
  dsimp only
  rw [h.own_eq a, h.own_eq b]
  revert h0
  generalize (if (!(n.own a && n.own b)) = true then m.event (.link a b) else m) = m0
  generalize (if (!(n.own a && n.own b)) = true then n.event (.link a b) else n) = n0
  intro h0
  have h1 := h0.slot a
  revert h1
  rcases m0.slot a with ⟨x, m1⟩
  rcases n0.slot a with ⟨x', n1⟩
  intro h1
  obtain ⟨hx, h1⟩ := h1
  dsimp only at hx h1 ⊢
  subst hx
  have h2 := h1.slot b
  revert h2
  rcases m1.slot b with ⟨y, m2⟩
  rcases n1.slot b with ⟨y', n2⟩
  intro h2
  obtain ⟨hy, h2⟩ := h2
  dsimp only at hy h2 ⊢
  subst hy
  split
  · exact h2.put _ _
  · split
    · exact h2.put _ _
    · exact h2.link _ _

theorem row (h : Same A m n) (t : Nat) : Same A (m.row t) (n.row t) :=
  h.upd (by rw [h.seg]) rfl rfl

variable [GPowTable T] [SharedGPowTable T]

theorem gNote (h : Same A m n) (k : Nat) : Same A (m.gNote k) (n.gNote k) := by
  unfold SegMem.gNote
  rw [h.g]
  split
  · exact h.upd (by rw [h.seg]) rfl rfl
  · exact h.abandon

omit [GPowTable T] in
theorem gGrow (h : Same A m n) (k : Nat) : Same A (m.gGrow k) (n.gGrow k) := by
  unfold SegMem.gGrow
  rw [h.g]
  split
  · exact h
  · exact h.abandon

theorem gPow (h : Same A m n) (k : Nat) :
    (m.gPow k).1 = (n.gPow k).1 ∧ Same A (m.gPow k).2 (n.gPow k).2 := by
  unfold SegMem.gPow
  rw [h.g]
  split
  · exact ⟨rfl, h⟩
  · exact ⟨rfl, h.abandon⟩

omit [GPowTable T] in
theorem gLogBelow (h : Same A m n) (x : K) (b : Nat) :
    (m.gLogBelow x b).1 = (n.gLogBelow x b).1 ∧ Same A (m.gLogBelow x b).2 (n.gLogBelow x b).2 := by
  have hc : m.seg.cache x = n.seg.cache x := by rw [h.seg]
  unfold SegMem.gLogBelow
  rw [h.g, hc]
  cases (SharedGPowTable.lookup n.mem.g x).or (n.seg.cache x) with
  | some k => exact ⟨rfl, h⟩
  | none =>
    dsimp only
    cases SharedGPowTable.find n.mem.g x b with
    | none => exact ⟨rfl, h⟩
    | some k => exact ⟨rfl, h.upd (by rw [h.seg]) rfl rfl⟩

end Same

/-! ## The simulation -/

variable [GPowTable T] [SharedGPowTable T]

/-- **Every operation keeps a segment that gave up so.** -/
theorem abandoned_preserves : Preserves (M := SegMem T) fun s ↦ s.seg.abandoned = true where
  ensure s c h := (SegMem.ensure_escGrows s c).ab h
  written s c h := by
    show (match s.observe c with | (x, s) => (x.state == CellState.written, s)).2.seg.abandoned = true
    have := (SegMem.observe_escGrows s c).ab h
    revert this
    rcases s.observe c with ⟨x, s1⟩
    exact id
  get s c h := by
    show (match s.observe c with | (x, s) => (x.word, s)).2.seg.abandoned = true
    have := (SegMem.observe_escGrows s c).ab h
    revert this
    rcases s.observe c with ⟨x, s1⟩
    exact id
  read s c h := (SegMem.read_escGrows s c).ab h
  put s c v m' h e := by cases e; exact (SegMem.put_escGrows s c v).ab h
  bump s c h := (SegMem.bump_escGrows s c).ab h
  derefCell s a b m' h e := by cases e; exact (SegMem.derefCell_escGrows s a b).ab h
  row s t h := (SegMem.row_escGrows s t).ab h
  gNote s k h := (SegMem.gNote_escGrows s k).ab h
  gGrow s k h := (SegMem.gGrow_escGrows s k).ab h
  gPow s k h := (SegMem.gPow_escGrows s k).ab h
  gLogBelow s x b h := (SegMem.gLogBelow_escGrows s x b).ab h

omit [GPowTable T] [SharedGPowTable T] in
/-- `Same` machines that did not give up, unless the second one did. -/
theorem Same.live {m n : SegMem T} (h : Same A m n) :
    n.seg.abandoned = true ∨ Same A m n ∧ n.seg.abandoned = false := by
  cases e : n.seg.abandoned with
  | false => exact .inr ⟨h, rfl⟩
  | true => exact .inl rfl

omit [GPowTable T] [SharedGPowTable T] in
theorem Same.live2 {α : Type} {a a' : α} {m n : SegMem T} (h : a = a' ∧ Same A m n) :
    n.seg.abandoned = true ∨ a = a' ∧ Same A m n ∧ n.seg.abandoned = false := by
  cases e : n.seg.abandoned with
  | false => exact .inr ⟨h.1, h.2, rfl⟩
  | true => exact .inl rfl

/-- **Machines that differ only outside `A` step alike.** -/
theorem same_simulates : Simulates (M := SegMem T) (N := SegMem T) (fun n ↦ n.seg.abandoned = true)
    (fun m n ↦ Same A m n ∧ n.seg.abandoned = false) where
  esc := abandoned_preserves
  ensure _ _ c h := (h.1.ensure c).live
  written m n c h := by
    have h1 := h.1.observe c
    show (match n.observe c with
      | (x, s) => (x.state == CellState.written, s)).2.seg.abandoned = true ∨
      (match m.observe c with | (x, s) => (x.state == CellState.written, s)).1 =
        (match n.observe c with | (x, s) => (x.state == CellState.written, s)).1 ∧
      Same A (match m.observe c with | (x, s) => (x.state == CellState.written, s)).2
        (match n.observe c with | (x, s) => (x.state == CellState.written, s)).2 ∧
      (match n.observe c with
        | (x, s) => (x.state == CellState.written, s)).2.seg.abandoned = false
    revert h1
    rcases m.observe c with ⟨x, m1⟩
    rcases n.observe c with ⟨y, n1⟩
    intro h1
    exact Same.live2 ⟨congrArg (fun z : Cell ↦ z.state == CellState.written) h1.1, h1.2⟩
  get m n c h := by
    have h1 := h.1.observe c
    show (match n.observe c with | (x, s) => (x.word, s)).2.seg.abandoned = true ∨
      (match m.observe c with | (x, s) => (x.word, s)).1 =
        (match n.observe c with | (x, s) => (x.word, s)).1 ∧
      Same A (match m.observe c with | (x, s) => (x.word, s)).2
        (match n.observe c with | (x, s) => (x.word, s)).2 ∧
      (match n.observe c with | (x, s) => (x.word, s)).2.seg.abandoned = false
    revert h1
    rcases m.observe c with ⟨x, m1⟩
    rcases n.observe c with ⟨y, n1⟩
    intro h1
    exact Same.live2 ⟨congrArg Cell.word h1.1, h1.2⟩
  read _ _ c h := Same.live2 (h.1.read c)
  put m n c v n' h e := by
    cases e
    exact (h.1.put c v).live.imp id fun h' ↦ ⟨_, rfl, h'⟩
  bump _ _ c h := (h.1.bump c).2.live
  derefCell m n a b n' h e := by
    cases e
    exact (h.1.derefCell a b).live.imp id fun h' ↦ ⟨_, rfl, h'⟩
  row _ _ t h := (h.1.row t).live
  gNote _ _ k h := (h.1.gNote k).live
  gGrow _ _ k h := (h.1.gGrow k).live
  gNotePow _ _ k h := Same.live2 ((h.1.gNote k).gPow k)
  gGrowPow _ _ k h := Same.live2 ((h.1.gGrow k).gPow k)
  gLogBelow _ _ x b _ h := Same.live2 (h.1.gLogBelow x b)
  abandoned _ _ h := (congrArg Segment.abandoned h.1.seg).trans h.2

/-! ## The walk -/

theorem shift_zero (r : Run) : r.shift 0 (fun _ ↦ 0) = r := by
  cases r
  simp only [Run.shift, Nat.zero_add]

/-- A segment that gave up has given up at its walk's end. -/
theorem segWalk_abandoned {plan : Plan} {stop : Stop} {x y : WalkState T × SegOut} {b : Bool}
    (h : Walk (segInterp (T := T) plan) stop x (.ok (b, y))) (hx : x.2.2.1.abandoned = true) :
    y.2.2.1.abandoned = true := by
  generalize hr : (Except.ok (b, y) : Except ExecError (Bool × (WalkState T × SegOut))) = r at h
  induction h with
  | halt => cases hr; exact hx
  | fault => cases hr
  | stopped => cases hr; exact hx
  | fail => cases hr
  | next _ _ hst _ ih =>
    obtain ⟨y', hw, hz, -⟩ := segStep_eq hst
    have h1 : y'.seg.abandoned = true := walkStepM_pres abandoned_preserves (y := _) hx hw
    exact ih (by rw [← hz] at h1; exact h1) hr

/-- **A walk to its stop that did not give up is a walk from every machine that agrees on `A`**, with
the same out, the memory it leaves agreeing on `A`. -/
public theorem segWalk_same {plan : Plan} (hsz : plan.prog.size ≤ maxIndex) {stop : Stop}
    {x y : WalkState T × SegOut} (hw : Walk (segInterp (T := T) plan) stop x (.ok (true, y)))
    (hy : y.2.2.1.abandoned = false) :
    ∀ {x' : WalkState T × SegOut}, Same A (toSegMem x') (toSegMem x) → x'.2.1 = x.2.1 →
      x'.2.2.2 = x.2.2.2 → ∃ y', Walk (segInterp plan) stop x' (.ok (true, y')) ∧
        Same A (toSegMem y') (toSegMem y) ∧ y'.2 = y.2 := by
  have hrch : ∀ {x x' : WalkState T × SegOut}, x'.2.1 = x.2.1 →
      reached (segInterp (T := T) plan) stop x' = reached (segInterp (T := T) plan) stop x := by
    intro x x' h
    cases stop <;> simp only [reached, segInterp, h]
  generalize hr : (Except.ok (true, y) : Except ExecError (Bool × (WalkState T × SegOut))) = r
    at hw
  induction hw with
  | halt => cases hr
  | fault => cases hr
  | @stopped x hh hrc =>
    cases hr
    intro x' hs h2 h3
    refine ⟨x', .stopped ?_ ((hrch h2).trans hrc), hs, Prod.ext h2 (Prod.ext hs.seg h3)⟩
    show Execute.walkHead plan x'.2.1 = _
    rw [h2]
    exact hh
  | fail => cases hr
  | @next x z res hh hrc hst hwz ih =>
    subst hr
    intro x' hs h2 h3
    have hx : x.2.2.1.abandoned = false := by
      cases e : x.2.2.1.abandoned with
      | false => rfl
      | true =>
        rw [segWalk_abandoned (.next hh hrc hst hwz) e] at hy
        cases hy
    obtain ⟨z1, hw1, hz, -⟩ := segStep_eq hst
    have hlt : 0 + x.2.1.steps < maxSteps := by
      have := (walkStepM_steps hw1).2
      omega
    rcases walkStepM_sim (same_simulates (A := A)) (d := 0) (bc := fun _ ↦ 0) (pre := #[]) hsz
      ⟨hs, hx⟩ hw1 hlt with he | ⟨m1, hm1, hr1⟩
    · subst hz
      rw [segWalk_abandoned hwz he] at hy
      cases hy
    · subst hz
      rw [shift_zero, shift_zero, Array.empty_append, Array.empty_append] at hm1
      obtain ⟨y', hwy, hsy, h2y⟩ := ih rfl (x' := ((m1.mem, x'.1.2), (z.2.1, m1.seg, z.2.2.2)))
        hr1.1 rfl rfl
      refine ⟨y', .next ?_ ((hrch h2).trans hrc) ?_ hwy, hsy, h2y⟩
      · show Execute.walkHead plan x'.2.1 = _
        rw [h2]
        exact hh
      · show Except.map _ (walkStepM plan x'.2.2.2 (toSegMem x') x'.2.1) = _
        rw [h2, h3, hm1]
        rfl

/-- **The rows of such a walk are the same from every machine that agrees on `A`.** -/
public theorem segRows_same {plan : Plan} {prog : LeanIsaProgram} (hsz : plan.prog.size ≤ maxIndex) {stop : Stop}
    {x y : WalkState T × SegOut} (hw : Walk (segInterp (T := T) plan) stop x (.ok (true, y)))
    (hy : y.2.2.1.abandoned = false) {rs : List Execute.PassRow} (hrs : SegRows plan prog stop x rs) :
    ∀ {x' : WalkState T × SegOut}, Same A (toSegMem x') (toSegMem x) → x'.2.1 = x.2.1 →
      x'.2.2.2 = x.2.2.2 → SegRows plan prog stop x' rs := by
  have hrch : ∀ {x x' : WalkState T × SegOut}, x'.2.1 = x.2.1 →
      reached (segInterp (T := T) plan) stop x' = reached (segInterp (T := T) plan) stop x := by
    intro x x' h
    cases stop <;> simp only [reached, segInterp, h]
  generalize hr : (Except.ok (true, y) : Except ExecError (Bool × (WalkState T × SegOut))) = r
    at hw
  induction hw generalizing rs with
  | halt => cases hr
  | fault => cases hr
  | fail => cases hr
  | @stopped x hh hrc =>
    intro x' _ h2 _
    cases hrs with
    | done => exact .done (.inr (.inl ((hrch h2).trans hrc)))
    | next _ hr' _ _ => rw [hrc] at hr'; cases hr'
  | @next x z res hh hrc hst hwz ih =>
    subst hr
    intro x' hs h2 h3
    cases hrs with
    | done hd =>
      rcases hd with hd | hd | ⟨e, he⟩
      · exact absurd hh hd
      · rw [hrc] at hd; cases hd
      · rw [hst] at he; cases he
    | @next _ z' rs' _ _ hst' hrs' =>
      rw [hst] at hst'; cases hst'
      have hx : x.2.2.1.abandoned = false := by
        cases e : x.2.2.1.abandoned with
        | false => rfl
        | true =>
          rw [segWalk_abandoned (.next hh hrc hst hwz) e] at hy
          cases hy
      obtain ⟨z1, hw1, hz, -⟩ := segStep_eq hst
      have hlt : 0 + x.2.1.steps < maxSteps := by
        have := (walkStepM_steps hw1).2
        omega
      have hE := Execute.walkStepE_of_M (prog := prog) hw1
      rcases Execute.walkStepE_sim (same_simulates (A := A)) (d := 0) (bc := fun _ ↦ 0) (pre := #[]) hsz
        ⟨hs, hx⟩ hE hlt with he | ⟨m1, hm1, hr1⟩
      · subst hz
        rw [segWalk_abandoned hwz he] at hy
        cases hy
      · subst hz
        rw [shift_zero, shift_zero, Array.empty_append, Array.empty_append] at hm1
        have hemit : Execute.passEmit plan prog x'.2.2.2 (toSegMem x') x'.2.1 =
            Execute.passEmit plan prog x.2.2.2 (toSegMem x) x.2.1 := by
          unfold Execute.passEmit
          rw [h2, h3, hm1, hE]
        have hcnt : segCnt (toSegMem x') = segCnt (toSegMem x) :=
          funext fun c ↦ congrArg Cell.count (hs.slot c).1
        have hrow : segPassRow plan prog x' = segPassRow plan prog x := by
          unfold segPassRow
          rw [hemit, hcnt, h2]
        rw [← hrow]
        refine .next ?_ ((hrch h2).trans hrc) ?_ (ih hrs' rfl
          (x' := ((m1.mem, x'.1.2), (z.2.1, m1.seg, z.2.2.2))) hr1.1 rfl rfl)
        · show Execute.walkHead plan x'.2.1 = _
          rw [h2]
          exact hh
        · show Except.map _ (walkStepM plan x'.2.2.2 (toSegMem x') x'.2.1) = _
          rw [h2, h3, ← Execute.walkStepE_fst plan prog, hm1]
          rfl

/-- **Every segment's walk ends**: a pass counts a step, and past `maxSteps` it is an error. -/
theorem segWalk_total (plan : Plan) (stop : Stop) (x : WalkState T × SegOut) :
    ∃ r, Walk (segInterp (T := T) plan) stop x r := by
  suffices ∀ (k : Nat) (x : WalkState T × SegOut), maxSteps ≤ x.2.1.steps + k →
      ∃ r, Walk (segInterp (T := T) plan) stop x r from this maxSteps x (Nat.le_add_left _ _)
  intro k
  induction k with
  | zero =>
    intro x hx
    rcases hh : (segInterp (T := T) plan).head x with e | b
    · exact ⟨_, .fault hh⟩
    cases b with
    | true => exact ⟨_, .halt hh⟩
    | false =>
      cases hr : reached (segInterp (T := T) plan) stop x with
      | true => exact ⟨_, .stopped hh hr⟩
      | false =>
        rcases hs : (segInterp (T := T) plan).step x with e | z
        · exact ⟨_, .fail hh hr hs⟩
        · obtain ⟨_, hw, -, -⟩ := segStep_eq hs
          have := (walkStepM_steps hw).2
          omega
  | succ k ih =>
    intro x hx
    rcases hh : (segInterp (T := T) plan).head x with e | b
    · exact ⟨_, .fault hh⟩
    cases b with
    | true => exact ⟨_, .halt hh⟩
    | false =>
      cases hr : reached (segInterp (T := T) plan) stop x with
      | true => exact ⟨_, .stopped hh hr⟩
      | false =>
        rcases hs : (segInterp (T := T) plan).step x with e | z
        · exact ⟨_, .fail hh hr hs⟩
        · obtain ⟨_, hw, -, -⟩ := segStep_eq hs
          obtain ⟨r, hw'⟩ := ih z (by have := (walkStepM_steps hw).1; omega)
          exact ⟨r, .next hh hr hs hw'⟩

end Ops

/-! ## The segments' runs -/

section Runs

variable {T : Type} [GPowTable T] [LawfulGPowTable T] [SharedGPowTable T] {plan : Plan}
  {threads : Nat} {v yp : WalkState T} {p : Prediction Arg} {n : Nat}

/-- The cells segment `j` reads: its own, and those below `low` or below every segment's. -/
def SegReads (p : Prediction Arg) (bs : List Nat) (j k : Nat) : Prop :=
  ownIn (segOwn p bs j) k = true ∨ ¬ (low ≤ k ∧ parLo p bs ≤ k)

omit [SharedGPowTable T] [LawfulGPowTable T] in
/-- **Two starts of segment `j` agree on what it reads**, from memories that differ only in earlier
segments' cells. -/
theorem segInit_same (hq : DispatchReady plan threads p n v) {j : Nat}
    (hj : j < segmentCount n threads) {si : WalkState T}
    (hoff : MemOff (fun k ↦ ∃ j' < j, SegCells p (bounds n (segmentCount n threads)) j' k)
      yp.1 si.1) :
    Same (SegReads p (bounds n (segmentCount n threads)) j)
      (toSegMem (segInit si p (bounds n (segmentCount n threads)) j))
      (toSegMem (segInit yp p (bounds n (segmentCount n threads)) j)) := by
  refine ⟨rfl, ?_, fun k hk ↦ segInit_cells_congr (hoff.1 k ?_), fun k hk ↦ .inl hk,
    fun k hk ↦ .inr hk⟩
  · have h1 : RestEq (segInit si p (bounds n (segmentCount n threads)) j).1.1 si.1 :=
      .of_cells (segInit_frame si p _ j).1.2
    have h2 : RestEq (segInit yp p (bounds n (segmentCount n threads)) j).1.1 yp.1 :=
      .of_cells (segInit_frame yp p _ j).1.2
    exact (h1.trans (.of_cells hoff.2)).trans h2.symm
  · rintro ⟨j', hj', hc⟩
    have ho := segCells_owns hq (hj'.trans hj) hc
    rcases hk with hk | hk
    · exact absurd (owns_unique hq hj (hj'.trans hj) ((ownIn_segOwn hj).1 hk) ho) (by omega)
    · exact hk ⟨owns_low ho, parLo_le (hj'.trans hj) ho⟩

omit [LawfulGPowTable T] in
/-- **A segment's out from one start is its out from the other.** -/
public theorem segOut_same (hsz : plan.prog.size ≤ maxIndex) {A : Nat → Prop} {stop : Stop}
    {x x' : WalkState T × SegOut} (hs : Same A (toSegMem x') (toSegMem x)) (h2 : x'.2.1 = x.2.1)
    (h3 : x'.2.2.2 = x.2.2.2) {r r' : Except ExecError (Bool × (WalkState T × SegOut))}
    (hw : Walk (segMachine (T := T) plan).interp stop x r)
    (hw' : Walk (segMachine (T := T) plan).interp stop x' r') {y : WalkState T} {g : SegOut}
    (ho : segOut (segMachine (T := T) plan) r = some (y, g)) :
    ∃ y', segOut (segMachine (T := T) plan) r' = some (y', g) ∧
      ∀ k, A k → y'.1.cells k = y.1.cells k := by
  obtain ⟨rfl, hab⟩ := segOut_some ho
  obtain ⟨⟨y', g'⟩, hwy, hsy, hg⟩ := segWalk_same hsz hw hab hs h2 h3
  obtain rfl : g' = g := hg
  refine ⟨y', ?_, hsy.cells⟩
  rw [Walk.det hw' hwy]
  simp only [segOut, segMachine, hab, Bool.false_eq_true, ↓reduceIte]

omit [GPowTable T] [LawfulGPowTable T] [SharedGPowTable T] in
/-- The start's run and steps read only the run's streams. -/
public theorem segInit_run {si : WalkState T} (h : si.2 = yp.2) (p : Prediction Arg) (bs : List Nat)
    (j : Nat) : (segInit si p bs j).2.1 = (segInit yp p bs j).2.1 := by
  simp only [segInit, h]

omit [LawfulGPowTable T] in
/-- **The segments' runs exist**; one that failed did so at a segment whose walk from the dispatch's
memory fails too. -/
theorem runSegs_total (hq : DispatchReady plan threads p n v)
    (hsz : plan.prog.size ≤ maxIndex) : ∀ (d c : Nat) (si : WalkState T),
    c + d = segmentCount n threads → si.2 = yp.2 →
    MemOff (fun k ↦ ∃ j' < c, SegCells p (bounds n (segmentCount n threads)) j' k) yp.1 si.1 →
    ∃ x, RunSegs (segMachine plan) p (bounds n (segmentCount n threads)) c si x ∧
      (x = none → ∃ j < segmentCount n threads, ∃ r, Walk (segMachine (T := T) plan).interp
          (p.stop ((bounds n (segmentCount n threads)).getD (j + 1) 0))
          ((segMachine plan).init yp p (bounds n (segmentCount n threads)) j) r ∧
        segOut (segMachine (T := T) plan) r = none) := by
  intro d
  induction d with
  | zero =>
    intro c si hc _ _
    exact ⟨_, .done (by rw [bounds_length]; omega), fun h ↦ by cases h⟩
  | succ d ih =>
    intro c si hc h2 hoff
    have hcs : c < segmentCount n threads := by omega
    have hlt : c + 1 < (bounds n (segmentCount n threads)).length := by rw [bounds_length]; omega
    obtain ⟨r, hw⟩ := segWalk_total plan
      (p.stop ((bounds n (segmentCount n threads)).getD (c + 1) 0))
      (segInit si p (bounds n (segmentCount n threads)) c)
    rcases ho : segOut (segMachine (T := T) plan) r with _ | ⟨s1, g⟩
    · refine ⟨none, .failed hlt hw ho, fun _ ↦ ?_⟩
      obtain ⟨r0, hw0⟩ := segWalk_total plan
        (p.stop ((bounds n (segmentCount n threads)).getD (c + 1) 0))
        (segInit yp p (bounds n (segmentCount n threads)) c)
      refine ⟨c, hcs, r0, hw0, ?_⟩
      rcases ho0 : segOut (segMachine (T := T) plan) r0 with _ | ⟨y, g⟩
      · rfl
      · obtain ⟨y', hy', -⟩ := segOut_same hsz (segInit_same hq hcs hoff)
          (segInit_run h2 p _ c) rfl hw0 hw ho0
        rw [ho] at hy'
        cases hy'
    · obtain ⟨rfl, -⟩ := segOut_some ho
      have hk := segWalk_frame hw
      obtain ⟨hi1, hi2⟩ := segInit_frame si p (bounds n (segmentCount n threads)) c
      have own1 : MemOff (fun k ↦ SegCells p (bounds n (segmentCount n threads)) c k) si.1 s1.1 :=
        hi1.trans (hk.2.1.mono fun k hk' ↦ .inl hk')
      obtain ⟨x, hx, hn⟩ := ih (c + 1) s1 (by omega) ((hk.2.2.trans hi2).trans h2)
        ((hoff.mono fun k ⟨j', hj', hc'⟩ ↦ ⟨j', by omega, hc'⟩).trans
          (own1.mono fun k hc' ↦ ⟨c, by omega, hc'⟩))
      exact ⟨_, .ran hlt hw ho hx, fun h ↦ hn (Option.map_eq_none_iff.mp h)⟩

omit [LawfulGPowTable T] in
/-- **A segment's walk from the dispatch's memory, from the runs in order**: its out is the runs'
`g`, and the runs' last memory holds, at the cells it owns, what the walk left. -/
public theorem runSegs_walk (hq : DispatchReady plan threads p n v)
    (hsz : plan.prog.size ≤ maxIndex) {s' : WalkState T} {gs : List SegOut}
    (h : RunSegs (segMachine (T := T) plan) p (bounds n (segmentCount n threads)) 0 yp
      (some (s', gs))) {j : Nat} (hj : j < segmentCount n threads)
    {r : Except ExecError (Bool × (WalkState T × SegOut))}
    (hw : Walk (segMachine (T := T) plan).interp
      (p.stop ((bounds n (segmentCount n threads)).getD (j + 1) 0))
      ((segMachine plan).init yp p (bounds n (segmentCount n threads)) j) r) :
    ∃ x g, segOut (segMachine (T := T) plan) r = some (x, g) ∧ gs[j]? = some g ∧
      ∀ k, p.Owns ((bounds n (segmentCount n threads)).getD j 0)
        ((bounds n (segmentCount n threads)).getD (j + 1) 0) k → s'.1.cells k = x.1.cells k := by
  have hlen := RunSegs.length h
  rw [bounds_length] at hlen
  obtain ⟨g, hg⟩ : ∃ g, gs[j]? = some g := ⟨gs[j], List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨-, -, hget⟩ := runSegs_get h
  obtain ⟨si, si', hwi, hab, h2, hoff, -, hoff', -⟩ := hget j g hg
  rw [Nat.zero_add] at hwi hoff hoff'
  have hoi : segOut (segMachine (T := T) plan) (.ok (true, (si', g))) = some (si', g) := by
    simp only [segOut, segMachine, hab, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨x, hx, hxc⟩ := segOut_same hsz
    (segInit_same hq hj (hoff.mono fun k ⟨j', _, hj', hc⟩ ↦ ⟨j', hj', hc⟩)).symm
    (segInit_run h2 p _ j).symm rfl hwi hw hoi
  refine ⟨x, g, hx, hg, fun k hk ↦ ?_⟩
  rw [bounds_getD hj.le, bounds_getD (Nat.succ_le_of_lt hj)] at hk
  rw [hxc k (.inl ((ownIn_segOwn hj).2 hk))]
  refine hoff'.1 k ?_
  rintro ⟨j', hlt, hle, hc⟩
  rw [bounds_length] at hle
  have hj' : j' < segmentCount n threads := by omega
  exact absurd (owns_unique hq hj hj' hk (segCells_owns hq hj' hc)) (by omega)

omit [LawfulGPowTable T] in
/-- **A segment's rows from the dispatch's memory are its rows from the runs in order**, whose `j`th
segment starts at `si`. -/
public theorem runSegs_rows (hq : DispatchReady plan threads p n v)
    (hsz : plan.prog.size ≤ maxIndex) {s' : WalkState T} {gs : List SegOut}
    (h : RunSegs (segMachine (T := T) plan) p (bounds n (segmentCount n threads)) 0 yp
      (some (s', gs))) {j : Nat} (hj : j < segmentCount n threads) {si : WalkState T}
    (hat : RunSegsAt (segMachine (T := T) plan) p (bounds n (segmentCount n threads)) 0 yp j si)
    {prog : LeanIsaProgram} {rs : List Execute.PassRow}
    (hrs : SegRows plan prog (p.stop ((bounds n (segmentCount n threads)).getD (j + 1) 0))
      (segInit yp p (bounds n (segmentCount n threads)) j) rs) :
    SegRows plan prog (p.stop ((bounds n (segmentCount n threads)).getD (j + 1) 0))
      (segInit si p (bounds n (segmentCount n threads)) j) rs := by
  have hlen := RunSegs.length h
  rw [bounds_length] at hlen
  obtain ⟨g, hg⟩ : ∃ g, gs[j]? = some g := ⟨gs[j], List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨si2, si', hwi, hab, h2, hoff, -, -, -, hat2⟩ := runSegs_getAt h j g hg
  obtain rfl := RunSegsAt.unique hat hat2
  rw [Nat.zero_add] at hwi hoff
  have hs := segInit_same hq hj (hoff.mono fun k ⟨j', _, hj', hc⟩ ↦ ⟨j', hj', hc⟩)
  have hrun := segInit_run h2 p (bounds n (segmentCount n threads)) j
  obtain ⟨y', hwy, -, e⟩ := segWalk_same hsz hwi hab hs.symm hrun.symm rfl
  exact segRows_same hsz hwy (by rw [e]; exact hab) hrs hs hrun rfl

omit [LawfulGPowTable T] in
/-- **The segments all ran**: every walk from the dispatch's memory gives an out. -/
public theorem runSegs_some (hq : DispatchReady plan threads p n v)
    (hsz : plan.prog.size ≤ maxIndex)
    (h : ∀ j < segmentCount n threads, ∃ r, Walk (segMachine (T := T) plan).interp
        (p.stop ((bounds n (segmentCount n threads)).getD (j + 1) 0))
        ((segMachine plan).init yp p (bounds n (segmentCount n threads)) j) r ∧
      segOut (segMachine (T := T) plan) r ≠ none) :
    ∃ s' gs, RunSegs (segMachine (T := T) plan) p (bounds n (segmentCount n threads)) 0 yp
      (some (s', gs)) ∧ gs.length = segmentCount n threads := by
  obtain ⟨x, hx, hn⟩ := runSegs_total (yp := yp) hq hsz (segmentCount n threads) 0 yp
    (Nat.zero_add _) rfl (MemOff.refl _ _)
  rcases x with _ | ⟨s', gs⟩
  · obtain ⟨j, hj, r, hw, ho⟩ := hn rfl
    obtain ⟨r', hw', ho'⟩ := h j hj
    exact absurd (Walk.det hw' hw ▸ ho) ho'
  · refine ⟨s', gs, hx, ?_⟩
    have := RunSegs.length hx
    rw [bounds_length] at this
    omega

omit [LawfulGPowTable T] in
/-- **A segment failed**: its walk from the dispatch's memory gives no out. -/
public theorem runSegs_none (hq : DispatchReady plan threads p n v)
    (hsz : plan.prog.size ≤ maxIndex) {j : Nat} (hj : j < segmentCount n threads)
    {r : Except ExecError (Bool × (WalkState T × SegOut))}
    (hw : Walk (segMachine (T := T) plan).interp
      (p.stop ((bounds n (segmentCount n threads)).getD (j + 1) 0))
      ((segMachine plan).init yp p (bounds n (segmentCount n threads)) j) r)
    (ho : segOut (segMachine (T := T) plan) r = none) :
    RunSegs (segMachine (T := T) plan) p (bounds n (segmentCount n threads)) 0 yp none := by
  obtain ⟨x, hx, -⟩ := runSegs_total (yp := yp) hq hsz (segmentCount n threads) 0 yp
    (Nat.zero_add _) rfl (MemOff.refl _ _)
  rcases x with _ | ⟨s', gs⟩
  · exact hx
  · obtain ⟨x, g, hx', -⟩ := runSegs_walk hq hsz hx hj hw
    rw [ho] at hx'
    cases hx'

end Runs

#guard_axioms runSegs_walk

#guard_axioms runSegs_some

#guard_axioms runSegs_none

end ProverAsm.Model.Segments
