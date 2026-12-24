module

public import ProverAsm.Model.Segments.SegMachine

/-!
# Memory's operations do not read its g-power table

`dispatch` (`segments.rs:298`) takes memory's g-power table out (`std::mem::replace(&mut m.g,
GPow::new(0))`) while the segments run and merge, and puts it back after them. The merge's
operations on memory (`ensure`, `put`, `deref_cell`, the links, the counts) never read the table,
so the merge of memory with any table is the merge of memory with the table replaced
(`segMerge_withG`): the machine code's merge on the placeholder's memory is the model's, the
table aside.
-/

namespace ProverAsm.Model.Execute

open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

variable {T : Type}

/-- Memory `m` with the g-power table `g`. -/
def Mem.withG (m : Mem T) (g : T) : Mem T := { m with g := g }

namespace Mem

variable (m : Mem T) (g : T)

@[simp] theorem withG_cells : (m.withG g).cells = m.cells := rfl
@[simp] theorem withG_pages : (m.withG g).pages = m.pages := rfl
@[simp] theorem withG_used : (m.withG g).used = m.used := rfl
@[simp] theorem withG_counts : (m.withG g).counts = m.counts := rfl
@[simp] theorem withG_links : (m.withG g).links = m.links := rfl
@[simp] theorem withG_g : (m.withG g).g = g := rfl
@[simp] theorem withG_unwrittenReads : (m.withG g).unwrittenReads = m.unwrittenReads := rfl

theorem withG_setLinksAll (l : Nat → List Nat) :
    ({ m.withG g with links := l } : Mem T) = ({ m with links := l } : Mem T).withG g := rfl

theorem withG_counts_set (n : Nat) :
    ({ m.withG g with counts := n } : Mem T) = ({ m with counts := n } : Mem T).withG g := rfl

theorem withG_withG (g' : T) : (m.withG g).withG g' = m.withG g' := rfl

theorem ensure_withG (i : Nat) : (m.withG g).ensure i = (m.ensure i).withG g := by
  unfold ensure
  by_cases h : m.used ≤ i <;> simp only [withG_used, h, ↓reduceIte]
  rfl

theorem setCell_withG (c : Nat) (x : Cell) : (m.withG g).setCell c x = (m.setCell c x).withG g :=
  rfl

theorem setLinks_withG (c : Nat) (l : List Nat) :
    (m.withG g).setLinks c l = (m.setLinks c l).withG g := rfl

theorem covered_withG (c : Nat) : (m.withG g).covered c = m.covered c := rfl

theorem isWritten_withG (c : Nat) : (m.withG g).isWritten c = m.isWritten c := rfl

theorem word_withG (c : Nat) : (m.withG g).word c = m.word c := rfl

theorem store_withG (c : Nat) (v : E) :
    (m.withG g).store c v = (m.store c v).map fun x ↦ (x.1, x.2.withG g) := by
  unfold store
  rw [ensure_withG]
  dsimp only
  by_cases h : ((m.ensure c).cells c).state = .written ∧ ((m.ensure c).cells c).word ≠ v <;>
    simp only [withG_cells, word_withG, h, ne_eq, not_false_eq_true, and_self, ↓reduceIte] <;> rfl

theorem spreadTo_withG (v : E) (ps : List Nat) (todo : List Nat) :
    spreadTo v ps (todo, m.withG g) =
      (spreadTo v ps (todo, m)).map fun x ↦ (x.1, x.2.withG g) := by
  induction ps generalizing todo m with
  | nil => rfl
  | cons p ps ih =>
    simp only [spreadTo]
    rw [store_withG]
    cases m.store p v with
    | error e => rfl
    | ok x => exact ih x.2 _

theorem spreadLoop_withG (v : E) (n : Nat) (todo : List Nat) :
    spreadLoop v n todo (m.withG g) = (spreadLoop v n todo m).map (·.withG g) := by
  induction n generalizing todo m with
  | zero => rfl
  | succ n ih =>
    cases todo with
    | nil => rfl
    | cons c todo =>
      simp only [spreadLoop, withG_links, setLinks_withG]
      rw [spreadTo_withG]
      cases spreadTo v (m.links c) (todo, m.setLinks c []) with
      | error e => rfl
      | ok x => exact ih x.2 x.1

theorem spread_withG (c : Nat) (v : E) :
    (m.withG g).spread c v = (m.spread c v).map (·.withG g) :=
  spreadLoop_withG m g v _ _

theorem put_withG (c : Nat) (v : E) :
    (m.withG g).put c v = (m.put c v).map (·.withG g) := by
  unfold put
  rw [store_withG]
  cases m.store c v with
  | error e => rfl
  | ok x =>
    obtain ⟨linked, m'⟩ := x
    cases linked
    · rfl
    · exact spread_withG m' g c v

theorem linkTo_withG (x y : Nat) : (m.withG g).linkTo x y = (m.linkTo x y).withG g := by
  unfold linkTo
  rw [ensure_withG]
  dsimp only
  by_cases h : ((m.ensure x).cells x).state = .unwritten <;>
    simp only [withG_cells, h, ↓reduceIte] <;> rfl

theorem link_withG (a b : Nat) : (m.withG g).link a b = (m.link a b).withG g := by
  unfold link
  rw [linkTo_withG, linkTo_withG]

theorem derefCell_withG (a2 a3 : Nat) :
    (m.withG g).derefCell a2 a3 = (m.derefCell a2 a3).map (·.withG g) := by
  unfold derefCell
  by_cases h2 : m.isWritten a2 = true <;> by_cases h3 : m.isWritten a3 = true <;>
    simp only [isWritten_withG, word_withG, h2, h3, ↓reduceIte, put_withG, link_withG] <;> rfl

end Mem

end

end ProverAsm.Model.Execute

namespace ProverAsm.Model.Segments

open ProverAsm.Model.Execute

@[expose] public section

variable {T : Type}

theorem memCell_withG (m : Mem T) (g : T) (c : Nat) : memCell (m.withG g) c = memCell m c := rfl

theorem replay_withG (skip : Nat → Bool) (m : Mem T) (g : T) (e : Event) :
    replay skip (m.withG g) e = (replay skip m e).map (·.withG g) := by
  cases e with
  | put c v =>
    simp only [replay]
    split
    · rfl
    · rw [Mem.put_withG]; cases m.put c v <;> rfl
  | link a2 a3 =>
    simp only [replay]
    split
    · rw [Mem.derefCell_withG]; cases m.derefCell a2 a3 <;> rfl
    · rfl
    · simp only [Mem.isWritten_withG, memCell_withG]
      split <;> simp_all
  | unwritten c =>
    simp only [replay, Mem.isWritten_withG]
    split <;> simp_all

theorem foldlM_replay_withG (skip : Nat → Bool) (es : List Event) (m : Mem T) (g : T) :
    es.foldlM (replay skip) (m.withG g) = (es.foldlM (replay skip) m).map (·.withG g) := by
  induction es generalizing m with
  | nil => rfl
  | cons e es ih =>
    simp only [List.foldlM_cons, replay_withG]
    cases replay skip m e with
    | none => rfl
    | some m' => exact ih m'

theorem putCount_withG (skip : Nat → Bool) (overlay : Nat → Option Over) (m : Mem T) (g : T)
    (c : Nat) : putCount skip overlay (m.withG g) c = (putCount skip overlay m c).withG g := by
  unfold putCount
  split
  · split
    · simp only [Mem.ensure_withG]; rfl
    · rfl
  · rfl

theorem foldl_putCount_withG (skip : Nat → Bool) (overlay : Nat → Option Over) (cs : List Nat)
    (m : Mem T) (g : T) :
    cs.foldl (putCount skip overlay) (m.withG g) = (cs.foldl (putCount skip overlay) m).withG g := by
  induction cs generalizing m with
  | nil => rfl
  | cons c cs ih => simp only [List.foldl_cons, putCount_withG, ih]

/-- `foldlM_replay_withG` on a memory written field by field, as `segMerge` builds it. -/
theorem foldlM_replay_mk (skip : Nat → Bool) (es : List Event) (M : Mem T)
    (L : Nat → List Nat) (g : T) :
    es.foldlM (replay skip) (Mem.mk M.cells M.pages M.used M.counts L M.unwrittenReads g) =
      (es.foldlM (replay skip) (Mem.mk M.cells M.pages M.used M.counts L M.unwrittenReads M.g)).map
        (·.withG g) :=
  foldlM_replay_withG skip es (Mem.mk M.cells M.pages M.used M.counts L M.unwrittenReads M.g) g

/-- `foldlM_replay_mk` over the events' `Array`. -/
theorem foldlM_replay_mkA (skip : Nat → Bool) (es : Array Event) (M : Mem T)
    (L : Nat → List Nat) (g : T) :
    es.foldlM (replay skip) (Mem.mk M.cells M.pages M.used M.counts L M.unwrittenReads g) =
      (es.foldlM (replay skip) (Mem.mk M.cells M.pages M.used M.counts L M.unwrittenReads M.g)).map
        (·.withG g) := by
  rw [← Array.foldlM_toList, ← Array.foldlM_toList]
  exact foldlM_replay_mk skip es.toList M L g

/-- **The merge does not read memory's g-power table**: merging into memory with the table `g`
is merging into memory, the table then `g`. -/
theorem segMerge_withG (m : Mem T) (r : Run) (ks : Array LeanVM.Semantics.KeccakState) (g : T)
    (o : SegOut) (p : Prediction Arg) (b : Nat) (last : Bool) :
    segMerge (m.withG g, r, ks) o p b last =
      (segMerge (m, r, ks) o p b last).map fun s ↦ (s.1.withG g, s.2) := by
  obtain ⟨rr, seg, gks⟩ := o
  unfold segMerge
  dsimp only
  simp only [memCell_withG, Mem.withG_used, Mem.ensure_withG]
  split_ifs <;> try rfl
  all_goals
    dsimp only [Mem.withG]
    rw [foldlM_replay_mkA]
    rcases Array.foldlM (m := Option) _ _ seg.events with _ | m'
    · rfl
    · simp only [Option.map_some, foldl_putCount_withG]
      rfl


/-- **The merges do not read memory's g-power table**: `mergeAll` from memory with the table `g`
is `mergeAll` from memory, the table then `g`. -/
theorem mergeAll_withG [GPowTable T] [SharedGPowTable T] (plan : Plan) (p : Prediction Arg)
    (bs : List Nat) (segs : Nat) (g : T) :
    ∀ (gs : List SegOut) (c : Nat) (m : Mem T) (r : Run) (ks : Array LeanVM.Semantics.KeccakState),
      mergeAll (segMachine plan) p bs segs c (m.withG g, r, ks) gs =
        (mergeAll (segMachine plan) p bs segs c (m, r, ks) gs).map fun s ↦ (s.1.withG g, s.2)
  | [], _, _, _, _ => rfl
  | o :: gs, c, m, r, ks => by
    simp only [mergeAll]
    rw [show (segMachine (T := T) plan).merge = segMerge from rfl, segMerge_withG]
    cases segMerge (m, r, ks) o p (bs.getD (c + 1) 0) (Nat.beq (c + 1) segs) with
    | none => rfl
    | some s' =>
      obtain ⟨m', r', ks'⟩ := s'
      exact mergeAll_withG plan p bs segs g gs (c + 1) m' r' ks'

/-- `finish` does not touch memory: it commutes with the table's replacement. -/
theorem segFinish_withG (m : Mem T) (r : Run) (ks : Array LeanVM.Semantics.KeccakState) (g : T)
    (gs : List SegOut) :
    segFinish (m.withG g, r, ks) gs = ((segFinish (m, r, ks) gs).1.withG g, (segFinish (m, r, ks) gs).2) :=
  rfl

end

end ProverAsm.Model.Segments
