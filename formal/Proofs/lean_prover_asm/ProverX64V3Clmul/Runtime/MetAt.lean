module

public import ProverX64V3Clmul.Runtime.OnEach
public import ProverX64V3Clmul.Runtime.Trace
import ProverAsm.Heavy

/-!
# A chain of states on one given execution (x86-64)

`Trace t` is one modeled execution, with the state `t k` after `k` steps: it goes on as long as the machine can step.

- **`Met t P n`**: `P` holds of the list of this execution's own states `t 0`, .., `t n`, in their order, where one may stand more than once in one place;
- **`EachTrace.met`**: if each trace from the first state has `P`, this execution has such a place `n`; `EachTrace.met_from`: the same from a place `p` of it. `CanEach.met`: a chain from the first state;
- **`OnEach.of_trace`**: the other direction. If each execution that goes on from a state comes to a place from which each trace has `R`, so does each trace from the state;
- **`CanEach.call`**: a callee in a chain. For each execution from the call: it comes to a return (`Ret`), from which the chain goes on, or it has met the states `S` in their order (`Visits`), which is an end. The order is that of the
  execution itself, and no other branch of the callee counts.

**What is not said.** Only an execution that goes on as long as the machine can step has a place in `Met`. For a list of steps that ends where the machine can go on, nothing follows: `OnEach.along` says that it has such a place or that each way on from its end comes to one.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64
open scoped List

@[expose] public section

/-- The `d` states of `t` after the place `i`. -/
def states (t : Nat → MachineState) (i d : Nat) : List MachineState := (List.range' (i + 1) d).map t

/-- **`P` holds of the states of the execution `t` up to its place `n`**: of a list `M` with the states `t 0`, .., `t n` in their order, where some may stand more than once in one place. The machine did not stop before `n`. -/
def Met [Host] (t : Nat → MachineState) (P : List MachineState → Prop) (n : Nat) : Prop :=
  Trail (t 0) (states t 0 n) (t n) ∧ ∃ M, Names (t 0 :: states t 0 n) M ∧ P M

/-- **`t` meets the states `S` in their order, from the place `p` to the place `k`.** -/
def Visits (t : Nat → MachineState) : Nat → List MachineState → Nat → Prop
  | p, [], k => p ≤ k
  | p, q :: S, k => ∃ j, p ≤ j ∧ t j = q ∧ Visits t j S k

end

public section

theorem states_append (t : Nat → MachineState) (i d e : Nat) : states t i (d + e) = states t i d ++ states t (i + d) e := by
  rw [states, states, states, ← List.map_append, show i + d + 1 = i + 1 + d by omega, List.range'_append_1]

theorem states_succ (t : Nat → MachineState) (i d : Nat) : states t i (d + 1) = states t i d ++ [t (i + d + 1)] := states_append t i d 1

theorem Visits.le {t : Nat → MachineState} {S : List MachineState} {p k : Nat} (h : Visits t p S k) : p ≤ k := by
  induction S generalizing p with
  | nil => exact h
  | cons q S ih => obtain ⟨j, h1, -, h2⟩ := h; exact Nat.le_trans h1 (ih h2)

/-! ## Lists of names -/

private theorem names_rep {T M : List MachineState} {q : MachineState} (h : Names T M) : ∀ n, Names (q :: T) (List.replicate (n + 1) q ++ M)
  | 0 => .cons q h
  | n + 1 => show Names (q :: T) (q :: q :: (List.replicate n q ++ M)) from .again (names_rep h n)

private theorem names_cons {T M : List MachineState} {q : MachineState} (h : Names (q :: T) M) : ∃ n M', M = List.replicate (n + 1) q ++ M' ∧ Names T M' := by
  generalize e : q :: T = Z at h
  induction h with
  | nil => cases e
  | cons d h _ => cases e; exact ⟨0, _, rfl, h⟩
  | again _ ih =>
    obtain ⟨n, M', e', h⟩ := ih e
    cases e
    exact ⟨n + 1, M', by rw [e']; rfl, h⟩

/-- **Two lists of names of one trace have a common one.** -/
theorem Names.join {T M M' : List MachineState} (h : Names T M) (h' : Names T M') : ∃ N, Names T N ∧ M <+ N ∧ M' <+ N := by
  induction T generalizing M M' with
  | nil => cases h; cases h'; exact ⟨[], .nil, .refl _, .refl _⟩
  | cons q T ih =>
    obtain ⟨n, M, rfl, k⟩ := names_cons h
    obtain ⟨n', M', rfl, k'⟩ := names_cons h'
    obtain ⟨N, h1, h2, h3⟩ := ih k k'
    exact ⟨_, names_rep h1 (max n n'), (List.replicate_sublist_replicate q |>.2 (by omega)).append h2, (List.replicate_sublist_replicate q |>.2 (by omega)).append h3⟩

theorem Names.append_right {T M : List MachineState} (h : Names T M) (r : List MachineState) : Names (T ++ r) (M ++ r) := by
  induction h with
  | nil => exact .refl r
  | cons q _ ih => exact .cons q ih
  | again _ ih => exact .again ih

private theorem names_last {T M : List MachineState} {q : MachineState} (h : Names (T ++ [q]) M) : ∃ M', M = M' ++ [q] := by
  generalize e : T ++ [q] = Z at h
  induction h generalizing T with
  | nil => simp at e
  | cons d h ih =>
    match T, e with
    | [], e => cases e; cases h; exact ⟨[], rfl⟩
    | _ :: T, e => cases e; obtain ⟨M', rfl⟩ := ih rfl; exact ⟨_ :: M', rfl⟩
  | @again _ _ d _ ih => obtain ⟨M', e'⟩ := ih e; exact ⟨d :: M', by rw [e']; rfl⟩

/-- The last state is named again. -/
private theorem names_again {T M : List MachineState} {q : MachineState} (h : Names (T ++ [q]) M) : Names (T ++ [q]) (M ++ [q]) := by
  induction T generalizing M with
  | nil =>
    obtain ⟨n, M', rfl, h'⟩ := names_cons h
    cases h'
    have := names_rep (q := q) .nil (n + 1)
    rw [List.append_nil, List.replicate_succ'] at this
    rw [List.append_nil]
    exact this
  | cons d T ih =>
    obtain ⟨n, M', rfl, h'⟩ := names_cons h
    rw [List.append_assoc]
    exact names_rep (q := d) (ih h') n

/-- A named state divides the trace. -/
private theorem names_split {Z w v : List MachineState} {a : MachineState} (h : Names Z (w ++ a :: v)) :
    ∃ X Y, Z = X ++ a :: Y ∧ Names (X ++ [a]) (w ++ [a]) ∧ Names (a :: Y) (a :: v) := by
  induction Z generalizing w with
  | nil => generalize e : w ++ a :: v = N at h; cases h; simp at e
  | cons q Z ih =>
    obtain ⟨n, M, e, h'⟩ := names_cons h
    -- `a` is one of the names of `q`, or it is in the rest
    rcases List.append_eq_append_iff.1 e with ⟨x, e1, e2⟩ | ⟨x, e1, e2⟩
    · match x, e1, e2 with
      | [], e1, e2 =>
        rw [List.append_nil] at e1
        obtain ⟨X, Y, rfl, h1, h2⟩ := ih (w := []) (show Names Z (a :: v) from e2 ▸ h')
        exact ⟨q :: X, Y, rfl, e1 ▸ names_rep (q := q) h1 n, h2⟩
      | d :: x, e1, e2 =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj e2
        have ha : a ∈ List.replicate (n + 1) q := e1 ▸ List.mem_append_right _ List.mem_cons_self
        obtain rfl := List.eq_of_mem_replicate ha
        have hw : w = List.replicate w.length a := List.eq_replicate_iff.2 ⟨rfl, fun d hd ↦ List.eq_of_mem_replicate (e1 ▸ List.mem_append_left _ hd)⟩
        have hx : x = List.replicate x.length a := List.eq_replicate_iff.2 ⟨rfl, fun d hd ↦ List.eq_of_mem_replicate (e1 ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hd))⟩
        refine ⟨[], Z, rfl, ?_, ?_⟩
        · have := names_rep (q := a) .nil w.length
          rw [List.append_nil, List.replicate_succ', ← hw] at this
          exact this
        · have := names_rep (q := a) h' x.length
          rw [List.replicate_succ, List.cons_append, ← hx] at this
          exact this
    · subst e1 e2
      obtain ⟨X, Y, rfl, h1, h2⟩ := ih h'
      exact ⟨q :: X, Y, rfl, by rw [List.append_assoc]; exact names_rep (q := q) h1 n, h2⟩

variable [Host] {t : Nat → MachineState} {P P' : List MachineState → Prop} {Q : MachineState → Prop} {R : List MachineState → MachineState → Prop} {T C : List MachineState} {a b st : MachineState} {i n p k : Nat}

private theorem trail_split {X Y : List MachineState} (h : Trail b T st) (e : b :: T = X ++ a :: Y) : ∃ T1, b :: T1 = X ++ [a] ∧ T = T1 ++ Y ∧ Trail b T1 a ∧ Trail a Y st := by
  induction X generalizing b T with
  | nil => cases e; exact ⟨[], rfl, rfl, rfl, h⟩
  | cons d X ih =>
    match T, h, e with
    | [], _, e => simp at e
    | q :: T, h, e =>
      obtain ⟨rfl, e'⟩ := List.cons.inj (show b :: q :: T = d :: (X ++ a :: Y) from e)
      obtain ⟨T1, h1, h2, h3, h4⟩ := ih h.2 e'
      exact ⟨q :: T1, by rw [h1]; rfl, by rw [h2]; rfl, ⟨h.1, h3⟩, h4⟩

private theorem trail_init {l : List MachineState} {q : MachineState} (h : Trail a (l ++ [q]) st) : ∃ c, Trail a l c ∧ ∃ Q, step1 Host.exe c Q := by
  induction l generalizing a with
  | nil => exact ⟨a, rfl, h.1.1⟩
  | cons d l ih => obtain ⟨c, h1, h2⟩ := ih h.2; exact ⟨c, ⟨h.1, h1⟩, h2⟩

omit [Host] in
private theorem states_cons (t : Nat → MachineState) (i d : Nat) : states t i (d + 1) = t (i + 1) :: states t (i + 1) d := by simp [states, List.range'_succ]

private theorem trail_end {c : MachineState} (h : Trail (t i) (states t i n) c) : c = t (i + n) := by
  induction n generalizing i with
  | zero => exact h.symm
  | succ n ih => rw [states_cons] at h; rw [ih h.2, show i + 1 + n = i + (n + 1) by omega]

/-! ## The places of an execution -/

theorem Trace.shift (ht : Trace t) (p : Nat) : Trace fun k ↦ t (p + k) := fun n ↦ ht (p + n)

/-- **Each place `i` has a place `n ≤ i` with the same state, before which the machine did not stop.** At `n` the machine stops, or `n = i`. -/
theorem Trace.trail (ht : Trace t) (i : Nat) : ∃ n ≤ i, (∀ j, n ≤ j → j ≤ i → t j = t n) ∧ Trail (t 0) (states t 0 n) (t n) := by
  suffices h : ∃ n ≤ i, (∀ j, n ≤ j → j ≤ i → t j = t n) ∧ Trail (t 0) (states t 0 n) (t n) ∧ (n = i ∨ ¬ ∃ Q, step1 Host.exe (t n) Q) from h.imp fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1⟩
  induction i with
  | zero => exact ⟨0, Nat.le_refl _, fun j _ h ↦ by rw [Nat.le_zero.1 h], rfl, .inl rfl⟩
  | succ i ih =>
    obtain ⟨n, h1, h2, h3, h4⟩ := ih
    by_cases hs : ∃ Q, step1 Host.exe (t n) Q
    · obtain rfl := h4.resolve_right (not_not_intro hs)
      refine ⟨n + 1, Nat.le_refl _, fun j h h' ↦ by rw [Nat.le_antisymm h' h], ?_, .inl rfl⟩
      rw [states_succ, Nat.zero_add]
      exact h3.append ⟨⟨hs, ((ht n).resolve_right fun h ↦ h.1 hs).2⟩, rfl⟩
    · have hi : t (i + 1) = t i := ((ht i).resolve_left fun h ↦ hs (h2 i h1 (Nat.le_refl _) ▸ h.1)).2
      refine ⟨n, by omega, fun j h h' ↦ ?_, h3, .inr hs⟩
      rcases Nat.lt_or_eq_of_le h' with h' | rfl
      · exact h2 j h (by omega)
      · rw [hi, h2 i h1 (Nat.le_refl _)]

theorem Met.mono (h : Met t P n) (hp : ∀ l, Steps (t 0) l (t n) → P (t 0 :: l) → P' (t 0 :: l)) : Met t P' n :=
  let ⟨h1, _, h2, h3⟩ := h; let ⟨_, e, h4⟩ := h2.steps h1; ⟨h1, _, h2, e ▸ hp _ h4 (e ▸ h3)⟩

/-- What each trace from `t i` comes to, with its own states, this execution comes to. -/
theorem OnEach.at (h : OnEach R T (t i)) (ht : Trace t) : ∃ n, R (T ++ states t i n) (t (i + n)) := by
  generalize e : t i = s at h
  induction h generalizing i with
  | done h => exact ⟨0, by simpa [states, e] using h⟩
  | step mid h1 _ ih =>
    subst e
    rcases ht i with ⟨-, h2⟩ | ⟨h2, -⟩
    · obtain ⟨n, h⟩ := ih (t (i + 1)) (h2 mid h1) rfl
      exact ⟨n + 1, by simpa [states, List.range'_succ, Nat.add_assoc, Nat.add_comm 1 n] using h⟩
    · exact absurd ⟨mid, h1⟩ h2

/-- **A given execution has a place where `P` holds of its own states**, if each trace from its first state has one. -/
theorem EachTrace.met (h : EachTrace (t 0) P) (ht : Trace t) : ∃ n, Met t P n := by
  obtain ⟨n, h1, h2⟩ := OnEach.at (i := 0) h ht
  rw [Nat.zero_add] at h1
  exact ⟨n, h1, h2⟩

/-- The same from a place `p` of the execution. -/
theorem EachTrace.met_from (h : EachTrace b P) (ht : Trace t) (hp : t p = b) : ∃ n, Met (fun k ↦ t (p + k)) P n := EachTrace.met (t := fun k ↦ t (p + k)) (hp ▸ h) (ht.shift p)

/-- **A chain from the first state and then `t i` gives `P` of this execution's own states.** -/
theorem CanEach.met (h : CanEach (t 0) [t 0] (t i) P) (ht : Trace t) : ∃ n, Met t P n := by
  obtain ⟨n, h0, e, h1⟩ := ht.trail i
  replace e := e i h0 (Nat.le_refl _)
  have hM : ∃ M, Names (t 0 :: states t 0 n) M ∧ [t 0] ++ [t i] <+ M := by
    cases n with
    | zero => exact ⟨[t 0, t 0], .again (.refl _), e ▸ .refl _⟩
    | succ n => exact ⟨_, .refl _, .cons_cons _ (List.singleton_sublist.2 (by rw [states_succ, e, Nat.zero_add]; exact List.mem_append_right _ (List.mem_singleton_self _)))⟩
  obtain ⟨M, h2, h3⟩ := hM
  obtain ⟨m, h4, M', h5, -, h6⟩ := OnEach.at (i := n) ((h _ M _ (e ▸ h1) h2 h3).trace (e ▸ h1) |> (e ▸ ·)) ht
  have e2 := states_append t 0 n m
  rw [Nat.zero_add] at e2
  rw [← e2] at h4 h5
  exact ⟨n + m, h4, M', h5, h6 _ (.refl _)⟩

/-- A fact of a state of this execution, for `P` that holds of each list with such a state after the first one. -/
theorem Trace.met (ht : Trace t) (h : Q (t i)) (hP : ∀ L q, Q q → [t 0, q] <+ L → P L) : ∃ n, Met t P n :=
  CanEach.met (i := i) (.pure fun L hL ↦ hP L _ h hL) ht

/-- **`Met`, cut at the last state that the claim needs**: where `P` needs only a part of the list that ends with `f`, `P'` holds of the execution's states up to a place where it is at `f`. -/
theorem Met.cut {P' : MachineState → List MachineState → Prop} (h : Met t P n) (hP : ∀ L, P L → ∃ A f, A ++ [f] <+ L ∧ ∀ L', A ++ [f] <+ L' → P' f L') : ∃ k ≤ n, Met t (P' (t k)) k := by
  obtain ⟨h1, M, h2, h3⟩ := h
  obtain ⟨A, f, h4, h5⟩ := hP M h3
  obtain ⟨u, v, rfl, h6, h7⟩ := List.append_sublist_iff.1 h4
  obtain ⟨v1, v2, rfl⟩ := List.append_of_mem (List.singleton_sublist.1 h7)
  rw [← List.append_assoc] at h2
  obtain ⟨X, Y, eX, hX, -⟩ := names_split h2
  obtain ⟨T1, e1, e2, hT, -⟩ := trail_split h1 eX
  have hl : T1.length + Y.length = n := by simpa [states] using (congrArg List.length e2).symm
  obtain ⟨k, hk, rfl⟩ : ∃ k ≤ n, T1 = states t 0 k := by
    refine ⟨T1.length, by omega, ?_⟩
    rw [← hl, states_append] at e2
    exact (List.append_inj e2 (by simp [states])).1.symm
  obtain rfl : f = t k := by simpa using trail_end (i := 0) hT
  exact ⟨k, hk, hT, _, e1 ▸ hX, h5 _ ((h6.trans (List.sublist_append_left _ _)).append_right _)⟩

omit [Host] in
theorem Visits.weaken {S : List MachineState} (h : Visits t p S k) {p' : Nat} (hp : p' ≤ p) : Visits t p' S k := by
  cases S with
  | nil => exact Nat.le_trans hp h
  | cons q S => exact let ⟨j, h1, h2⟩ := h; ⟨j, Nat.le_trans hp h1, h2⟩

omit [Host] in
/-- **States that are named in their order are visited in this order.** -/
theorem Names.visits {M S : List MachineState} {d : Nat} (h : Names (t p :: states t p d) M) (hS : S <+ M) : Visits t p S (p + d) := by
  generalize e : t p :: states t p d = T at h
  induction h generalizing p d S with
  | nil => cases e
  | @cons T M q h ih =>
    obtain ⟨e1, e2⟩ := List.cons.inj e
    subst e1
    have rest : ∀ {S}, S <+ M → Visits t p S (p + d) := fun {S} hS ↦ by
      cases d with
      | zero =>
        obtain rfl : T = [] := e2.symm
        cases h
        obtain rfl := List.sublist_nil.1 hS
        exact Nat.le_refl p
      | succ d =>
        rw [states_cons] at e2
        exact (show p + 1 + d = p + (d + 1) by omega) ▸ (ih hS e2).weaken (Nat.le_succ p)
    rcases List.sublist_cons_iff.1 hS with h | ⟨S', rfl, h⟩
    · exact rest h
    · exact ⟨p, Nat.le_refl p, rfl, rest h⟩
  | @again T M q h ih =>
    rcases List.sublist_cons_iff.1 hS with h | ⟨S', rfl, h⟩
    · exact ih h e
    · exact ⟨p, Nat.le_refl p, (List.cons.inj e).1, ih h e⟩

/-! ## From each execution to each trace -/

/-- **If each execution from `st` comes to a place from which each trace has `R`, so does each trace from `st`.** -/
theorem OnEach.of_trace (h : ∀ t, Trace t → t 0 = st → ∃ n, Trail (t 0) (states t 0 n) (t n) ∧ OnEach R (T ++ states t 0 n) (t n)) : OnEach R T st := by
  refine Classical.byContradiction fun hn ↦ ?_
  -- where `R` can still be missed, there is a next state where it can be missed, or the machine stops
  have next : ∀ x : { x : List MachineState × MachineState // ¬ OnEach R x.1 x.2 }, ∃ y : { x : List MachineState × MachineState // ¬ OnEach R x.1 x.2 },
      ((∃ Q, step1 Host.exe x.1.2 Q) ∧ StepTo Host.exe x.1.2 y.1.2 ∧ y.1.1 = x.1.1 ++ [y.1.2]) ∨ ((¬ ∃ Q, step1 Host.exe x.1.2 Q) ∧ y = x) := fun ⟨x, hx⟩ ↦ by
    by_cases hs : ∃ Q, step1 Host.exe x.2 Q
    · obtain ⟨Q, hQ⟩ := hs
      refine Classical.byContradiction fun hc ↦ hx (.step (fun q ↦ Q q ∧ StepTo Host.exe x.2 q) (all_meet hQ) fun q hq ↦ Classical.byContradiction fun h ↦ hc ⟨⟨(x.1 ++ [q], q), h⟩, .inl ⟨⟨Q, hQ⟩, hq.2, rfl⟩⟩)
    · exact ⟨⟨x, hx⟩, .inr ⟨hs, rfl⟩⟩
  choose f hf using next
  let x : Nat → { x : List MachineState × MachineState // ¬ OnEach R x.1 x.2 } := fun n ↦ Nat.rec ⟨(T, st), hn⟩ (fun _ ↦ f) n
  have hx : ∀ n, x (n + 1) = f (x n) := fun _ ↦ rfl
  have ht : Trace fun n ↦ (x n).1.2 := fun n ↦ by
    simp only [hx]
    exact (hf (x n)).imp (fun h ↦ ⟨h.1, h.2.1⟩) fun h ↦ ⟨h.1, by rw [h.2]⟩
  -- as long as the machine goes on, the list is that of the states
  have hl : ∀ n, Trail (x 0).1.2 (states (fun n ↦ (x n).1.2) 0 n) (x n).1.2 → (x n).1.1 = T ++ states (fun n ↦ (x n).1.2) 0 n := fun n ↦ by
    induction n with
    | zero => intro _; simp [states, x]
    | succ n ih =>
      intro h
      rw [states_succ] at h
      obtain ⟨c, h1, h2⟩ := trail_init h
      obtain rfl := trail_end (t := fun n ↦ (x n).1.2) (i := 0) h1
      rw [Nat.zero_add] at h1 h2
      rcases hf (x n) with ⟨-, -, h6⟩ | ⟨h4, -⟩
      · rw [hx, h6, ← hx, ih h1, states_succ, List.append_assoc, Nat.zero_add]
      · exact absurd h2 h4
  obtain ⟨n, h1, h2⟩ := h _ ht rfl
  exact (x n).2 (hl n h1 ▸ h2)

omit [Host] in
/-- The states that the execution meets, among the names of its states. -/
private theorem visits_names {X S : List MachineState} {p : Nat} (hj : ∀ j, n ≤ j → j ≤ k → t j = t n) (_hn : n ≤ k) (h : Visits t p S k) :
    ∀ {M : List MachineState}, Names (X ++ [t 0] ++ states t 0 (min p n)) M → ∃ M', Names (X ++ [t 0] ++ states t 0 n) M' ∧ M ++ S <+ M' := by
  have at_ : ∀ j, j ≤ k → t j = t (min j n) := fun j h ↦ by
    rcases Nat.le_total j n with h' | h'
    · rw [Nat.min_eq_left h']
    · rw [Nat.min_eq_right h', hj j h' h]
  induction S generalizing p with
  | nil =>
    intro M hM
    have h := hM.append_right (states t (min p n) (n - min p n))
    have e := states_append t 0 (min p n) (n - min p n)
    rw [Nat.zero_add, show min p n + (n - min p n) = n by omega] at e
    rw [List.append_assoc, ← e] at h
    exact ⟨_, h, by simp⟩
  | cons q S ih =>
    intro M hM
    obtain ⟨j, h1, rfl, h2⟩ := h
    have hjk := h2.le
    suffices hs : ∃ M1, Names (X ++ [t 0] ++ states t 0 (min j n)) M1 ∧ M ++ [t j] <+ M1 by
      obtain ⟨M1, h3, h4⟩ := hs
      obtain ⟨M', h5, h6⟩ := ih h2 h3
      exact ⟨M', h5, by simpa using (h4.append (.refl S)).trans h6⟩
    rcases Nat.lt_or_eq_of_le (show min p n ≤ min j n by omega) with hlt | heq
    · have h := hM.append_right (states t (min p n) (min j n - min p n))
      have e := states_append t 0 (min p n) (min j n - min p n)
      rw [Nat.zero_add, show min p n + (min j n - min p n) = min j n by omega] at e
      rw [List.append_assoc, ← e] at h
      refine ⟨_, h, (List.Sublist.refl M).append (List.singleton_sublist.2 ?_)⟩
      obtain ⟨d, hd⟩ : ∃ d, min j n - min p n = d + 1 := ⟨min j n - min p n - 1, by omega⟩
      rw [hd, states_succ, show min p n + d + 1 = min j n by omega, ← at_ j hjk]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    · rw [heq] at hM
      have hl : ∃ Y, X ++ [t 0] ++ states t 0 (min j n) = Y ++ [t j] := by
        rw [at_ j hjk]
        generalize min j n = d
        cases d with
        | zero => exact ⟨X, by simp [states]⟩
        | succ d => exact ⟨X ++ [t 0] ++ states t 0 d, by rw [states_succ, Nat.zero_add]; simp only [List.append_assoc]⟩
      obtain ⟨Y, hY⟩ := hl
      rw [hY] at hM ⊢
      exact ⟨_, names_again hM, .refl _⟩

private theorem OnEach.grow (h : OnEach R T st) (hT : Trail b T st) : OnEach (fun T' st' ↦ (Trail b T' st' ∧ ∃ r, T' = T ++ r) ∧ R T' st') T st := by
  suffices ∀ T0 T st, OnEach R T st → (∃ r, T = T0 ++ r) → Trail b T st → OnEach (fun T' st' ↦ (Trail b T' st' ∧ ∃ r, T' = T0 ++ r) ∧ R T' st') T st from this T T st h ⟨[], by simp⟩ hT
  intro T0 T st h
  induction h with
  | done h => exact fun h1 h2 ↦ .done ⟨⟨h2, h1⟩, h⟩
  | step mid hs _ ih =>
    exact fun ⟨r, h1⟩ h2 ↦ .step (fun q ↦ mid q ∧ StepTo Host.exe _ q) (all_meet hs) fun q hq ↦ ih q hq.1 ⟨r ++ [q], by rw [h1, List.append_assoc]⟩ (h2.append (l' := [q]) ⟨⟨⟨_, hs⟩, hq.2⟩, rfl⟩)

/-- **A callee in a chain for each trace.** `h`: each execution from the call `a` comes to a return, or it has met the states of a list `S` with `Way`, in their order. `hr`: from each return the chain goes on. `hs`: the list `S` is an end. -/
theorem CanEach.call {Ret : MachineState → Prop} {Way : List MachineState → Prop} (h : ∀ t, Trace t → t 0 = a → ∃ k, Ret (t k) ∨ ∃ S, Visits t 0 S k ∧ Way S)
    (hr : ∀ q, Ret q → Runs Host.exe b a → Runs Host.exe a q → CanEach b (C ++ [a]) q P) (hs : ∀ S L, Way S → C ++ [a] ++ S <+ L → P L) : CanEach b C a P := fun T M st hT hM hc ↦ by
  -- the call is a state of the trace
  obtain ⟨u, v, rfl, h1, h2⟩ := List.append_sublist_iff.1 hc
  obtain ⟨v1, v, rfl⟩ := List.append_of_mem (List.singleton_sublist.1 h2)
  have hu : C <+ u ++ v1 := h1.trans (List.sublist_append_left _ _)
  rw [← List.append_assoc] at hM ⊢
  obtain ⟨X, Y, eX, hX, -⟩ := names_split hM
  obtain ⟨T1, e1, rfl, hT1, hY⟩ := trail_split hT eX
  -- from the call on
  have key : OnEach (fun T' _ ↦ ∃ M', Names (b :: T') M' ∧ ∀ L, M' <+ L → P L) T1 a := by
    refine .of_trace fun t ht h0 ↦ ?_
    subst h0
    obtain ⟨k, hk⟩ := h t ht rfl
    obtain ⟨n, hn, hj, ht1⟩ := ht.trail k
    refine ⟨n, ht1, ?_⟩
    have hT2 := hT1.append ht1
    rw [← e1] at hX
    have e2 : b :: (T1 ++ states t 0 n) = X ++ [t 0] ++ states t 0 n := by rw [← e1]; rfl
    rcases hk with hk | ⟨S, hv, hS⟩
    · obtain ⟨M', h3, h4⟩ := visits_names (X := X) (S := [t k]) (p := 0) hj hn ⟨k, Nat.zero_le _, rfl, Nat.le_refl _⟩ (M := u ++ v1 ++ [t 0]) (by simpa [states, ← e1] using hX)
      rw [hj k hn (Nat.le_refl _)] at h4 hk
      exact (hr _ hk hT1.runs ht1.runs _ M' _ hT2 (e2 ▸ h3) (((hu.append (.refl [t 0])).append (.refl [t n])).trans h4)).mono fun _ _ ⟨M2, j1, _, j3⟩ ↦ ⟨M2, j1, j3⟩
    · obtain ⟨M', h3, h4⟩ := visits_names (X := X) (p := 0) hj hn hv (M := u ++ v1 ++ [t 0]) (by simpa [states, ← e1] using hX)
      exact .done ⟨M', e2 ▸ h3, fun L hL ↦ hs S L hS (((hu.append (.refl [t 0])).append (.refl S)).trans (h4.trans hL))⟩
  -- on the given trace
  rcases (key.grow hT1).along hY with ⟨r1, r2, q, rfl, -, -, M', h3, h4⟩ | h
  · have h5 := h3.append_right r2
    rw [List.cons_append, List.append_assoc] at h5
    obtain ⟨N, j1, j2, j3⟩ := h5.join hM
    exact .done ⟨N, j1, j3, fun L hL ↦ h4 L ((List.sublist_append_left _ _).trans (j2.trans hL))⟩
  · refine (OnEach.grow (h.mono fun _ _ h ↦ h.2) hT).mono fun _ _ ⟨⟨_, r, e⟩, M', h3, h4⟩ ↦ ?_
    subst e
    obtain ⟨N, j1, j2, j3⟩ := h3.join (hM.append_right r)
    exact ⟨N, j1, (List.sublist_append_left _ _).trans j3, fun L hL ↦ h4 L (j2.trans hL)⟩

end

#guard_axioms EachTrace.met
#guard_axioms Met.cut
#guard_axioms Names.visits
#guard_axioms CanEach.met
#guard_axioms OnEach.of_trace
#guard_axioms CanEach.call

end ProverX64V3Clmul.DispKit
