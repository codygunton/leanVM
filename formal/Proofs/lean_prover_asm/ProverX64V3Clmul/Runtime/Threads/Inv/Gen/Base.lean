import ProverX64V3Clmul.Runtime.Threads.Design.Run

/-!
# The invariant route, general: any `Arch`'s bytes, views, flushes and steps, read through `Rd`

The pool's invariant is stated on the run's own states (`Sys L M B G` of any `Arch`), reading them through `Rd`: a
memory's bytes (`byte`), an entry's bytes, and whether it is a streaming store (`nt`) or a fence (`fence`). `Laws`
ties `Rd` to the machine: an entry reaching memory sets the bytes it names to its last value for each (`apply`), and
an entry passes an older one only as `X64.Ent.Pass` allows (`pass`). Here, once for every `Arch` with `Laws`:

- `byte_view`: a view's byte is memory's with the entries naming it applied in order (`Rd.lv`);
- `flush_shape`: a flush pops an empty group or lands one entry `e`, which every entry of an older group lets pass;
- `flush_flat`: so the thread's own view keeps every byte of `X` on which no group holds two entries (`TD`);
- `step_shape`: a step changes only modes, or is a buffered step on the view, or a step on memory with an empty
  buffer (a draining one, a futex wake, a return from a wait), or a spawn;
- `Fenced`: the streaming stores of a buffer fenced by later markers (`BufFenced` of `Top.lean`, read through
  `Rd`), kept by plain groups and by flushes; `fenced_pass`: a plain entry lands after a fenced buffer only when no
  entry of it is left.
-/

namespace ProverAsm.Threads.Inv.Gen

open ProverAsm.Threads

/-- **The value the byte writes `l` leave at `x`** over `d`: the last one naming `x`. -/
def lastV (l : List (BitVec 64 × Option UInt8)) (x : BitVec 64) (d : Option UInt8) : Option UInt8 :=
  l.foldl (fun d y ↦ if y.1 = x then y.2 else d) d

theorem lastV_off {x : BitVec 64} : ∀ {l : List (BitVec 64 × Option UInt8)}, (∀ y ∈ l, y.1 ≠ x) →
    ∀ d, lastV l x d = d
  | [], _, _ => rfl
  | y :: l, h, d => by
    have hy := h y List.mem_cons_self
    simp only [lastV, List.foldl_cons, hy, ↓reduceIte]
    exact lastV_off (fun z hz ↦ h z (List.mem_cons_of_mem _ hz)) d

/-- **How the invariant reads an `Arch`'s memory and entries.** -/
structure Rd (M B : Type) where
  byte : M → BitVec 64 → Option UInt8
  bytes : B → List (BitVec 64 × Option UInt8)
  nt : B → Bool
  fence : B → Bool

variable {L M B G : Type}

/-- The entry `e` names the byte `x`. -/
def Rd.Names (R : Rd M B) (e : B) (x : BitVec 64) : Prop := ∃ y ∈ R.bytes e, y.1 = x

/-- **The byte `x` over `d` after the entries `es`**, in order. -/
def Rd.lv (R : Rd M B) (es : List B) (x : BitVec 64) (d : Option UInt8) : Option UInt8 :=
  es.foldl (fun d e ↦ lastV (R.bytes e) x d) d

/-- **`Rd` reads `A` faithfully**: an entry reaching memory writes the bytes it names, the last value for each,
and no other; an entry passes an older one only as `X64.Ent.Pass` allows. -/
structure Laws (A : Arch L M B G) (R : Rd M B) : Prop where
  apply : ∀ m e x, R.byte (A.apply m e) x = lastV (R.bytes e) x (R.byte m x)
  pass : ∀ a e, A.pass a e → R.fence a = false ∧ (R.fence e = false ∨ R.nt e = true) ∧
    (R.nt a = true ∨ R.nt e = true) ∧ ∀ x, R.Names a x → ¬ R.Names e x

/-- Two memories agree on the bytes `X`. -/
def Agree (R : Rd M B) (X : BitVec 64 → Prop) (m m' : M) : Prop := ∀ x, X x → R.byte m x = R.byte m' x

/-- **The entries of one group name distinct bytes of `X`.** -/
def TD (R : Rd M B) (X : BitVec 64 → Prop) (g : List B) : Prop :=
  g.Pairwise fun a e ↦ ∀ x, X x → R.Names a x → ¬ R.Names e x

/-- No entry of `es` names a byte of `X`. -/
def Off (R : Rd M B) (X : BitVec 64 → Prop) (es : List B) : Prop := ∀ e ∈ es, ∀ x, R.Names e x → ¬ X x

section
variable {R : Rd M B}

theorem td_off {X : BitVec 64 → Prop} : ∀ {g : List B}, (∀ e ∈ g, ∀ x, R.Names e x → ¬ X x) → TD R X g
  | [], _ => List.Pairwise.nil
  | a :: _, h => List.Pairwise.cons (fun _ _ x hx hn _ ↦ h a List.mem_cons_self x hn hx)
      (td_off fun e he ↦ h e (List.mem_cons_of_mem _ he))

theorem lastV_nn {e : B} {x : BitVec 64} (h : ¬ R.Names e x) (d) : lastV (R.bytes e) x d = d :=
  lastV_off (fun y hy hx ↦ h ⟨y, hy, hx⟩) d

theorem lv_append (l l' : List B) (x : BitVec 64) (d) : R.lv (l ++ l') x d = R.lv l' x (R.lv l x d) :=
  List.foldl_append ..

theorem lv_cons (e : B) (l : List B) (x : BitVec 64) (d) : R.lv (e :: l) x d = R.lv l x (lastV (R.bytes e) x d) :=
  rfl

theorem lv_off {x : BitVec 64} : ∀ {es : List B}, (∀ e ∈ es, ¬ R.Names e x) → ∀ d, R.lv es x d = d
  | [], _, _ => rfl
  | e :: l, h, d => by
    rw [lv_cons, lastV_nn (h e List.mem_cons_self)]
    exact lv_off (fun a ha ↦ h a (List.mem_cons_of_mem _ ha)) d

/-- Dropping entries that do not name `x` leaves its byte. -/
theorem lv_filter (p : B → Bool) {x : BitVec 64} : ∀ {es : List B}, (∀ e ∈ es, p e = false → ¬ R.Names e x) →
    ∀ d, R.lv (es.filter p) x d = R.lv es x d
  | [], _, _ => rfl
  | e :: l, h, d => by
    by_cases hp : p e = true
    · rw [List.filter_cons_of_pos hp, lv_cons, lv_cons]
      exact lv_filter p (fun a ha ↦ h a (List.mem_cons_of_mem _ ha)) _
    · rw [List.filter_cons_of_neg hp, lv_cons, lastV_nn (h e List.mem_cons_self (by simpa using hp))]
      exact lv_filter p (fun a ha ↦ h a (List.mem_cons_of_mem _ ha)) _

theorem lv_congr {x : BitVec 64} (es : List B) {d d' : Option UInt8} (h : d = d') : R.lv es x d = R.lv es x d' := by
  rw [h]

variable {A : Arch L M B G}

/-- **A view's byte**: memory's, with the entries naming it applied in order. -/
theorem byte_view (hL : Laws A R) (x : BitVec 64) : ∀ (es : List B) (m : M),
    R.byte (A.view m es) x = R.lv es x (R.byte m x)
  | [], _ => rfl
  | e :: l, m => by
    show R.byte (A.view (A.apply m e) l) x = _
    rw [byte_view hL x l, hL.apply]; rfl

theorem byte_sview (hL : Laws A R) (S : Sys L M B G) (i : Nat) (x : BitVec 64) :
    R.byte (S.view A i) x = R.lv (S.buf i).flatten x (R.byte S.mem x) :=
  byte_view hL x _ _

/-- A view agrees with memory on the bytes no entry of the buffer names. -/
theorem view_off (hL : Laws A R) {S : Sys L M B G} {i : Nat} {X : BitVec 64 → Prop}
    (h : Off R X (S.buf i).flatten) : Agree R X (S.view A i) S.mem :=
  fun x hx ↦ by rw [byte_sview hL]; exact lv_off (fun e he hn ↦ h e he x hn hx) _

/-! ## Flushes -/

/-- **A flush**: an empty oldest group goes, or one entry `e` lands; every entry of an older group lets it pass. -/
theorem flush_shape {S S' : Sys L M B G} {i : Nat} (h : Flush A i S S') :
    S'.thr = S.thr ∧ S'.lib = S.lib ∧ (∀ j, j ≠ i → S'.buf j = S.buf j) ∧
    ((∃ c, S.buf i = [] :: c ∧ S'.buf i = c ∧ S'.mem = S.mem) ∨
     ∃ b g1 e g2 c, S.buf i = b ++ (g1 ++ e :: g2) :: c ∧
       (S'.buf i = b ++ (g1 ++ g2) :: c ∨ (b = [] ∧ g1 = [] ∧ g2 = [] ∧ S'.buf i = c)) ∧
       S'.mem = A.apply S.mem e ∧ ∀ a ∈ b.flatten, A.pass a e) := by
  cases h with
  | head hne =>
    unfold Sys.pop
    split
    · rename_i hb; exact absurd hb hne
    · rename_i c hb
      exact ⟨rfl, rfl, fun j hj ↦ by simp [hj], .inl ⟨c, hb, by simp, rfl⟩⟩
    · rename_i e c hb
      exact ⟨rfl, rfl, fun j hj ↦ by simp [hj], .inr ⟨[], [], e, [], c, by simp [hb],
        .inr ⟨rfl, rfl, rfl, by simp⟩, rfl, by simp⟩⟩
    · rename_i e g c _ hb
      exact ⟨rfl, rfl, fun j hj ↦ by simp [hj], .inr ⟨[], [], e, g, c, by simp [hb], .inl (by simp), rfl,
        by simp⟩⟩
  | @pass g e k j hk hj hp =>
    refine ⟨rfl, rfl, fun j' hj' ↦ by simp [hj'], .inr ⟨(S.buf i).take k, g.take j, e, g.drop (j + 1),
      (S.buf i).drop (k + 1), ?_, .inl ?_, rfl, ?_⟩⟩
    · have hg : g = g.take j ++ e :: g.drop (j + 1) := by
        conv => lhs; rw [← List.take_append_drop j g]
        rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp hj).1]
        rw [(List.getElem?_eq_some_iff.mp hj).2]
      rw [← hg]
      conv => lhs; rw [← List.take_append_drop k (S.buf i)]
      rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp hk).1,
        (List.getElem?_eq_some_iff.mp hk).2]
    · simp only [ite_true]
      have hlt := (List.getElem?_eq_some_iff.mp hk).1
      rw [List.set_eq_take_append_cons_drop]
      simp only [hlt, ↓reduceIte]
      simp [List.eraseIdx_eq_take_drop_succ]
    · intro a ha
      obtain ⟨g', hg', ha'⟩ := List.mem_flatten.mp ha
      obtain ⟨k', hk', hgk⟩ := List.getElem_of_mem hg'
      have hkk : k' < k := by simp at hk'; omega
      exact hp k' hkk g' (by rw [← hgk]; simp) a ha'

/-- **A flush, flat**: the buffer `P ++ e :: Q` becomes `P ++ Q`, memory takes `e`; each entry of `P` names no
byte of `X` that `e` names (an older group's by `pass`, a group-mate's by `TD`); each new group is within an old one. -/
theorem flush_flat (hL : Laws A R) {X : BitVec 64 → Prop} {S S' : Sys L M B G} {i : Nat} (h : Flush A i S S')
    (htd : ∀ g ∈ S.buf i, TD R X g) :
    (∀ g' ∈ S'.buf i, ∃ g ∈ S.buf i, g'.Sublist g) ∧
    ((S'.buf i).flatten = (S.buf i).flatten ∧ S'.mem = S.mem ∧ S.buf i ≠ [] ∨
     ∃ P e Q, (S.buf i).flatten = P ++ e :: Q ∧ (S'.buf i).flatten = P ++ Q ∧ S'.mem = A.apply S.mem e ∧
       ∀ a ∈ P, ∀ x, X x → R.Names e x → ¬ R.Names a x) := by
  obtain ⟨-, -, -, hc | ⟨b, g1, e, g2, c, hb, hb', hm, hp⟩⟩ := flush_shape h
  · obtain ⟨c, hb, hb', hm⟩ := hc
    rw [hb', hb]
    exact ⟨fun g hg ↦ ⟨g, List.mem_cons_of_mem _ hg, List.Sublist.refl _⟩, .inl ⟨by simp, hm, by simp⟩⟩
  · have hg := htd (g1 ++ e :: g2) (by rw [hb]; simp)
    refine ⟨?_, .inr ⟨b.flatten ++ g1, e, g2 ++ c.flatten, by rw [hb]; simp, ?_, hm, ?_⟩⟩
    · rcases hb' with hb' | ⟨rfl, rfl, rfl, hb'⟩
      · rw [hb', hb]
        intro g' hg'
        simp only [List.mem_append, List.mem_cons] at hg'
        rcases hg' with hg' | rfl | hg'
        · exact ⟨g', by simp [hg'], List.Sublist.refl _⟩
        · exact ⟨g1 ++ e :: g2, by simp, List.Sublist.append_left (List.sublist_cons_self e g2) g1⟩
        · exact ⟨g', by simp [hg'], List.Sublist.refl _⟩
      · rw [hb', hb]
        exact fun g' hg' ↦ ⟨g', by simp [hg'], List.Sublist.refl _⟩
    · rcases hb' with hb' | ⟨rfl, rfl, rfl, hb'⟩
      · rw [hb']; simp
      · rw [hb']; simp
    · intro a ha x hx hne hna
      rcases List.mem_append.mp ha with ha | ha
      · exact (hL.pass a e (hp a ha)).2.2.2 x hna hne
      · exact (List.pairwise_append.mp hg).2.2 a ha e List.mem_cons_self x hx hna hne

/-- **A thread's own flush keeps its view on `X`.** -/
theorem lv_flush {X : BitVec 64 → Prop} {P Q : List B} {e : B} (hd : ∀ a ∈ P, ∀ x, X x → R.Names e x → ¬ R.Names a x)
    {x : BitVec 64} (hx : X x) (d) :
    R.lv (P ++ Q) x (lastV (R.bytes e) x d) = R.lv (P ++ e :: Q) x d := by
  rw [lv_append, lv_append, lv_cons]
  by_cases hn : R.Names e x
  · rw [lv_off (fun a ha ↦ hd a ha x hx hn), lv_off (fun a ha ↦ hd a ha x hx hn)]
  · rw [lastV_nn hn, lastV_nn hn]

/-! ## Steps -/

/-- **A step of thread `i`, with the library's state**: `step_shape`'s cases; a mode change keeps the library's state,
a moving step leaves it at its successor's; a buffered step takes no region from the library on which another
thread's buffer holds an entry (`Step.exec`'s `gives`); a step on memory is a draining one, a futex wake, or a
woken thread's return. -/
theorem step_shape_lib {S S' : Sys L M B G} {i : Nat} {t : Thr L} (h : Step A i S S') (ht : S.thr i = some t) :
    (S'.mem = S.mem ∧ S'.buf = S.buf ∧ (∀ j, (S'.thr j).map Thr.st = (S.thr j).map Thr.st) ∧ S'.lib = S.lib) ∨
    (∃ g l es, ¬ A.direct t.st ∧ Moves A t.tb S.lib (t.st, S.view A i) g (l, es) ∧
      S'.mem = A.view S.mem (A.landed t.st g es) ∧
      S'.buf i = (if (A.held t.st g es).isEmpty then S.buf i else S.buf i ++ [A.held t.st g es]) ∧
      (∀ j, j ≠ i → S'.buf j = S.buf j) ∧ (S'.thr i).map Thr.st = some l ∧
      (∀ j, j ≠ i → (S'.thr j).map Thr.st = (S.thr j).map Thr.st) ∧ S'.lib = g ∧
      ∀ j, j ≠ i → ∀ e ∈ (S.buf j).flatten, ¬ A.gives S.lib g e) ∨
    (∃ g l es, S.buf i = [] ∧ Moves A t.tb S.lib (t.st, S.mem) g (l, es) ∧ S'.mem = A.view S.mem es ∧
      S'.buf i = [] ∧ (∀ j, j ≠ i → S'.buf j = S.buf j) ∧ (S'.thr i).map Thr.st = some l ∧
      (∀ j, j ≠ i → (S'.thr j).map Thr.st = (S.thr j).map Thr.st) ∧ S'.lib = g ∧
      (A.direct t.st ∨ A.wake t.st ≠ none ∨ t.mode = .woken)) ∨
    (∃ g l m o, A.spawn t.tb S.lib (t.st, S.mem) g (l, m) o) := by
  cases h with
  | exec ht' _ _ _ _ hd hmv hg =>
    rw [ht] at ht'; cases ht'
    exact .inr (.inl ⟨_, _, _, hd, hmv, rfl, by simp [Sys.set], fun j hj ↦ by simp [Sys.set, hj],
      by simp [Sys.set], fun j hj ↦ by simp [Sys.set, hj], rfl, hg⟩)
  | execD ht' _ _ _ hb hd hmv hv =>
    rw [ht] at ht'; cases ht'
    exact .inr (.inr (.inl ⟨_, _, _, hb, hmv, hv.symm, by simp [Sys.set], fun j hj ↦ by simp [Sys.set, hj],
      by simp [Sys.set], fun j hj ↦ by simp [Sys.set, hj], rfl, .inl hd⟩))
  | sleep ht' _ hb _ _ =>
    rw [ht] at ht'; cases ht'
    refine .inl ⟨rfl, ?_, fun j ↦ ?_, rfl⟩
    · funext j; by_cases hj : j = i
      · subst hj; simp [Sys.set, hb]
      · simp [Sys.set, hj]
    · by_cases hj : j = i
      · subst hj; simp [Sys.set, ht]
      · simp [Sys.set, hj]
  | wake W R ht' _ hb hw hmv hv _ _ _ =>
    rw [ht] at ht'; cases ht'
    refine .inr (.inr (.inl ⟨_, _, _, hb, hmv, hv.symm, hb, fun j _ ↦ rfl, by simp, fun j hj ↦ ?_, rfl,
      .inr (.inl (by rw [hw]; simp))⟩))
    simp only [hj, ↓reduceIte]
    split
    · cases S.thr j <;> rfl
    · split
      · cases S.thr j <;> rfl
      · rfl
  | spurious ht' _ =>
    rw [ht] at ht'; cases ht'
    refine .inl ⟨rfl, ?_, fun j ↦ ?_, rfl⟩
    · funext j; by_cases hj : j = i
      · subst hj; simp [Sys.set]
      · simp [Sys.set, hj]
    · by_cases hj : j = i
      · subst hj; simp [Sys.set, ht]
      · simp [Sys.set, hj]
  | resume ht' hm hb hmv hv =>
    rw [ht] at ht'; cases ht'
    exact .inr (.inr (.inl ⟨_, _, _, hb, hmv, hv.symm, by simp [Sys.set], fun j hj ↦ by simp [Sys.set, hj],
      by simp [Sys.set], fun j hj ↦ by simp [Sys.set, hj], rfl, .inr (.inr hm)⟩))
  | spawn j ht' _ _ _ hs =>
    rw [ht] at ht'; cases ht'
    exact .inr (.inr (.inr ⟨_, _, _, _, hs⟩))

/-- **A step of thread `i`**: modes only; or a buffered step on its view (the entries that land at once reaching
memory, the rest its buffer); or a step on memory with its buffer empty; or a spawn. Only thread `i`'s state,
its buffer and memory change, but modes. -/
theorem step_shape {S S' : Sys L M B G} {i : Nat} {t : Thr L} (h : Step A i S S') (ht : S.thr i = some t) :
    (S'.mem = S.mem ∧ S'.buf = S.buf ∧ ∀ j, (S'.thr j).map Thr.st = (S.thr j).map Thr.st) ∨
    (∃ g l es, ¬ A.direct t.st ∧ Moves A t.tb S.lib (t.st, S.view A i) g (l, es) ∧
      S'.mem = A.view S.mem (A.landed t.st g es) ∧
      S'.buf i = (if (A.held t.st g es).isEmpty then S.buf i else S.buf i ++ [A.held t.st g es]) ∧
      (∀ j, j ≠ i → S'.buf j = S.buf j) ∧ (S'.thr i).map Thr.st = some l ∧
      ∀ j, j ≠ i → (S'.thr j).map Thr.st = (S.thr j).map Thr.st) ∨
    (∃ g l es, S.buf i = [] ∧ Moves A t.tb S.lib (t.st, S.mem) g (l, es) ∧ S'.mem = A.view S.mem es ∧
      S'.buf i = [] ∧ (∀ j, j ≠ i → S'.buf j = S.buf j) ∧ (S'.thr i).map Thr.st = some l ∧
      ∀ j, j ≠ i → (S'.thr j).map Thr.st = (S.thr j).map Thr.st) ∨
    (∃ g l m o, A.spawn t.tb S.lib (t.st, S.mem) g (l, m) o) := by
  rcases step_shape_lib h ht with ⟨h1, h2, h3, -⟩ | ⟨g, l, es, h1, h2, h3, h4, h5, h6, h7, -⟩ |
      ⟨g, l, es, h1, h2, h3, h4, h5, h6, h7, -⟩ | h
  · exact .inl ⟨h1, h2, h3⟩
  · exact .inr (.inl ⟨g, l, es, h1, h2, h3, h4, h5, h6, h7⟩)
  · exact .inr (.inr (.inl ⟨g, l, es, h1, h2, h3, h4, h5, h6, h7⟩))
  · exact .inr (.inr (.inr h))

/-- A step's entries that join the buffer give its byte over the view, when those that land at once do not name
it. -/
theorem held_lv {t : L} {g : G} {es : List B} {x : BitVec 64} (h : ∀ e ∈ es, A.now t g e = true → ¬ R.Names e x)
    (d) : R.lv (A.held t g es) x d = R.lv es x d :=
  lv_filter _ (fun e he hp ↦ h e he (by simpa using hp)) d

theorem landed_lv {t : L} {g : G} {es : List B} {x : BitVec 64} (h : ∀ e ∈ es, A.now t g e = true → ¬ R.Names e x)
    (d) : R.lv (A.landed t g es) x d = d :=
  lv_off (fun e he ↦ h e (List.mem_filter.mp he).1 (List.mem_filter.mp he).2) d

end

/-! ## Fenced buffers -/

section
variable (R : Rd M B)

/-- A streaming store not yet fenced. -/
def Rd.Unf (a : B) : Prop := R.nt a = true ∧ R.fence a = false

/-- An `sfence` marker. -/
def Rd.Marker (f : B) : Prop := R.fence f = true ∧ R.nt f = false

/-- A plain entry: neither streaming nor a fence. -/
def Rd.Plain (a : B) : Prop := R.nt a = false ∧ R.fence a = false

/-- **Every streaming store of the buffer is fenced** by a marker in a later group (`Top.lean`'s `BufFenced`). -/
def Fenced : List (List B) → Prop
  | [] => True
  | g :: s => ((∃ a ∈ g, R.Unf a) → ∃ g' ∈ s, ∃ f ∈ g', R.Marker f) ∧ Fenced s

variable {R}

theorem fenced_snoc : ∀ (b : List (List B)) (es : List B), Fenced R b → (∀ a ∈ es, ¬ R.Unf a) →
    Fenced R (b ++ [es])
  | [], _, _, h => ⟨fun ⟨a, ha, hu⟩ ↦ absurd hu (h a ha), trivial⟩
  | _ :: s, es, ⟨h1, h2⟩, h => ⟨fun hu ↦ by
      obtain ⟨g', hg', f, hf, hm⟩ := h1 hu
      exact ⟨g', List.mem_append_left _ hg', f, hf, hm⟩, fenced_snoc s es h2 h⟩

/-- **A flush keeps the buffer fenced.** -/
theorem fenced_flush {A : Arch L M B G} (hL : Laws A R) {g1 g2 : List B} {e : B} {c : List (List B)} :
    ∀ (b : List (List B)), Fenced R (b ++ (g1 ++ e :: g2) :: c) → (∀ a ∈ b.flatten, A.pass a e) →
      Fenced R (b ++ (g1 ++ g2) :: c)
  | [], ⟨h1, h2⟩, _ => ⟨fun ⟨a, ha, hu⟩ ↦ h1 ⟨a, List.mem_append.mpr (by
      rcases List.mem_append.mp ha with h | h; exact .inl h; exact .inr (List.mem_cons_of_mem _ h)), hu⟩, h2⟩
  | h :: b, ⟨h1, h2⟩, hp => by
    refine ⟨fun hu ↦ ?_, fenced_flush hL b h2 (fun a ha ↦ hp a (by simp; exact .inr (List.mem_flatten.mp ha)))⟩
    obtain ⟨g', hg', f, hf, hm⟩ := h1 hu
    obtain ⟨a, ha, -⟩ := hu
    have hg'' : g' ∈ b ∨ g' = g1 ++ e :: g2 ∨ g' ∈ c := by
      have : g' ∈ b ++ (g1 ++ e :: g2) :: c := hg'
      simpa using this
    rcases hg'' with hg' | rfl | hg'
    · exact ⟨g', by simp [hg'], f, hf, hm⟩
    · simp only [List.mem_append, List.mem_cons] at hf
      rcases hf with hf | rfl | hf
      · exact ⟨g1 ++ g2, by simp, f, by simp [hf], hm⟩
      · have hpa := (hL.pass a f (hp a (by simp; exact .inl ha))).2.1
        rcases hpa with h' | h'
        · rw [hm.1] at h'; cases h'
        · rw [hm.2] at h'; cases h'
      · exact ⟨g1 ++ g2, by simp, f, by simp [hf], hm⟩
    · exact ⟨g', by simp [hg'], f, hf, hm⟩

theorem fenced_tail {g : List B} {s : List (List B)} (h : Fenced R (g :: s)) : Fenced R s := h.2

/-- **A plain entry lands after a fenced buffer only when no entry of it is left.** -/
theorem fenced_pass {A : Arch L M B G} (hL : Laws A R) {e : B} (he : R.nt e = false) :
    ∀ (b : List (List B)), Fenced R b → (∀ a ∈ b.flatten, A.pass a e) → b.flatten = []
  | [], _, _ => rfl
  | g :: s, ⟨h1, h2⟩, hp => by
    have hs : s.flatten = [] :=
      fenced_pass hL he s h2 (fun a ha ↦ hp a (by simp; exact .inr (List.mem_flatten.mp ha)))
    have hg : g = [] := by
      rcases g with _ | ⟨a, g⟩
      · rfl
      · exfalso
        have hpa := hL.pass a e (hp a (by simp))
        have hnt : R.nt a = true := by
          rcases hpa.2.2.1 with h | h
          · exact h
          · rw [he] at h; cases h
        have hu : R.Unf a := ⟨hnt, hpa.1⟩
        obtain ⟨g', hg', f, hf, hm⟩ := h1 ⟨a, List.mem_cons_self, hu⟩
        have hpf := (hL.pass f e (hp f (List.mem_flatten.mpr ⟨g', List.mem_cons_of_mem _ hg', hf⟩))).1
        rw [hm.1] at hpf; cases hpf
    simp [hg, hs]

end

end ProverAsm.Threads.Inv.Gen
