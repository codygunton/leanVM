import Csl2.Pool.Isa

/-!
# The rules of the logic, on our machine (any site)

What ownership rests on, proved once of `arch` (`Run.lean`'s `Step` and `Flush`, the x86 `Ent.Pass`):

- `step_cases`: a thread's move is its instruction on its view (buffered), or a locked one on memory, its buffer empty;
- `flush_cases`: a flush lands one entry `e`; every entry of an OLDER step lets it pass (`Ent.Pass`);
- `flush_view`: **a thread's own flush leaves its view as it was** (its entries of one step on distinct bytes);
- `view_pt`, `foldl_off`: **frame**: a view changes at a byte only by what lands on that byte;
- `plain_first`: **the handover at the flag's flush**: a plain entry lands only when no entry of an older step is
  left, unless that entry is a streaming store (dirty bytes of a streaming store can outlive the flag).
-/

namespace Csl2.Pool

open ProverAsm.Threads

variable {S : Site}

/-! ## Bytes -/

theorem put_pt {m m' : Mem} {q : Addr} (h : m q = m' q) (x : Addr × Option UInt8) : put m x q = put m' x q := by
  unfold put; split <;> simp_all

theorem apply_pt {q : Addr} (e : Ent) : ∀ {m m' : Mem}, m q = m' q → Ent.apply m e q = Ent.apply m' e q := by
  unfold Ent.apply
  induction e.bytes with
  | nil => intro m m' h; exact h
  | cons x l ih => intro m m' h; exact ih (put_pt h x)

theorem foldl_pt {q : Addr} (l : List Ent) : ∀ {m m' : Mem}, m q = m' q →
    l.foldl Ent.apply m q = l.foldl Ent.apply m' q := by
  induction l with
  | nil => intro m m' h; exact h
  | cons e l ih => intro m m' h; exact ih (apply_pt e h)

theorem put_foldl_off {q : Addr} : ∀ (bs : List (Addr × Option UInt8)), (∀ x ∈ bs, x.1 ≠ q) →
    ∀ m, bs.foldl put m q = m q := by
  intro bs
  induction bs with
  | nil => intro _ m; rfl
  | cons x l ih =>
    intro h m
    simp only [List.foldl_cons]
    rw [ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    simp [put, Ne.symm (h x List.mem_cons_self)]

theorem apply_off {q : Addr} (e : Ent) (h : ∀ x ∈ e.bytes, x.1 ≠ q) (m : Mem) : Ent.apply m e q = m q :=
  put_foldl_off e.bytes h m

theorem foldl_off {q : Addr} (l : List Ent) (h : ∀ e ∈ l, ∀ x ∈ e.bytes, x.1 ≠ q) :
    ∀ m, l.foldl Ent.apply m q = m q := by
  induction l with
  | nil => intro m; rfl
  | cons e l ih =>
    intro m
    simp only [List.foldl_cons]
    rw [ih (fun e' he' => h e' (List.mem_cons_of_mem _ he')), apply_off e (h e List.mem_cons_self)]

theorem apply_comm {e e' : Ent} (h : Disj e e') (m : Mem) :
    Ent.apply (Ent.apply m e) e' = Ent.apply (Ent.apply m e') e := by
  funext q
  by_cases hq : ∀ x ∈ e'.bytes, x.1 ≠ q
  · rw [apply_off e' hq]
    exact apply_pt e (apply_off e' hq m).symm
  · have hq' : ∀ x ∈ e.bytes, x.1 ≠ q := by
      intro x hx hxq
      apply hq
      intro y hy hyq
      exact h x hx y hy (hxq.trans hyq.symm)
    rw [apply_off e hq']
    exact apply_pt e' (apply_off e hq' m)

theorem foldl_move (e : Ent) (s : List Ent) : ∀ (p : List Ent), (∀ a ∈ p, Disj a e) → ∀ m,
    (p ++ e :: s).foldl Ent.apply m = (p ++ s).foldl Ent.apply (Ent.apply m e) := by
  intro p
  induction p with
  | nil => intro _ m; rfl
  | cons a p ih =>
    intro h m
    simp only [List.cons_append, List.foldl_cons]
    rw [ih (fun a' ha' => h a' (List.mem_cons_of_mem _ ha')), apply_comm (h a List.mem_cons_self)]

/-- The view with the buffer `b`. -/
def vw (m : Mem) (b : List (List Ent)) : Mem := b.flatten.foldl Ent.apply m

theorem view_eq (St : Sys TL Mem Ent Unit) (i : Nat) : St.view (arch S) i = vw St.mem (St.buf i) := rfl

theorem vw_nil {m : Mem} {b : List (List Ent)} (h : b.flatten = []) : vw m b = m := by simp [vw, h]

theorem view_pt {q : Addr} {m m' : Mem} (b : List (List Ent)) (h : m q = m' q) : vw m b q = vw m' b q :=
  foldl_pt _ h

theorem agree_pt {X : Addr → Prop} {m m' : Mem} (b : List (List Ent)) (h : Agree X m m') :
    Agree X (vw m b) (vw m' b) := fun a ha => view_pt b (h a ha)

theorem agree_foldl {X : Addr → Prop} {m m' : Mem} (l : List Ent) (h : Agree X m m') :
    Agree X (l.foldl Ent.apply m) (l.foldl Ent.apply m') := fun a ha => foldl_pt l (h a ha)

/-! ## Steps -/

theorem next_w (l : TL) (m : Mem) : (next S l m).1.w = l.w := by
  unfold next; split <;> (try split) <;> rfl

theorem moves_next {tb : BitVec 64} {l l' : TL} {m : Mem} {es : List Ent} {g : Unit}
    (h : Moves (arch S) tb () (l, m) g (l', es)) :
    (prog S l.w l.pc).isHalt = false ∧ (l', es) = next S l m := by
  obtain ⟨⟨hh, -⟩, hP⟩ := h
  exact ⟨hh, hP (fun _ x => x = next S l m) ⟨hh, rfl⟩⟩

theorem moves_of {tb : BitVec 64} {l : TL} {m : Mem} (h : (prog S l.w l.pc).isHalt = false) :
    Moves (arch S) tb () (l, m) () ((next S l m).1, (next S l m).2) :=
  ⟨⟨h, trivial⟩, fun _ hP => hP.2⟩

theorem filter_now (l : TL) (es : List Ent) : (arch S).landed l () es = [] := by
  simp [Arch.landed, arch]

theorem filter_held (l : TL) (es : List Ent) : (arch S).held l () es = es := by
  simp [Arch.held, arch]

/-- **A thread's move**: its instruction on its view, the entries joining its buffer; or a locked instruction on
memory, its buffer empty. -/
theorem step_cases {St St' : Sys TL Mem Ent Unit} {i : Nat} {t : Thr TL} (h : Step (arch S) i St St')
    (ht : St.thr i = some t) (hm : t.mode = .run) :
    (prog S t.st.w t.st.pc).isHalt = false ∧
    (((prog S t.st.w t.st.pc).locked = false ∧
        St' = St.set i { t with st := (next S t.st (vw St.mem (St.buf i))).1 } St.mem
          (if (next S t.st (vw St.mem (St.buf i))).2.isEmpty then St.buf i
            else St.buf i ++ [(next S t.st (vw St.mem (St.buf i))).2]) ()) ∨
     ((prog S t.st.w t.st.pc).locked = true ∧ St.buf i = [] ∧
        St' = St.set i { t with st := (next S t.st St.mem).1 }
          ((next S t.st St.mem).2.foldl Ent.apply St.mem) [] ())) := by
  cases h with
  | exec ht' _ _ _ _ hd hmv _ =>
    rw [ht] at ht'; cases ht'
    obtain ⟨hh, he⟩ := moves_next hmv
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp he
    refine ⟨hh, .inl ⟨by simpa [arch] using hd, ?_⟩⟩
    rw [filter_now, filter_held]
    rfl
  | execD ht' _ _ _ hb hd hmv hv =>
    rw [ht] at ht'; cases ht'
    obtain ⟨hh, he⟩ := moves_next hmv
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp he
    refine ⟨hh, .inr ⟨by simpa [arch] using hd, hb, ?_⟩⟩
    subst hv
    rfl
  | sleep _ _ _ hw _ => simp [arch] at hw
  | wake _ _ _ _ _ hw => simp [arch] at hw
  | spurious ht' hm' => rw [ht] at ht'; cases ht'; simp_all
  | resume ht' hm' => rw [ht] at ht'; cases ht'; simp_all
  | spawn _ _ _ _ _ hs => exact absurd hs (by simp [arch])

/-! ## Flushes -/

/-- **A flush**: an empty oldest group goes, or one entry `e` lands; every entry of an older group lets it pass. -/
theorem flush_cases {St St' : Sys TL Mem Ent Unit} {i : Nat} (h : Flush (arch S) i St St') :
    St'.thr = St.thr ∧ (∀ j, j ≠ i → St'.buf j = St.buf j) ∧
    ((∃ c, St.buf i = [] :: c ∧ St'.buf i = c ∧ St'.mem = St.mem) ∨
     ∃ b g1 e g2 c, St.buf i = b ++ (g1 ++ e :: g2) :: c ∧
       (St'.buf i = b ++ (g1 ++ g2) :: c ∨ (b = [] ∧ g1 = [] ∧ g2 = [] ∧ St'.buf i = c)) ∧
       St'.mem = Ent.apply St.mem e ∧ ∀ a ∈ b.flatten, Ent.Pass a e) := by
  cases h with
  | head hne =>
    unfold Sys.pop
    split
    · rename_i hb; exact absurd hb hne
    · rename_i c hb
      exact ⟨rfl, fun j hj => by simp [hj], .inl ⟨c, hb, by simp, rfl⟩⟩
    · rename_i e c hb
      refine ⟨rfl, fun j hj => by simp [hj], .inr ⟨[], [], e, [], c, by simp [hb], .inr ⟨rfl, rfl, rfl, by simp⟩,
        rfl, by simp⟩⟩
    · rename_i e g c _ hb
      refine ⟨rfl, fun j hj => by simp [hj], .inr ⟨[], [], e, g, c, by simp [hb], .inl (by simp), rfl,
        by simp⟩⟩
  | @pass g e k j hk hj hp =>
    refine ⟨rfl, fun j' hj' => by simp [hj'], .inr ⟨(St.buf i).take k, g.take j, e, g.drop (j + 1),
      (St.buf i).drop (k + 1), ?_, .inl ?_, rfl, ?_⟩⟩
    · have hg : g = g.take j ++ e :: g.drop (j + 1) := by
        conv => lhs; rw [← List.take_append_drop j g]
        rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp hj).1]
        rw [(List.getElem?_eq_some_iff.mp hj).2]
      rw [← hg]
      conv => lhs; rw [← List.take_append_drop k (St.buf i)]
      rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp hk).1,
        (List.getElem?_eq_some_iff.mp hk).2]
    · simp only [ite_true]
      have hlt := (List.getElem?_eq_some_iff.mp hk).1
      rw [List.set_eq_take_append_cons_drop, if_pos hlt]
      simp [List.eraseIdx_eq_take_drop_succ]
    · intro a ha
      obtain ⟨g', hg', ha'⟩ := List.mem_flatten.mp ha
      obtain ⟨k', hk', hgk⟩ := List.getElem_of_mem hg'
      have hkk : k' < k := by simp at hk'; omega
      exact hp k' hkk g' (by rw [← hgk]; simp) a ha'

theorem flatten_split {b c : List (List Ent)} {g1 g2 : List Ent} {e : Ent} :
    (b ++ (g1 ++ e :: g2) :: c).flatten = (b.flatten ++ g1) ++ e :: (g2 ++ c.flatten) := by simp

theorem flatten_split' {b c : List (List Ent)} {g1 g2 : List Ent} :
    (b ++ (g1 ++ g2) :: c).flatten = (b.flatten ++ g1) ++ (g2 ++ c.flatten) := by simp

/-- Groups whose entries name distinct bytes. -/
def DisjG (b : List (List Ent)) : Prop := ∀ g ∈ b, g.Pairwise Disj

/-- **The entries of a flush's new buffer were in the old one**, and its groups still name distinct bytes. -/
theorem flush_sub {St St' : Sys TL Mem Ent Unit} {i : Nat} (h : Flush (arch S) i St St') (hd : DisjG (St.buf i)) :
    (∀ e ∈ (St'.buf i).flatten, e ∈ (St.buf i).flatten) ∧ DisjG (St'.buf i) := by
  obtain ⟨-, -, hc | ⟨b, g1, e, g2, c, hb, hb', -, -⟩⟩ := flush_cases h
  · obtain ⟨c, hb, hb', -⟩ := hc
    rw [hb', hb]
    exact ⟨fun e he => by simp only [List.flatten_cons, List.nil_append]; exact he, fun g hg => hd g (by rw [hb]; exact List.mem_cons_of_mem _ hg)⟩
  · rw [hb] at hd ⊢
    rcases hb' with hb' | ⟨rfl, rfl, rfl, hb'⟩
    · rw [hb']
      refine ⟨fun x hx => ?_, fun g hg => ?_⟩
      · simp only [List.flatten_append, List.flatten_cons, List.mem_append, List.mem_cons] at hx ⊢
        rcases hx with hx | (hx | hx) | hx <;> simp_all
      · simp only [List.mem_append, List.mem_cons] at hg
        rcases hg with hg | rfl | hg
        · exact hd g (by simp [hg])
        · exact ((hd _ (by simp)).sublist (List.Sublist.append_left (List.sublist_cons_self e g2) g1))
        · exact hd g (by simp [hg])
    · rw [hb']
      exact ⟨fun x hx => by simp only [List.nil_append, List.flatten_cons]; exact List.mem_append.mpr (.inr hx), fun g hg => hd g (by simp [hg])⟩

/-- **A thread's own flush leaves its view as it was**: the landed entry names no byte of the entries it passed. -/
theorem flush_view {St St' : Sys TL Mem Ent Unit} {i : Nat} (h : Flush (arch S) i St St') (hd : DisjG (St.buf i)) :
    vw St'.mem (St'.buf i) = vw St.mem (St.buf i) := by
  obtain ⟨-, -, hc | ⟨b, g1, e, g2, c, hb, hb', hm, hp⟩⟩ := flush_cases h
  · obtain ⟨c, hb, hb', hm⟩ := hc
    simp [vw, hb, hb', hm]
  · have hdis : ∀ a ∈ b.flatten ++ g1, Disj a e := by
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact (hp a ha).2.2.2
      · have := hd (g1 ++ e :: g2) (by rw [hb]; simp)
        exact (List.pairwise_append.mp this).2.2 a ha e List.mem_cons_self
    unfold vw
    rw [hb, flatten_split, foldl_move e _ _ hdis, hm]
    rcases hb' with hb' | ⟨rfl, rfl, rfl, hb'⟩
    · rw [hb', flatten_split']
    · rw [hb']; simp

/-- **The handover rule**: a plain entry lands only when every entry of the older groups is a streaming store. -/
theorem plain_first {a e : Ent} (he : e.nt = false) (hp : Ent.Pass a e) : a.nt = true := by
  rcases hp.2.2.1 with h | h
  · exact h
  · simp_all

end Csl2.Pool
