import ProverX64V3Clmul.Runtime.Threads.Pool.Inv

/-!
# The store buffers and the pool's two words (threads, step 2)

`Settled` (`Pool/Inv.lean`) is about memory, and memory changes when an entry of a store buffer lands. The clause
here says what the buffers may hold of the entry word and `exited`, the two words of the balance:

- no worker's buffer holds a byte of them: a worker writes them only by locked instructions, which drain its buffer
  and write memory at once;
- thread 0's buffer holds at most the opening's two stores of `0`, to `exited` and then to the entry word, each a
  whole word in one plain entry, in different steps' groups (`one`: no group holds two such entries). While either
  is buffered, the entry word is closed and no worker is joined; while only the entry word's is, `exited` is `0`.

Plain entries reach memory in their order (`Ent.Pass` lets an entry pass an older one only when one of the two is a
streaming store), so the store to `exited` lands first, while the entry word is closed and no worker joined
(`Settled`'s second case), and the store to the entry word lands on `exited = 0`, which makes both words `0` with no
worker joined (`settled_zero`).

- `flush_split`: a flush lands one entry `e` of the thread's buffer, its entries `A ++ e :: B` before and `A ++ B`
  after, each of `A` an entry that lets `e` pass or one of `e`'s own group;
- `bufC_flush`: **every flush keeps `BufC` and `Settled` together**.
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverX64V3Clmul.Pool
open ProverAsm.Threads.DrainWalk (wordOf_tr in_lt)

/-! ## Entries on the words -/

/-- The entry holds a byte of the entry word or of `exited`. -/
def OnWords (p : BitVec 64) (e : Ent) : Prop := ∃ x ∈ e.bytes, WordByte p x.1

/-- **A plain store of `0` to the whole word at `a`**: every byte the entry holds is one of the word's, with `0`, and
it holds all eight. -/
structure IsZ (a : BitVec 64) (e : Ent) : Prop where
  nt : e.nt = false
  fence : e.fence = false
  bytes : ∀ x ∈ e.bytes, InRange a 8 x.1 ∧ x.2 = some 0
  all : ∀ i < 8, ∃ x ∈ e.bytes, x.1 = a + BitVec.ofNat 64 i

open Classical in
/-- The entries of the buffer `b` on the words, oldest first. -/
noncomputable def wordEnts (p : BitVec 64) (b : List (List Ent)) : List Ent :=
  b.flatten.filter fun e ↦ decide (OnWords p e)

open Classical in
/-- **The buffer clause** of the pool at `p` with the threads below `T`. -/
structure BufC (J : Nat → Prop) (T : Nat) (p : BitVec 64) {G : Type} (S : Sys MachineState DataMem Ent G) :
    Prop where
  workers : ∀ j, j ≠ 0 → ∀ g ∈ S.buf j, ∀ e ∈ g, ¬ OnWords p e
  one : ∀ g ∈ S.buf 0, (g.filter fun e ↦ decide (OnWords p e)).length ≤ 1
  shape : wordEnts p (S.buf 0) = [] ∨
    (∃ e, wordEnts p (S.buf 0) = [e] ∧ IsZ (entryAt p) e ∧ (wordsAt S.mem p).exited = 0) ∨
    (∃ e₁ e₂, wordEnts p (S.buf 0) = [e₁, e₂] ∧ IsZ (exitedAt p) e₁ ∧ IsZ (entryAt p) e₂) ∨
    ∃ e, wordEnts p (S.buf 0) = [e] ∧ IsZ (exitedAt p) e
  quiet : wordEnts p (S.buf 0) ≠ [] → Closed (wordsAt S.mem p).entry ∧ joinedAny J T = 0

/-! ## Bytes -/

theorem exited_not_entry {p q : BitVec 64} (h : InRange (exitedAt p) 8 q) : ¬ InRange (entryAt p) 8 q := by
  unfold InRange exitedAt entryAt at *; bv_omega

theorem entry_not_exited' {p q : BitVec 64} (h : InRange (entryAt p) 8 q) : ¬ InRange (exitedAt p) 8 q := by
  unfold InRange exitedAt entryAt at *; bv_omega

/-- Bytes that name no `q` leave `q` as it was. -/
theorem get_foldl_off (q : BitVec 64) :
    ∀ (bs : List (BitVec 64 × Option UInt8)) (m : DataMem), (∀ x ∈ bs, x.1 ≠ q) → (bs.foldl put m).get? q = m.get? q
  | [], _, _ => rfl
  | x :: bs, m, h => by
    rw [List.foldl_cons, get_foldl_off q bs _ fun y hy ↦ h y (List.mem_cons_of_mem _ hy), get_put]
    simp [h x List.mem_cons_self]

/-- Bytes that name `q`, each with `v`, land `v` at `q`. -/
theorem get_foldl_on (q : BitVec 64) (v : Option UInt8) :
    ∀ (bs : List (BitVec 64 × Option UInt8)) (m : DataMem), (∃ x ∈ bs, x.1 = q) → (∀ x ∈ bs, x.1 = q → x.2 = v) →
      (bs.foldl put m).get? q = v
  | [], _, ⟨_, h, _⟩, _ => absurd h List.not_mem_nil
  | x :: bs, m, hq, hv => by
    rw [List.foldl_cons]
    by_cases hb : ∃ y ∈ bs, y.1 = q
    · exact get_foldl_on q v bs _ hb fun y hy ↦ hv y (List.mem_cons_of_mem _ hy)
    · have hx : x.1 = q := by
        obtain ⟨y, hy, e⟩ := hq
        rcases List.mem_cons.1 hy with rfl | hy
        · exact e
        · exact absurd ⟨y, hy, e⟩ hb
      rw [get_foldl_off q bs _ fun y hy e ↦ hb ⟨y, hy, e⟩, get_put]
      simp only [hx, ↓reduceIte]
      exact hv x List.mem_cons_self hx

theorem wordOf_zero {d : DataMem} {a : BitVec 64} {n : Nat} (h : ∀ i < n, d.get? (a + BitVec.ofNat 64 i) = some 0) :
    wordOf d a n = 0 := by
  unfold wordOf
  refine List.sum_eq_zero fun x hx ↦ ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  rw [h i (List.mem_range.1 hi)]
  simp

/-- **A whole store of `0` to the word at `a` landing** makes the word `0`. -/
theorem apply_zero {a : BitVec 64} {e : Ent} (h : IsZ a e) (m : DataMem) : wordOf (Ent.apply m e) a 8 = 0 :=
  wordOf_zero fun i hi ↦ by
    rw [apply_eq]
    exact get_foldl_on _ _ _ _ (h.all i hi) fun x hx _ ↦ (h.bytes x hx).2

/-- An entry off the word at `a` leaves it as it was. -/
theorem apply_off {a : BitVec 64} {e : Ent} (h : ∀ x ∈ e.bytes, ¬ InRange a 8 x.1) (m : DataMem) :
    wordOf (Ent.apply m e) a 8 = wordOf m a 8 :=
  wordOf_tr fun i hi ↦ apply_get _ _ _ fun x hx hxq ↦ h x hx (hxq ▸ in_lt hi (by decide))

/-! ## A flush, as lists -/

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- **A flush lands one entry `e` of thread `j`'s buffer, or none**: the buffer's entries `A ++ e :: B` before and
`A ++ B` after, each entry of `A` one that lets `e` pass or one before `e` in its group; every group after is part of
a group before, and the other buffers and the threads are as they were. -/
theorem flush_split {S S' : Sys MachineState DataMem Ent G} {j : Nat} (h : Flush (arch lib Call Spawn) j S S') :
    S'.thr = S.thr ∧ (∀ j', j' ≠ j → S'.buf j' = S.buf j') ∧ (∀ g' ∈ S'.buf j, ∃ g ∈ S.buf j, g'.Sublist g) ∧
    ((S'.mem = S.mem ∧ (S'.buf j).flatten = (S.buf j).flatten) ∨
      ∃ A e B, (S.buf j).flatten = A ++ e :: B ∧ (S'.buf j).flatten = A ++ B ∧ S'.mem = Ent.apply S.mem e ∧
        ∀ a ∈ A, Ent.Pass a e ∨ ∃ g ∈ S.buf j, ∃ i, g[i]? = some e ∧ a ∈ g.take i) := by
  cases h with
  | head _ =>
    rcases hb : S.buf j with _ | ⟨_ | ⟨e, _ | ⟨e', g⟩⟩, rest⟩
    · have hp : S.pop (arch lib Call Spawn) j = S := by simp only [Sys.pop, hb]
      rw [hp, hb]
      exact ⟨rfl, fun _ _ ↦ rfl, fun g' h ↦ ⟨g', h, .refl _⟩, .inl ⟨rfl, rfl⟩⟩
    · have hp : S.pop (arch lib Call Spawn) j = ⟨S.mem, S.thr, fun j' ↦ if j' = j then rest else S.buf j', S.lib⟩ := by
        simp only [Sys.pop, hb]
      rw [hp]
      refine ⟨rfl, fun j' h ↦ by simp [h], fun g' h ↦ ⟨g', List.mem_cons_of_mem _ (by simpa using h), .refl _⟩,
        .inl ⟨rfl, by simp⟩⟩
    · have hp : S.pop (arch lib Call Spawn) j =
          ⟨Ent.apply S.mem e, S.thr, fun j' ↦ if j' = j then rest else S.buf j', S.lib⟩ := by
        simp only [Sys.pop, hb]; rfl
      rw [hp]
      refine ⟨rfl, fun j' h ↦ by simp [h], fun g' h ↦ ⟨g', List.mem_cons_of_mem _ (by simpa using h), .refl _⟩,
        .inr ⟨[], e, rest.flatten, by simp, by simp, rfl, fun a h ↦ absurd h List.not_mem_nil⟩⟩
    · have hp : S.pop (arch lib Call Spawn) j =
          ⟨Ent.apply S.mem e, S.thr, fun j' ↦ if j' = j then (e' :: g) :: rest else S.buf j', S.lib⟩ := by
        simp only [Sys.pop, hb]; rfl
      rw [hp]
      refine ⟨rfl, fun j' h ↦ by simp [h], fun g' h ↦ ?_,
        .inr ⟨[], e, (e' :: g) ++ rest.flatten, by simp, by simp, rfl, fun a h ↦ absurd h List.not_mem_nil⟩⟩
      simp only [ite_true] at h
      rcases List.mem_cons.1 h with rfl | h
      · exact ⟨e :: e' :: g, List.mem_cons_self, (List.sublist_cons_self _ _)⟩
      · exact ⟨g', List.mem_cons_of_mem _ h, .refl _⟩
  | @pass g e k i hk hi hp =>
    have hkl : k < (S.buf j).length := (List.getElem?_eq_some_iff.1 hk).1
    have hgk : (S.buf j)[k] = g := (List.getElem?_eq_some_iff.1 hk).2
    have hil : i < g.length := (List.getElem?_eq_some_iff.1 hi).1
    have hgi : g[i] = e := (List.getElem?_eq_some_iff.1 hi).2
    have eb : S.buf j = (S.buf j).take k ++ g :: (S.buf j).drop (k + 1) := by
      conv_lhs => rw [← List.take_append_drop k (S.buf j), List.drop_eq_getElem_cons hkl, hgk]
    have eg : g = g.take i ++ e :: g.drop (i + 1) := by
      conv_lhs => rw [← List.take_append_drop i g, List.drop_eq_getElem_cons hil, hgi]
    refine ⟨rfl, fun j' h ↦ by simp [h], fun g' h ↦ ?_, .inr ⟨((S.buf j).take k).flatten ++ g.take i, e,
      g.drop (i + 1) ++ ((S.buf j).drop (k + 1)).flatten, ?_, ?_, rfl, fun a ha ↦ ?_⟩⟩
    · simp only [ite_true] at h
      rcases List.mem_or_eq_of_mem_set h with h | rfl
      · exact ⟨g', h, .refl _⟩
      · exact ⟨g, List.mem_of_getElem? hk, List.eraseIdx_sublist _ _⟩
    · conv_lhs => rw [eb, eg]
      simp
    · simp only [ite_true]
      rw [List.set_eq_take_append_cons_drop]
      simp only [hkl, ↓reduceIte, List.eraseIdx_eq_take_drop_succ]
      simp
    · rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨g', hg', ha'⟩ := List.mem_flatten.1 ha
        obtain ⟨k', hk'⟩ := List.mem_iff_getElem?.1 hg'
        rw [List.getElem?_take] at hk'
        split at hk'
        · exact .inl (hp k' (by omega) g' hk' a ha')
        · cases hk'
      · exact .inr ⟨g, List.mem_of_getElem? hk, i, hi, ha⟩

end

/-! ## The clause through a flush -/

open Classical in
theorem filter_two {p : BitVec 64} {g : List Ent} {e a : Ent} {i : Nat} (hi : g[i]? = some e) (ha : a ∈ g.take i)
    (he : OnWords p e) (haw : OnWords p a) : 2 ≤ (g.filter fun e ↦ decide (OnWords p e)).length := by
  have hil : i < g.length := (List.getElem?_eq_some_iff.1 hi).1
  have eg : g = g.take i ++ e :: g.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i g, List.drop_eq_getElem_cons hil, (List.getElem?_eq_some_iff.1 hi).2]
  rw [eg, List.filter_append, List.filter_cons]
  simp only [decide_eq_true he, ↓reduceIte, List.length_append, List.length_cons]
  have : 0 < ((g.take i).filter fun e ↦ decide (OnWords p e)).length :=
    List.length_pos_of_mem (List.mem_filter.2 ⟨ha, decide_eq_true haw⟩)
  omega

theorem isZ_on {p : BitVec 64} {e : Ent} (h : IsZ (exitedAt p) e ∨ IsZ (entryAt p) e) : e.nt = false :=
  h.elim (·.nt) (·.nt)

open Classical in
/-- The words' entries of a thread 0 buffer in the clause are plain stores of `0`. -/
theorem wordEnts_isZ {J : Nat → Prop} {T : Nat} {p : BitVec 64} {G : Type} {S : Sys MachineState DataMem Ent G}
    (hc : BufC J T p S) {e : Ent} (he : e ∈ wordEnts p (S.buf 0)) : IsZ (exitedAt p) e ∨ IsZ (entryAt p) e := by
  rcases hc.shape with h | ⟨e', h, hz, -⟩ | ⟨e₁, e₂, h, h₁, h₂⟩ | ⟨e', h, hz⟩ <;> rw [h] at he
  · cases he
  · rw [List.mem_singleton.1 he]; exact .inr hz
  · rcases List.mem_cons.1 he with rfl | he
    · exact .inl h₁
    · rw [List.mem_singleton.1 he]; exact .inr h₂
  · rw [List.mem_singleton.1 he]; exact .inl hz

open Classical in
theorem mem_wordEnts {p : BitVec 64} {b : List (List Ent)} {e : Ent} {g : List Ent} (hg : g ∈ b) (he : e ∈ g)
    (hw : OnWords p e) : e ∈ wordEnts p b :=
  List.mem_filter.2 ⟨List.mem_flatten.2 ⟨g, hg, he⟩, decide_eq_true hw⟩

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

open Classical in
/-- **Every flush keeps the buffer clause and the settled pool.** -/
theorem bufC_flush {J : Nat → Prop} {T : Nat} {p : BitVec 64} {S S' : Sys MachineState DataMem Ent G}
    {j : Nat} (hc : BufC J T p S) (hs : Settled J T p S) (h : Flush (arch lib Call Spawn) j S S') :
    BufC J T p S' ∧ Settled J T p S' := by
  obtain ⟨-, hoth, hsub, hcase⟩ := flush_split h
  -- the groups of a buffer after are parts of groups before
  have hmem : ∀ j' e, (∃ g ∈ S'.buf j', e ∈ g) → ∃ g ∈ S.buf j', e ∈ g := fun j' e ⟨g', hg', he⟩ ↦ by
    by_cases hj : j' = j
    · subst hj; obtain ⟨g, hg, hs⟩ := hsub g' hg'; exact ⟨g, hg, hs.subset he⟩
    · rw [hoth j' hj] at hg'; exact ⟨g', hg', he⟩
  have hone : ∀ g' ∈ S'.buf 0, (g'.filter fun e ↦ decide (OnWords p e)).length ≤ 1 := fun g' hg' ↦ by
    by_cases hj : j = 0
    · subst hj
      obtain ⟨g, hg, hs⟩ := hsub g' hg'
      exact Nat.le_trans (hs.filter _).length_le (hc.one g hg)
    · rw [hoth 0 (Ne.symm hj)] at hg'; exact hc.one g' hg'
  have hwk : ∀ j', j' ≠ 0 → ∀ g ∈ S'.buf j', ∀ e ∈ g, ¬ OnWords p e := fun j' hj' g hg e he ↦ by
    obtain ⟨g₀, hg₀, he₀⟩ := hmem j' e ⟨g, hg, he⟩
    exact hc.workers j' hj' g₀ hg₀ e he₀
  -- the words as they were, and the entries on them
  have keep : (wordsAt S'.mem p).entry = (wordsAt S.mem p).entry → (wordsAt S'.mem p).exited = (wordsAt S.mem p).exited →
      wordEnts p (S'.buf 0) = wordEnts p (S.buf 0) → BufC J T p S' ∧ Settled J T p S' := fun he hx hw ↦ by
    refine ⟨⟨hwk, hone, ?_, ?_⟩, settled_same hs (fun _ _ ↦ Iff.rfl) he hx⟩
    · rw [hw, hx]; exact hc.shape
    · rw [hw, he]; exact hc.quiet
  rcases hcase with ⟨hm, hfl⟩ | ⟨A, e, B, hb, hb', hm, hA⟩
  · refine keep (by simp [wordsAt, hm]) (by simp [wordsAt, hm]) ?_
    by_cases hj : j = 0
    · subst hj; simp only [wordEnts, hfl]
    · rw [hoth 0 (Ne.symm hj)]
  by_cases hew : OnWords p e
  swap
  · -- an entry off the words
    have h1 : ∀ x ∈ e.bytes, ¬ InRange (entryAt p) 8 x.1 := fun x hx h' ↦ hew ⟨x, hx, .inl h'⟩
    have h2 : ∀ x ∈ e.bytes, ¬ InRange (exitedAt p) 8 x.1 := fun x hx h' ↦ hew ⟨x, hx, .inr h'⟩
    refine keep (by show wordOf S'.mem _ 8 = _; rw [hm]; exact apply_off h1 _)
      (by show wordOf S'.mem _ 8 = _; rw [hm]; exact apply_off h2 _) ?_
    by_cases hj : j = 0
    · subst hj; simp [wordEnts, hb, hb', List.filter_append, hew]
    · rw [hoth 0 (Ne.symm hj)]
  -- an entry on the words: thread 0's, the first of its entries on the words
  have hj : j = 0 := by
    by_contra hj
    have he : e ∈ (S.buf j).flatten := by rw [hb]; simp
    obtain ⟨g, hg, he'⟩ := List.mem_flatten.1 he
    exact hc.workers j hj g hg e he' hew
  subst hj
  have hz := wordEnts_isZ hc (e := e) (List.mem_filter.2 ⟨by rw [hb]; simp, decide_eq_true hew⟩)
  have hAw : ∀ a ∈ A, ¬ OnWords p a := fun a ha haw ↦ by
    have haz := wordEnts_isZ hc (e := a) (List.mem_filter.2 ⟨by rw [hb]; simp [ha], decide_eq_true haw⟩)
    rcases hA a ha with hp | ⟨g, hg, i, hi, ha'⟩
    · have := hp.2.2
      rw [isZ_on haz, isZ_on hz] at this
      simp at this
    · exact absurd (hc.one g hg) (by have := filter_two hi ha' hew haw; omega)
  have hfA : (A.filter fun e ↦ decide (OnWords p e)) = [] :=
    List.filter_eq_nil_iff.2 fun a ha ↦ by simpa using hAw a ha
  have hw : wordEnts p (S.buf 0) = e :: B.filter fun e ↦ decide (OnWords p e) := by
    simp only [wordEnts, hb, List.filter_append, hfA, List.filter_cons, decide_eq_true hew, ↓reduceIte,
      List.nil_append]
  have hw' : wordEnts p (S'.buf 0) = B.filter fun e ↦ decide (OnWords p e) := by
    simp only [wordEnts, hb', List.filter_append, hfA, List.nil_append]
  rcases hc.shape with h0 | ⟨e', h1, hz', hx⟩ | ⟨e₁, e₂, h2, hz₁, hz₂⟩ | ⟨e₃, h3, hz₃⟩
  · rw [hw] at h0; cases h0
  · -- the store of `0` to the entry word lands on `exited = 0`
    rw [hw, List.cons.injEq] at h1
    obtain ⟨rfl, hB⟩ := h1
    have hq := (hc.quiet (by rw [hw]; simp)).2
    have hent : (wordsAt S'.mem p).entry = 0 := by show wordOf S'.mem _ 8 = 0; rw [hm]; exact apply_zero hz' _
    have hex : (wordsAt S'.mem p).exited = 0 := by
      show wordOf S'.mem _ 8 = 0
      rw [hm, apply_off fun x hx ↦ entry_not_exited' (hz'.bytes x hx).1]
      exact hx
    refine ⟨⟨hwk, hone, .inl (by rw [hw', hB]), fun h ↦ absurd (by rw [hw', hB]) h⟩, settled_zero hent hex hq⟩
  · -- the store of `0` to `exited` lands while the entry word is closed and no worker is joined
    rw [hw, List.cons.injEq] at h2
    obtain ⟨rfl, hB⟩ := h2
    obtain ⟨hcl, hq⟩ := hc.quiet (by rw [hw]; simp)
    have hent : (wordsAt S'.mem p).entry = (wordsAt S.mem p).entry := by
      show wordOf S'.mem _ 8 = _
      rw [hm]; exact apply_off (fun x hx ↦ exited_not_entry (hz₁.bytes x hx).1) _
    have hex : (wordsAt S'.mem p).exited = 0 := by show wordOf S'.mem _ 8 = 0; rw [hm]; exact apply_zero hz₁ _
    refine ⟨⟨hwk, hone, .inr (.inl ⟨e₂, by rw [hw', hB], hz₂, hex⟩), fun _ ↦ ⟨hent ▸ hcl, hq⟩⟩,
      .inr ⟨hent ▸ hcl, hq⟩⟩
  · -- the store of `0` to `exited` lands before the store to the entry word is buffered
    rw [hw, List.cons.injEq] at h3
    obtain ⟨rfl, hB⟩ := h3
    obtain ⟨hcl, hq⟩ := hc.quiet (by rw [hw]; simp)
    have hent : (wordsAt S'.mem p).entry = (wordsAt S.mem p).entry := by
      show wordOf S'.mem _ 8 = _
      rw [hm]; exact apply_off (fun x hx ↦ exited_not_entry (hz₃.bytes x hx).1) _
    refine ⟨⟨hwk, hone, .inl (by rw [hw', hB]), fun h ↦ absurd (by rw [hw', hB]) h⟩, .inr ⟨hent ▸ hcl, hq⟩⟩

end

end ProverAsm.Threads.Pool
