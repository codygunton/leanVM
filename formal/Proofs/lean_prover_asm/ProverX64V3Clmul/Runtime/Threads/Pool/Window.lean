import ProverX64V3Clmul.Runtime.Threads.Pool.Store

/-!
# Thread 0's openings in a run: the premises of `opening_exited` and `opening_entry` (threads, step 2)

An opening's store of `0` to `exited` needs the pool closed and quiet (`opening_exited`: no word entry in thread 0's
buffer, the entry word closed, no worker joined); its store of `0` to the entry word needs the store to `exited`
still buffered alone, or landed with the pool still closed and quiet (`opening_entry`). Between them and before
them the other threads move. Two windows carry the facts from one step of thread 0 to its next:

- `CW`, **closed and quiet**: thread 0 runs, has no entry on the words, the entry word is closed, no worker is
  joined. It starts when a site's wait ends after its close (`cw_of_wait`: `exited` is the entry word's joins, so by
  the balance no worker is joined, `site_quiet`), and is kept by every move but thread 0's steps (`cw_next`) and by
  thread 0's steps that leave the words and buffer no entry on them (`cw_quiet0`, the store to the counter
  among them);
- `Win`, **between the two stores**: thread 0's store to `exited` is buffered alone, or landed with the pool closed
  and quiet. It starts at the store to `exited` (`win_of_exited`, which also keeps `PoolAt`) and is kept by every
  move but thread 0's steps (`win_next`), so `opening_entry`'s premise holds at the store to the entry word
  (`opening_entry_of_win`).

The other threads' moves: a worker's step is a `WStep` (`Pool/Position.lean`): a quiet one leaves the words and
thread 0's buffer; a join fails, the entry word being closed; an exit cannot be, no worker being joined. A flush
lands an entry off the words, or thread 0's store to `exited` (`flush_words`).

`opening_prog`: the four directives of each of the 71 generated openings (`all_openings`) in the program, for
`store_step0`.
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverX64V3Clmul.Pool
open ProverAsm.Threads.Lift (IS)

/-! ## The openings in the program -/

/-- **The tail of a generated opening, in the program**: its function placed at `kF`, the three stores of `0` and
the `lock incq` at the opening's index. -/
theorem opening_prog [Host] {o : List Directive × Nat × Reg64} (ho : o ∈ openings) {kF : Nat}
    (hp : Placed o.1 kF) :
    Host.prog[kF + o.2.1]? = some (storeZero o.2.2 128) ∧
      Host.prog[kF + (o.2.1 + 1)]? = some (storeZero o.2.2 384) ∧
      Host.prog[kF + (o.2.1 + 2)]? = some (storeZero o.2.2 256) ∧
      Host.prog[kF + (o.2.1 + 3)]? = some (lockIncq o.2.2) := by
  obtain ⟨h0, h1, h2, h3⟩ := opening_at (all_openings o ho)
  exact ⟨hp.1.getElem?_of h0 rfl, hp.1.getElem?_of h1 rfl, hp.1.getElem?_of h2 rfl, hp.1.getElem?_of h3 rfl⟩

open Classical in
/-- No worker is joined. -/
theorem joinedAny_zero_iff {J : Nat → Prop} {T : Nat} : joinedAny J T = 0 ↔ ∀ j, 1 ≤ j → j < T → ¬ J j := by
  unfold joinedAny joinedSet
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp only [Finset.mem_range]
  exact ⟨fun h j h1 h2 hj ↦ h h2 ⟨h1, hj⟩, fun h j hj ⟨h1, hJ⟩ ↦ h j h1 hj hJ⟩

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- **A step of thread `i` leaves every other live thread alive and its buffer as it was.** -/
theorem step_other {S S' : Sys MachineState DataMem Ent G} {i j : Nat} (h : Step (arch lib Call Spawn) i S S')
    (hj : j ≠ i) (hl : S.thr j ≠ none) : S'.thr j ≠ none ∧ S'.buf j = S.buf j := by
  cases h with
  | exec => simp [Sys.set, hj, hl]
  | execD => simp [Sys.set, hj, hl]
  | sleep => simp [Sys.set, hj, hl]
  | wake =>
    refine ⟨?_, rfl⟩
    simp only [hj, ↓reduceIte]
    (split <;> try split) <;> simpa using hl
  | spurious => simp [Sys.set, hj, hl]
  | resume => simp [Sys.set, hj, hl]
  | spawn j' _ _ _ hn =>
    by_cases h : j = j'
    · subst h; exact absurd hn hl
    · simp [h, hj, hl]

/-- **A step of thread `i` leaves it alive.** -/
theorem step_self {S S' : Sys MachineState DataMem Ent G} {i : Nat} (h : Step (arch lib Call Spawn) i S S') :
    S'.thr i ≠ none := by
  cases h <;> simp [Sys.set]

/-- With the entry word as it was and no worker joined, no worker is joined after the move. -/
theorem joinedAny_zero_next {r : Run (arch lib Call Spawn)} {p : BitVec 64} {T m : Nat}
    (h0 : joinedAny (fun j ↦ JoinedH r p j m) T = 0)
    (he : (wordsAt (r.s (m + 1)).mem p).entry = (wordsAt (r.s m).mem p).entry) :
    joinedAny (fun j ↦ JoinedH r p j (m + 1)) T = 0 :=
  joinedAny_zero_iff.2 fun j h1 h2 hj ↦ by
    rcases hj with ⟨-, hne⟩ | ⟨-, hj⟩
    · exact hne he
    · exact joinedAny_zero_iff.1 h0 j h1 h2 hj

open Classical in
/-- **A flush, on the words**: the words and thread 0's entries on them as they were, or thread 0's first entry on
the words lands. -/
theorem flush_words {J : Nat → Prop} {T : Nat} {p : BitVec 64} {S S' : Sys MachineState DataMem Ent G} {j : Nat}
    (hc : BufC J T p S) (h : Flush (arch lib Call Spawn) j S S') :
    S'.thr = S.thr ∧
      ((wordEnts p (S'.buf 0) = wordEnts p (S.buf 0) ∧ (wordsAt S'.mem p).entry = (wordsAt S.mem p).entry ∧
          (wordsAt S'.mem p).exited = (wordsAt S.mem p).exited) ∨
        ∃ e B, wordEnts p (S.buf 0) = e :: B ∧ wordEnts p (S'.buf 0) = B ∧ S'.mem = Ent.apply S.mem e) := by
  obtain ⟨hthr, hoth, -, hcase⟩ := flush_split h
  refine ⟨hthr, ?_⟩
  rcases hcase with ⟨hm, hfl⟩ | ⟨A, e, B, hb, hb', hm, hA⟩
  · refine .inl ⟨?_, by simp [wordsAt, hm], by simp [wordsAt, hm]⟩
    by_cases hj : j = 0
    · subst hj; simp only [wordEnts, hfl]
    · rw [hoth 0 (Ne.symm hj)]
  by_cases hew : OnWords p e
  swap
  · have h1 : ∀ x ∈ e.bytes, ¬ InRange (entryAt p) 8 x.1 := fun x hx h' ↦ hew ⟨x, hx, .inl h'⟩
    have h2 : ∀ x ∈ e.bytes, ¬ InRange (exitedAt p) 8 x.1 := fun x hx h' ↦ hew ⟨x, hx, .inr h'⟩
    refine .inl ⟨?_, by show wordOf S'.mem _ 8 = _; rw [hm]; exact apply_off h1 _,
      by show wordOf S'.mem _ 8 = _; rw [hm]; exact apply_off h2 _⟩
    by_cases hj : j = 0
    · subst hj; simp [wordEnts, hb, hb', List.filter_append, hew]
    · rw [hoth 0 (Ne.symm hj)]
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
  refine .inr ⟨e, B.filter fun e ↦ decide (OnWords p e), ?_, ?_, hm⟩
  · simp only [wordEnts, hb, List.filter_append, hfA, List.filter_cons, decide_eq_true hew, ↓reduceIte,
      List.nil_append]
  · simp only [wordEnts, hb', List.filter_append, hfA, List.nil_append]

/-- **A move that is not a step of thread 0, while the pool is closed and quiet** and thread 0's entries on the words
are stores of `0` to `exited`: thread 0 stays alive, no worker joins, the entry word stays; the words and thread 0's
entries on them are as they were, or its first one lands. -/
theorem others_move (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    {k : Nat} (hp : Placed Closure0Closure1Closure12.code k) (hl201 : ¬ lib (Host.addrOf (k + 201)))
    {r : Run (arch lib Call Spawn)} {p : BitVec 64} (hnw : NoWrap p poolBytes)
    (hmapE : ∀ m, Mapped (r.s m).mem (entryAt p) 8) {T m : Nat} (hinv : PoolAt r p T m)
    (hT : Step (arch lib Call Spawn) (r.who m) (r.s m) (r.s (m + 1)) → r.who m < T)
    (hwork : 1 ≤ r.who m → Step (arch lib Call Spawn) (r.who m) (r.s m) (r.s (m + 1)) → WStep k r p (r.who m) m)
    (hlw : ∀ i, 1 ≤ i → i < T → WordsOff r p i (m + 1))
    (h0 : ¬ IS r 0 m) (hlive : (r.s m).thr 0 ≠ none) (hcl : Closed (wordsAt (r.s m).mem p).entry)
    (hq : joinedAny (fun j ↦ JoinedH r p j m) T = 0)
    (hex : ∀ e ∈ wordEnts p ((r.s m).buf 0), IsZ (exitedAt p) e) :
    (r.s (m + 1)).thr 0 ≠ none ∧ joinedAny (fun j ↦ JoinedH r p j (m + 1)) T = 0 ∧
      (wordsAt (r.s (m + 1)).mem p).entry = (wordsAt (r.s m).mem p).entry ∧
      ((wordEnts p ((r.s (m + 1)).buf 0) = wordEnts p ((r.s m).buf 0) ∧
          (wordsAt (r.s (m + 1)).mem p).exited = (wordsAt (r.s m).mem p).exited) ∨
        ∃ e B, wordEnts p ((r.s m).buf 0) = e :: B ∧ wordEnts p ((r.s (m + 1)).buf 0) = B ∧
          (r.s (m + 1)).mem = Ent.apply (r.s m).mem e) := by
  -- the words and thread 0 as they were
  have same : (r.s (m + 1)).thr 0 ≠ none → (r.s (m + 1)).buf 0 = (r.s m).buf 0 →
      (wordsAt (r.s (m + 1)).mem p).entry = (wordsAt (r.s m).mem p).entry →
      (wordsAt (r.s (m + 1)).mem p).exited = (wordsAt (r.s m).mem p).exited →
      (r.s (m + 1)).thr 0 ≠ none ∧ joinedAny (fun j ↦ JoinedH r p j (m + 1)) T = 0 ∧
        (wordsAt (r.s (m + 1)).mem p).entry = (wordsAt (r.s m).mem p).entry ∧
        ((wordEnts p ((r.s (m + 1)).buf 0) = wordEnts p ((r.s m).buf 0) ∧
            (wordsAt (r.s (m + 1)).mem p).exited = (wordsAt (r.s m).mem p).exited) ∨
          ∃ e B, wordEnts p ((r.s m).buf 0) = e :: B ∧ wordEnts p ((r.s (m + 1)).buf 0) = B ∧
            (r.s (m + 1)).mem = Ent.apply (r.s m).mem e) := fun ht hb he hx ↦
    ⟨ht, joinedAny_zero_next hq he, he, .inl ⟨by rw [hb], hx⟩⟩
  rcases r.next m with hst | hfl | ⟨-, -, he⟩
  · have hw0 : r.who m ≠ 0 := fun h ↦ h0 ⟨h, h ▸ hst⟩
    obtain ⟨ht0, hb0⟩ := step_other hst (Ne.symm hw0) hlive
    rcases hwork (by omega) hst with hqt | ⟨t, ht, hr, hpc, hb, hcx, hax, -⟩ | ⟨t, -, -, -, -, hn⟩
    · obtain ⟨he, hx⟩ := wordsSame_of_quietAt hst hqt (hlw _ (by omega) (hT hst) (m + 1) · le_rfl)
      exact same ht0 hb0 he hx
    · obtain ⟨-, -, -, -, -, ⟨-, hrax, -, -⟩ | ⟨-, hmem⟩⟩ :=
        join_step hsys hsp hp ht hr hpc hl201 hb hnw (hmapE m) hcx hst
      · exact absurd hcl (by unfold Closed closedBit; omega)
      · exact same ht0 hb0 (by simp only [wordsAt, hmem]) (by simp only [wordsAt, hmem])
    · exact absurd hn (joinedAny_zero_iff.1 hq _ (by omega) (hT hst))
  · obtain ⟨hthr, hc | ⟨e, B, h1, h2, hm⟩⟩ := flush_words hinv.1 hfl
    · exact ⟨by rw [hthr]; exact hlive, joinedAny_zero_next hq hc.2.1, hc.2.1, .inl ⟨hc.1, hc.2.2⟩⟩
    · have hz := hex e (by rw [h1]; exact List.mem_cons_self)
      have he : (wordsAt (r.s (m + 1)).mem p).entry = (wordsAt (r.s m).mem p).entry := by
        show wordOf _ _ 8 = _
        rw [hm]; exact apply_off (fun x hx ↦ exited_not_entry (hz.bytes x hx).1) _
      exact ⟨by rw [hthr]; exact hlive, joinedAny_zero_next hq he, he, .inr ⟨e, B, h1, h2, hm⟩⟩
  · exact same (by rw [he]; exact hlive) (by rw [he]) (by rw [he]) (by rw [he])

/-! ## The windows -/

/-- **Closed and quiet**: thread 0 runs and has no entry on the words, the entry word is closed, no worker is
joined. -/
def CW (r : Run (arch lib Call Spawn)) (p : BitVec 64) (T m : Nat) : Prop :=
  (r.s m).thr 0 ≠ none ∧ wordEnts p ((r.s m).buf 0) = [] ∧ Closed (wordsAt (r.s m).mem p).entry ∧
    joinedAny (fun j ↦ JoinedH r p j m) T = 0

/-- **Between an opening's stores to `exited` and to the entry word**: thread 0 runs, and its store to `exited` is
buffered alone, or landed with the entry word closed and no worker joined. -/
def Win (r : Run (arch lib Call Spawn)) (p : BitVec 64) (T m : Nat) : Prop :=
  (r.s m).thr 0 ≠ none ∧
    ((∃ e, wordEnts p ((r.s m).buf 0) = [e] ∧ IsZ (exitedAt p) e) ∨
      (wordEnts p ((r.s m).buf 0) = [] ∧ (wordsAt (r.s m).mem p).exited = 0 ∧
        Closed (wordsAt (r.s m).mem p).entry ∧ joinedAny (fun j ↦ JoinedH r p j m) T = 0))

/-- **A site's wait ended after its close**: closed, `exited` the entry word's joins, thread 0 with no entry on the
words: the pool is closed and quiet. -/
theorem cw_of_wait {r : Run (arch lib Call Spawn)} {p : BitVec 64} {T m : Nat} (hinv : PoolAt r p T m)
    (hlive : (r.s m).thr 0 ≠ none) (h0 : wordEnts p ((r.s m).buf 0) = [])
    (hcl : Closed (wordsAt (r.s m).mem p).entry)
    (hw : (wordsAt (r.s m).mem p).exited = joins (wordsAt (r.s m).mem p).entry) : CW r p T m :=
  ⟨hlive, h0, hcl, hinv.2.elim (fun hb ↦ site_quiet hb hw) (·.2)⟩

section
variable (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
  {k : Nat} (hp : Placed Closure0Closure1Closure12.code k) (hl201 : ¬ lib (Host.addrOf (k + 201)))
  {r : Run (arch lib Call Spawn)} {p : BitVec 64} (hnw : NoWrap p poolBytes)
  (hmapE : ∀ m, Mapped (r.s m).mem (entryAt p) 8) {T m : Nat} (hinv : PoolAt r p T m)
  (hT : Step (arch lib Call Spawn) (r.who m) (r.s m) (r.s (m + 1)) → r.who m < T)
  (hwork : 1 ≤ r.who m → Step (arch lib Call Spawn) (r.who m) (r.s m) (r.s (m + 1)) → WStep k r p (r.who m) m)
  (hlw : ∀ i, 1 ≤ i → i < T → WordsOff r p i (m + 1)) (h0 : ¬ IS r 0 m)
include hsys hsp hp hl201 hnw hmapE hinv hT hwork hlw h0

/-- **Closed and quiet, kept by every move but thread 0's steps.** -/
theorem cw_next (h : CW r p T m) : CW r p T (m + 1) := by
  obtain ⟨hlive, hw, hcl, hq⟩ := h
  obtain ⟨hl', hq', he, ⟨hw', -⟩ | ⟨_, _, h1, -, -⟩⟩ :=
    others_move hsys hsp hp hl201 hnw hmapE hinv hT hwork hlw h0 hlive hcl hq (by rw [hw]; nofun)
  · exact ⟨hl', hw'.trans hw, by rw [he]; exact hcl, hq'⟩
  · rw [hw] at h1; cases h1

/-- **Between the two stores, kept by every move but thread 0's steps**: the store to `exited` stays buffered alone,
or lands (`exited` becomes `0`). -/
theorem win_next (h : Win r p T m) : Win r p T (m + 1) := by
  obtain ⟨hlive, ⟨e₁, hw, hz⟩ | ⟨hw, hx, hcl, hq⟩⟩ := h
  · obtain ⟨hcl, hq⟩ := hinv.1.quiet (by rw [hw]; nofun)
    obtain ⟨hl', hq', he, ⟨hw', -⟩ | ⟨e, B, h1, h2, hm⟩⟩ :=
      others_move hsys hsp hp hl201 hnw hmapE hinv hT hwork hlw h0 hlive hcl hq
        (by rw [hw]; exact fun e he ↦ (List.mem_singleton.1 he) ▸ hz)
    · exact ⟨hl', .inl ⟨e₁, hw'.trans hw, hz⟩⟩
    · rw [hw, List.cons.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      refine ⟨hl', .inr ⟨h2, ?_, by rw [he]; exact hcl, hq'⟩⟩
      show wordOf _ _ 8 = 0
      rw [hm]; exact apply_zero hz _
  · obtain ⟨hl', hq', he, ⟨hw', hx'⟩ | ⟨_, _, h1, -, -⟩⟩ :=
      others_move hsys hsp hp hl201 hnw hmapE hinv hT hwork hlw h0 hlive hcl hq (by rw [hw]; nofun)
    · exact ⟨hl', .inr ⟨hw'.trans hw, hx'.trans hx, by rw [he]; exact hcl, hq'⟩⟩
    · rw [hw] at h1; cases h1

end

/-- **Closed and quiet, kept by a step of thread 0 that leaves the words and buffers no entry on them** (the store
to the counter, and the rest of thread 0's code between its close and its next opening): no worker's status
changes. -/
theorem cw_quiet0 {r : Run (arch lib Call Spawn)} {p : BitVec 64} {T m : Nat} (h : CW r p T m)
    (hs : Step (arch lib Call Spawn) 0 (r.s m) (r.s (m + 1))) (hws : WordsSame r p m)
    (hw : wordEnts p ((r.s (m + 1)).buf 0) = []) : CW r p T (m + 1) := by
  obtain ⟨-, -, hcl, hq⟩ := h
  refine ⟨step_self hs, hw, by rw [hws.1]; exact hcl, ?_⟩
  rw [joinedAny_same (J' := fun j ↦ JoinedH r p j (m + 1)) (J := fun j ↦ JoinedH r p j m)
    fun _ _ ↦ joinedH_same hws.1 hws.2]
  exact hq

/-- **The opening's store of `0` to the counter keeps the pool closed and quiet.** -/
theorem cw_counter {r : Run (arch lib Call Spawn)} {p : BitVec 64} {T m : Nat} {e : Ent} (h : CW r p T m)
    (hs : Step (arch lib Call Spawn) 0 (r.s m) (r.s (m + 1))) (h0 : Store0 r m e) (hoff : ¬ OnWords p e) :
    CW r p T (m + 1) := by
  refine cw_quiet0 h hs ⟨by simp only [wordsAt, h0.mem], by simp only [wordsAt, h0.mem]⟩ ?_
  rw [h0.buf, wordEnts_snoc, h.2.1]; simp [hoff]

omit [Host] in
/-- The opening's store of `0` to the counter (offset 128) is off the words. -/
theorem counter_off {p : BitVec 64} {e : Ent} (hz : IsZ (p + 128#64) e) :
    ¬ OnWords p e := fun ⟨x, hx, hw⟩ ↦ by
  have h := (hz.bytes x hx).1
  unfold WordByte entryAt exitedAt InRange at *
  rcases hw with hw | hw <;> bv_omega

/-- **The opening's store of `0` to `exited`, while the pool is closed and quiet**: it keeps the invariant
(`opening_exited`), and the window between the two stores starts. -/
theorem win_of_exited {r : Run (arch lib Call Spawn)} {p : BitVec 64} {T m : Nat} {e : Ent} (h : CW r p T m)
    (hs : Step (arch lib Call Spawn) 0 (r.s m) (r.s (m + 1))) (h0 : Store0 r m e) (hz : IsZ (exitedAt p) e)
    (hinv : PoolAt r p T m) : PoolAt r p T (m + 1) ∧ Win r p T (m + 1) := by
  obtain ⟨-, hw, hcl, hq⟩ := h
  refine ⟨opening_exited h0 hz hw hcl hq hinv, step_self hs, .inl ⟨e, ?_, hz⟩⟩
  rw [h0.buf, wordEnts_snoc, hw]; simp [onWords_of_isZ (.inr rfl) hz]

/-- **The opening's store of `0` to the entry word, in the window**: `opening_entry`'s premise holds, so it keeps
the invariant. -/
theorem opening_entry_of_win {r : Run (arch lib Call Spawn)} {p : BitVec 64} {T m : Nat} {e : Ent}
    (h : Win r p T m) (h0 : Store0 r m e) (hz : IsZ (entryAt p) e) (hinv : PoolAt r p T m) :
    PoolAt r p T (m + 1) :=
  opening_entry h0 hz h.2 hinv

end

end ProverAsm.Threads.Pool
