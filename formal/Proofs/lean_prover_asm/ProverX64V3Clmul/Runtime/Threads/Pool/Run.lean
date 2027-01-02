import ProverX64V3Clmul.Runtime.Threads.Pool.Buffer
import ProverX64V3Clmul.Runtime.Threads.Pool.Segs
import ProverX64V3Clmul.Runtime.Threads.Pool.Prefix

/-!
# The pool's invariant along a run (threads, step 2)

`PoolInv` is `BufC` and `Settled` together. It is proved along a run, moment by moment, by strong induction
(`poolInv_run`): what keeps it at the move from `m` may use it at every moment up to `m`. That is how a worker's
`drain` is used: its rely holds up to `m` by the invariant up to `m`, so the safety form of `drain_ends`
(`Lift.prefix_run`, `drain_safe`) says that the worker's steps up to `m` are `drain`'s, which touch neither word.

The moves:
- a flush (`bufC_flush`);
- a step that leaves both words in memory and who is joined as they were and buffers no entry on the words
  (`poolInv_quiet`): every plain step of a worker's loop between the words (`Pool/Segs.lean`: its writes are its
  frame), a failed join, and `drain`'s steps, whose writes avoid `F` (the entry word and `exited`);
- a worker's successful join (`poolInv_join`): the entry word was open, so thread 0 buffers neither store of `0`;
- a worker's exit (`poolInv_exit`): the worker was joined, so likewise.

Thread 0's moves are the sites' obligation: the opening's stores of `0` buffered while the entry word is closed and
no worker is joined, the close, and the rest of thread 0's code away from both words.
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverX64V3Clmul.Pool
open ProverAsm.Threads.DrainWalk (wordOf_tr in_lt)

/-- **The pool's invariant**: the buffer clause and the settled pool. -/
def PoolInv (J : Nat → Prop) (T : Nat) (p : BitVec 64) {G : Type} (S : Sys MachineState DataMem Ent G) : Prop :=
  BufC J T p S ∧ Settled J T p S

/-- **An invariant along a run, by strong induction**: it holds at the start, and at each moment once it has held up
to there. -/
theorem inv_run {M : Type} (s : Nat → M) (P : M → Prop) (h0 : P (s 0))
    (hstep : ∀ m, (∀ m' ≤ m, P (s m')) → P (s (m + 1))) : ∀ m, P (s m) := by
  have : ∀ m, ∀ m' ≤ m, P (s m') := by
    intro m
    induction m with
    | zero => intro m' h; rw [Nat.le_zero.1 h]; exact h0
    | succ m ih =>
      intro m' h
      rcases Nat.lt_or_ge m' (m + 1) with h' | h'
      · exact ih m' (by omega)
      · rw [show m' = m + 1 by omega]; exact hstep m ih
  exact fun m ↦ this m m (Nat.le_refl _)

/-- `inv_run` up to `M`: the step is asked only before `M`. -/
theorem inv_upto {M' : Type} (s : Nat → M') (P : M' → Prop) (h0 : P (s 0)) {M : Nat}
    (hstep : ∀ m, m < M → (∀ m' ≤ m, P (s m')) → P (s (m + 1))) : ∀ m ≤ M, P (s m) :=
  inv_run (fun m ↦ m) (fun m ↦ m ≤ M → P (s m)) (fun _ ↦ h0) fun m ih hm ↦
    hstep m (Nat.lt_of_succ_le hm) fun m' h ↦ ih m' h (Nat.le_trans h (Nat.le_of_succ_le hm))

section
variable {J J' : Nat → Prop} {T : Nat} {p : BitVec 64} {G : Type}

/-- **The same state with a status that agrees** keeps the invariant. -/
theorem poolInv_congr {S : Sys MachineState DataMem Ent G} (h : ∀ j, 1 ≤ j → (J' j ↔ J j)) (hi : PoolInv J T p S) :
    PoolInv J' T p S :=
  ⟨⟨hi.1.workers, hi.1.one, hi.1.shape, by rw [joinedAny_same h]; exact hi.1.quiet⟩, settled_same hi.2 h rfl rfl⟩

open Classical in
/-- **A step that changes neither word nor who is joined, and buffers no entry on the words**, keeps the
invariant. Thread `i`'s buffer is as it was, or has one more group `es`, off the words. -/
theorem poolInv_quiet {S S' : Sys MachineState DataMem Ent G} {i : Nat} {es : List Ent} (h : PoolInv J T p S)
    (hj : ∀ j, 1 ≤ j → (J' j ↔ J j))
    (he : (wordsAt S'.mem p).entry = (wordsAt S.mem p).entry)
    (hx : (wordsAt S'.mem p).exited = (wordsAt S.mem p).exited)
    (hoth : ∀ j, j ≠ i → S'.buf j = S.buf j)
    (hbi : S'.buf i = S.buf i ∨ (S'.buf i = S.buf i ++ [es] ∧ ∀ e ∈ es, ¬ OnWords p e)) :
    PoolInv J' T p S' := by
  obtain ⟨hc, hs⟩ := h
  have hb0 : wordEnts p (S'.buf 0) = wordEnts p (S.buf 0) ∧
      ∀ g ∈ S'.buf 0, g ∈ S.buf 0 ∨ ∀ e ∈ g, ¬ OnWords p e := by
    by_cases h0 : i = 0
    · subst h0
      rcases hbi with hb | ⟨hb, hes⟩
      · rw [hb]; exact ⟨rfl, fun g hg ↦ .inl hg⟩
      · rw [hb]
        refine ⟨?_, fun g hg ↦ ?_⟩
        · have hnil : es.filter (fun e ↦ decide (OnWords p e)) = [] :=
            List.filter_eq_nil_iff.2 fun e he' ↦ by simpa using hes e he'
          simp only [wordEnts, List.flatten_append, List.flatten_singleton, List.filter_append, hnil,
            List.append_nil]
        · rcases List.mem_append.1 hg with hg | hg
          · exact .inl hg
          · rw [List.mem_singleton.1 hg]; exact .inr hes
    · rw [hoth 0 (Ne.symm h0)]; exact ⟨rfl, fun g hg ↦ .inl hg⟩
  refine ⟨⟨fun j hj0 g hg e he' ↦ ?_, fun g hg ↦ ?_, ?_, ?_⟩, settled_same hs hj he hx⟩
  · by_cases hji : j = i
    · subst hji
      rcases hbi with hb | ⟨hb, hes⟩
      · rw [hb] at hg; exact hc.workers j hj0 g hg e he'
      · rw [hb] at hg
        rcases List.mem_append.1 hg with hg | hg
        · exact hc.workers j hj0 g hg e he'
        · rw [List.mem_singleton.1 hg] at he'; exact hes e he'
    · rw [hoth j hji] at hg; exact hc.workers j hj0 g hg e he'
  · rcases hb0.2 g hg with hg | hg
    · exact hc.one g hg
    · rw [List.filter_eq_nil_iff.2 fun e he' ↦ by simpa using hg e he']; exact Nat.zero_le _
  · rw [hb0.1, hx]; exact hc.shape
  · rw [hb0.1, he, joinedAny_same hj]; exact hc.quiet

/-- With the entry word open, thread 0 buffers neither store of `0`. -/
theorem wordEnts_nil_of_open {S : Sys MachineState DataMem Ent G} (hc : BufC J T p S)
    (ho : ¬ Closed (wordsAt S.mem p).entry) : wordEnts p (S.buf 0) = [] :=
  Classical.byContradiction fun h ↦ ho (hc.quiet h).1

/-- With a worker joined, thread 0 buffers neither store of `0`. -/
theorem wordEnts_nil_of_joined {S : Sys MachineState DataMem Ent G} (hc : BufC J T p S) {i : Nat} (hi : 1 ≤ i)
    (hT : i < T) (hj : J i) : wordEnts p (S.buf 0) = [] :=
  Classical.byContradiction fun h ↦ not_joined_of_zero (hc.quiet h).2 hi hT hj

/-- **A move that empties no buffer's words and leaves thread 0's buffer with none** keeps the clause, whatever it
does to the words in memory. -/
theorem bufC_nil {S S' : Sys MachineState DataMem Ent G} {i : Nat} (hc : BufC J T p S)
    (h0 : wordEnts p (S.buf 0) = []) (hoth : ∀ j, j ≠ i → S'.buf j = S.buf j) (hbi : S'.buf i = S.buf i) :
    BufC J' T p S' := by
  have hb : ∀ j, S'.buf j = S.buf j := fun j ↦ by
    by_cases h : j = i
    · subst h; exact hbi
    · exact hoth j h
  refine ⟨fun j hj g hg ↦ hc.workers j hj g (hb j ▸ hg), fun g hg ↦ hc.one g (hb 0 ▸ hg), ?_, ?_⟩
  · rw [hb 0, h0]; exact .inl rfl
  · rw [hb 0, h0]; exact fun h ↦ absurd rfl h

end

/-! ## A worker's join and exit -/

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop} {k : Nat}

/-- A draining step of thread `i` leaves every buffer as it was (thread `i`'s was empty). -/
theorem direct_bufs (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) {S S' : Sys MachineState DataMem Ent G}
    {i : Nat} {t : Thr MachineState} (ht : S.thr i = some t) (hr : t.mode = .run) (hl : ¬ lib t.st.pc)
    (hns : t.st.pc ≠ Kraken.label! "syscall") (hd : FlushAt Host.exe t.st) (h : Step (arch lib Call Spawn) i S S') :
    ∀ j, S'.buf j = S.buf j := by
  cases h with
  | exec ht' _ _ _ _ hnd _ _ => rw [ht] at ht'; cases ht'; exact absurd (.inl hd) hnd
  | execD ht' _ _ _ hb _ _ _ =>
    rw [ht] at ht'; cases ht'
    intro j; by_cases hj : j = i
    · subst hj; simp [Sys.set, hb]
    · simp [Sys.set, hj]
  | sleep ht' _ _ hw => rw [ht] at ht'; cases ht'; simp [arch, hns] at hw
  | wake _ _ ht' _ _ hk => rw [ht] at ht'; cases ht'; simp [arch, hns] at hk
  | spurious ht' hm => rw [ht] at ht'; cases ht'; rw [hr] at hm; cases hm
  | resume ht' hm => rw [ht] at ht'; cases ht'; rw [hr] at hm; cases hm
  | spawn _ ht' _ _ _ hs => rw [ht] at ht'; cases ht'; exact absurd (hsp _ _ _ _ _ _ hs.1) hl

/-- A draining step of thread `i` leaves its buffer empty. -/
theorem direct_empty (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    {S S' : Sys MachineState DataMem Ent G} {i : Nat} {t : Thr MachineState} (ht : S.thr i = some t)
    (hr : t.mode = .run) (hl : ¬ lib t.st.pc) (hns : t.st.pc ≠ Kraken.label! "syscall") (hd : FlushAt Host.exe t.st)
    (h : Step (arch lib Call Spawn) i S S') : S'.buf i = [] := by
  cases h with
  | exec ht' _ _ _ _ hnd _ _ => rw [ht] at ht'; cases ht'; exact absurd (.inl hd) hnd
  | execD ht' _ _ _ hb _ _ _ => rw [ht] at ht'; cases ht'; simp [Sys.set]
  | sleep ht' _ _ hw => rw [ht] at ht'; cases ht'; simp [arch, hns] at hw
  | wake _ _ ht' _ _ hk => rw [ht] at ht'; cases ht'; simp [arch, hns] at hk
  | spurious ht' hm => rw [ht] at ht'; cases ht'; rw [hr] at hm; cases hm
  | resume ht' hm => rw [ht] at ht'; cases ht'; rw [hr] at hm; cases hm
  | spawn _ ht' _ _ _ hs => rw [ht] at ht'; cases ht'; exact absurd (hsp _ _ _ _ _ _ hs.1) hl

/-- **The pool's invariant at moment `m` of a run**, with the history status of the workers. -/
abbrev PoolAt (r : Run (arch lib Call Spawn)) (p : BitVec 64) (T m : Nat) : Prop :=
  PoolInv (fun j ↦ JoinedH r p j m) T p (r.s m)

/-- **The words of a pool at a moment, unchanged.** -/
def WordsSame (r : Run (arch lib Call Spawn)) (p : BitVec 64) (m : Nat) : Prop :=
  (wordsAt (r.s (m + 1)).mem p).entry = (wordsAt (r.s m).mem p).entry ∧
    (wordsAt (r.s (m + 1)).mem p).exited = (wordsAt (r.s m).mem p).exited

/-- At a step of thread `i`, every other thread's status is as it was. -/
theorem joinedH_others {r : Run (arch lib Call Spawn)} {p : BitVec 64} {m i : Nat} (hw : r.who m = i) :
    ∀ j, j ≠ i → (JoinedH r p j (m + 1) ↔ JoinedH r p j m) :=
  fun _ hji ↦ joinedH_other fun h ↦ hji (h.1.symm.trans hw)

/-- **A move that leaves both words and empties no buffer's words** keeps the invariant: thread 0's buffer is as it
was or empty, and every entry of a worker's buffer was there before or is off the words. -/
theorem poolInv_same {r : Run (arch lib Call Spawn)} {p : BitVec 64} {T m : Nat} (hws : WordsSame r p m)
    (hb0 : (r.s (m + 1)).buf 0 = (r.s m).buf 0 ∨ (r.s (m + 1)).buf 0 = [])
    (hbw : ∀ j, j ≠ 0 → ∀ e ∈ ((r.s (m + 1)).buf j).flatten, e ∈ ((r.s m).buf j).flatten ∨ ¬ OnWords p e)
    (hinv : PoolAt r p T m) : PoolAt r p T (m + 1) := by
  obtain ⟨he, hx⟩ := hws
  have hj : ∀ j, 1 ≤ j → (JoinedH r p j (m + 1) ↔ JoinedH r p j m) := fun _ _ ↦ joinedH_same he hx
  have hja := joinedAny_same (J' := fun j ↦ JoinedH r p j (m + 1)) (J := fun j ↦ JoinedH r p j m) (T := T) hj
  obtain ⟨hc, hset⟩ := hinv
  refine ⟨⟨fun j hj0 g hg e he' ↦ ?_, ?_, ?_, ?_⟩,
    settled_same (J' := fun j ↦ JoinedH r p j (m + 1)) (J := fun j ↦ JoinedH r p j m) hset hj he hx⟩
  · rcases hbw j hj0 e (List.mem_flatten.2 ⟨g, hg, he'⟩) with h | h
    · obtain ⟨g', hg', he''⟩ := List.mem_flatten.1 h
      exact hc.workers j hj0 g' hg' e he''
    · exact h
  all_goals rcases hb0 with h | h <;> rw [h]
  · exact hc.one
  · exact fun g hg ↦ by cases hg
  · rw [hx]; exact hc.shape
  · exact .inl rfl
  · rw [he, hja]; exact hc.quiet
  · exact fun h ↦ absurd rfl h

omit [Host] in
theorem get_foldl_put_off (q : BitVec 64) :
    ∀ (bs : List (BitVec 64 × Option UInt8)) (m : DataMem), q ∉ bs.map Prod.fst → (bs.foldl put m).get? q = m.get? q
  | [], _, _ => rfl
  | x :: bs, m, h => by
    rw [List.foldl_cons, get_foldl_put_off q bs _ fun h' ↦ h (List.mem_cons_of_mem _ h'), get_put]
    have : x.1 ≠ q := fun e ↦ h (e ▸ List.mem_cons_self ..)
    simp [this]

open Classical in
/-- **What a step lands at once is the library's**: a byte that the library does not keep in the stepping thread's
view is as it was in memory. -/
theorem landed_off {l : MachineState} {g : G} {m : DataMem} {es : List Ent} {q : BitVec 64} (hq : ¬ Call.own g q) :
    ((arch lib Call Spawn).view m ((arch lib Call Spawn).landed l g es)).get? q = m.get? q := by
  unfold Arch.view
  show (List.foldl Ent.apply m _).get? q = _
  rw [foldl_apply]
  refine get_foldl_put_off q _ m fun hm ↦ ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
  obtain ⟨e, he, hxe⟩ := List.mem_flatMap.mp hx
  have hn := (List.mem_filter.mp he).2
  simp only [arch, decide_eq_true_eq] at hn
  exact hq (hn.2.2 x hxe)

/-- **A step of thread `i`** keeps every other buffer or empties it (a spawned thread's); memory is as it was but
on the bytes the library keeps in the thread's view (which a library call lands at once), or thread `i`'s buffer
was empty and is empty after (so its view is memory, before and after). -/
theorem step_bufs {S S' : Sys MachineState DataMem Ent G} {i : Nat} (h : Step (arch lib Call Spawn) i S S') :
    (∀ j, j ≠ i → S'.buf j = S.buf j ∨ S'.buf j = []) ∧
      ((∀ q, ¬ Call.own S'.lib q → S'.mem.get? q = S.mem.get? q) ∨
        (S.buf i = [] ∧ S'.buf i = [])) := by
  cases h with
  | exec => exact ⟨fun j hj ↦ .inl (by simp [Sys.set, hj]), .inl fun q hq ↦ landed_off hq⟩
  | execD _ _ _ _ hb => exact ⟨fun j hj ↦ .inl (by simp [Sys.set, hj]), .inr ⟨hb, by simp [Sys.set]⟩⟩
  | sleep => exact ⟨fun j hj ↦ .inl (by simp [Sys.set, hj]), .inl fun _ _ ↦ rfl⟩
  | wake _ _ _ _ hb => exact ⟨fun _ _ ↦ .inl rfl, .inr ⟨hb, hb⟩⟩
  | spurious => exact ⟨fun j hj ↦ .inl (by simp [Sys.set, hj]), .inl fun _ _ ↦ rfl⟩
  | resume _ _ hb => exact ⟨fun j hj ↦ .inl (by simp [Sys.set, hj]), .inr ⟨hb, by simp [Sys.set]⟩⟩
  | spawn j _ _ hb =>
    refine ⟨fun j' _ ↦ ?_, .inr ⟨hb, ?_⟩⟩
    · by_cases h : j' = j <;> simp [h]
    · by_cases h : i = j <;> simp [h, hb]

/-- **A step of thread `i` that keeps the words on its view leaves them in memory**: memory is as it was, or the
thread's view is memory before and after. -/
theorem wordsSame_of_quietAt {r : Run (arch lib Call Spawn)} {p : BitVec 64} {m i : Nat}
    (hs : Step (arch lib Call Spawn) i (r.s m) (r.s (m + 1))) (hq : Lift.QuietAt r i (WordByte p) m)
    (hlw : ∀ q, WordByte p q → ¬ Call.own (r.s (m + 1)).lib q) :
    WordsSame r p m := by
  obtain ⟨-, hmem⟩ := step_bufs hs
  have hk := hq.1
  rcases hmem with h | ⟨h0, h1⟩
  · exact ⟨show wordOf _ (entryAt p) 8 = wordOf _ (entryAt p) 8 from
        wordOf_tr fun n hn ↦ h _ (hlw _ (.inl (in_lt hn (by decide)))),
      show wordOf _ (exitedAt p) 8 = wordOf _ (exitedAt p) 8 from
        wordOf_tr fun n hn ↦ h _ (hlw _ (.inr (in_lt hn (by decide))))⟩
  have e0 : (r.s m).view (arch lib Call Spawn) i = (r.s m).mem := by simp [Sys.view, Arch.view, h0]
  have e1 : (r.s (m + 1)).view (arch lib Call Spawn) i = (r.s (m + 1)).mem := by simp [Sys.view, Arch.view, h1]
  rw [e0, e1] at hk
  exact ⟨show wordOf _ (entryAt p) 8 = wordOf _ (entryAt p) 8 from
      wordOf_tr fun n hn ↦ hk _ ⟨.inl (in_lt hn (by decide)), hlw _ (.inl (in_lt hn (by decide)))⟩,
    show wordOf _ (exitedAt p) 8 = wordOf _ (exitedAt p) 8 from
      wordOf_tr fun n hn ↦ hk _ ⟨.inr (in_lt hn (by decide)), hlw _ (.inr (in_lt hn (by decide)))⟩⟩

/-- **The pool's two words are no library bytes** on thread `i`'s view, at every moment up to the horizon `N`: the
pool is the program's memory, not the C library's (`wordsOff_of_live`: the pool is a live block). Past the horizon
nothing is asked (a later job or a fatal end may change the library's state). -/
def WordsOff (r : Run (arch lib Call Spawn)) (p : BitVec 64) (_i N : Nat) : Prop :=
  ∀ m q, m ≤ N → WordByte p q → ¬ Call.own (r.s m).lib q

omit [Host] in
/-- **A byte of a live block or of the image is no byte of the library**, in a state in order (`AllocCalls`' clause
`hAC`, of the live blocks `Bl` and the image `Img`). -/
theorem ownOff_of {Bl : G → BitVec 64 → Nat → Prop} {Img : BitVec 64 → Prop}
    (hAC : ∀ g, Call.ok g → (∀ p n, Bl g p n → ∀ i < n, ¬ Call.own g (p + BitVec.ofNat 64 i)) ∧
      ∀ q, Img q → ¬ Call.own g q)
    {g : G} (hok : Call.ok g) {q : BitVec 64} (h : (∃ a n, Bl g a n ∧ InRange a n q) ∨ Img q) : ¬ Call.own g q := by
  rcases h with ⟨a, n, hB, hq⟩ | hq
  · have e : q = a + BitVec.ofNat 64 (q - a).toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    rw [e]
    exact (hAC g hok).1 a n hB _ hq
  · exact (hAC g hok).2 q hq

/-- **Bytes of live blocks, of the image or of the threads' own are never the library's** (`ownOff_of`,
`OwnApart`): `site0_rely`'s `hLo` and `hLw`, and the like, from the layout. -/
theorem notOwn_of {r : Run (arch lib Call Spawn)} {Bl : G → BitVec 64 → Nat → Prop} {Img Th Z : BitVec 64 → Prop}
    (hAC : ∀ g, Call.ok g → (∀ p n, Bl g p n → ∀ i < n, ¬ Call.own g (p + BitVec.ofNat 64 i)) ∧
      ∀ q, Img q → ¬ Call.own g q)
    {N : Nat} (hok : ∀ k, k ≤ N → Call.ok (r.s k).lib) (hTh : OwnApart Call Th)
    (hZ : ∀ k q, k ≤ N → Z q → (∃ a n, Bl (r.s k).lib a n ∧ InRange a n q) ∨ Img q ∨ Th q) :
    ∀ k q, k ≤ N → Z q → ¬ Call.own (r.s k).lib q := fun k q hk hq ↦ by
  rcases hZ k q hk hq with h | h | h
  · exact ownOff_of hAC (hok k hk) (.inl h)
  · exact ownOff_of hAC (hok k hk) (.inr h)
  · exact hTh _ q h

/-- **`WordsOff` from the pool being a live block or image bytes** in every state of the run, each in order. -/
theorem wordsOff_of_live {r : Run (arch lib Call Spawn)} {p : BitVec 64} {i : Nat} {Bl : G → BitVec 64 → Nat → Prop}
    {Img : BitVec 64 → Prop}
    (hAC : ∀ g, Call.ok g → (∀ p n, Bl g p n → ∀ i < n, ¬ Call.own g (p + BitVec.ofNat 64 i)) ∧
      ∀ q, Img q → ¬ Call.own g q)
    (hok : ∀ m, Call.ok (r.s m).lib)
    (hlive : ∀ m q, WordByte p q → (∃ a n, Bl (r.s m).lib a n ∧ InRange a n q) ∨ Img q) (N : Nat) :
    WordsOff r p i N :=
  fun m q _ hq ↦ ownOff_of hAC (hok m) (hlive m q hq)

/-- `WordsOff` up to `N` holds up to any earlier horizon. -/
theorem WordsOff.mono {r : Run (arch lib Call Spawn)} {p : BitVec 64} {i N M : Nat} (h : WordsOff r p i N)
    (hMN : M ≤ N) : WordsOff r p i M :=
  fun m q hm hq ↦ h m q (Nat.le_trans hm hMN) hq

/-- **A worker stays joined while its steps are quiet on the words**: from its join through the rest of its loop
to `drain` and every step of `drain`, up to its exit. -/
theorem joinedH_stays {r : Run (arch lib Call Spawn)} {p : BitVec 64} {i n N : Nat} (hlw : WordsOff r p i N)
    (hn : JoinedH r p i n) : ∀ e, n + e ≤ N → Lift.Quiet r i (WordByte p) n (n + e) → JoinedH r p i (n + e)
  | 0, _, _ => hn
  | e + 1, hN, hq => by
    have ih := joinedH_stays hlw hn e (by omega) fun j h1 h2 hj ↦ hq j h1 (by omega) hj
    by_cases hIS : Lift.IS r i (n + e)
    · obtain ⟨he, hx⟩ := wordsSame_of_quietAt hIS.2 (hq _ (by omega) (by omega) hIS) (hlw _ · (by omega))
      exact (joinedH_same he hx).2 ih
    · exact (joinedH_other hIS).2 ih

/-- **A worker's step that keeps the words on its view and buffers none of them** (`QuietAt` of `drain`'s `F` for
a worker, the entry word and `exited`) keeps the invariant: it leaves both words in memory, and so every status. This
is every step of a worker but its join and its exit: the segments of its loop, its loads, and `drain`'s steps
(`drain_safe`), whatever their places. -/
theorem poolInv_worker {r : Run (arch lib Call Spawn)} {p : BitVec 64} {T m i : Nat} (hi : 1 ≤ i)
    (hs : Step (arch lib Call Spawn) i (r.s m) (r.s (m + 1))) (hq : Lift.QuietAt r i (WordByte p) m)
    {N : Nat} (hlw : WordsOff r p i N) (hmN : m + 1 ≤ N) (hinv : PoolAt r p T m) : PoolAt r p T (m + 1) := by
  have hbo := (step_bufs hs).1
  have hbuf := hq.2
  refine poolInv_same (wordsSame_of_quietAt hs hq (hlw (m + 1) · hmN)) (hbo 0 (by omega)) (fun j hj0 e he ↦ ?_) hinv
  by_cases hji : j = i
  · subst hji
    exact (hbuf e he).imp id fun h ⟨x, hx, hw⟩ ↦ h x hx hw
  · rcases hbo j hji with h | h <;> rw [h] at he
    · exact .inl he
    · cases he

/-- **The entry word, while open, stays below `2^63 - 1`**, where the pool's invariant has held up to the moment and
no worker has stood at a stop entry (an internal premise of the pool line, never of an end statement). A worker
joins again only on a generation value it has not joined on, and between the first and third of any three of its
joins the generation moves, which happens
once per opening: so each worker joins at most four times per opening, and the entry word is at most
`4 (T - 1) < 2^63 - 1` for `T < 2^32`. Proved by `joinsBounded_of` (`Pool/Joins.lean`, worker `PoolJoins`) from
`GenSite` (the sites') and `ParkBack` (the parking path). Asked below the horizon `N`, as the workers' premises it
comes from. -/
def JoinsBounded (r : Run (arch lib Call Spawn)) (p : BitVec 64) (T N : Nat) : Prop :=
  ∀ m, m < N → (∀ m' ≤ m, PoolAt r p T m') →
    (∀ m' ≤ m, ∀ i, 1 ≤ i → i < T → ¬ ∃ t, (r.s m').thr i = some t ∧ AtStop t.st) →
    ¬ Closed (wordsAt (r.s m).mem p).entry → (wordsAt (r.s m).mem p).entry + 1 < closedBit

/-- **A worker's join keeps the invariant**: a success needs the entry word open (it held RAX, below `2^63`), so
thread 0 buffers neither store of `0`; a failure changes nothing. The worker was not joined (it is in its loop), and
the entry word stays below `2^63 - 1` there (`hjb`, from `JoinsBounded`). -/
theorem poolInv_join (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (hp : Placed Closure0Closure1Closure12.code k) {r : Run (arch lib Call Spawn)} {m T i : Nat} (hi : 1 ≤ i)
    (hT : i < T) (hw : r.who m = i) (hs : Step (arch lib Call Spawn) i (r.s m) (r.s (m + 1)))
    {t : Thr MachineState} {p : BitVec 64} (ht : (r.s m).thr i = some t) (hr : t.mode = .run)
    (hpc : t.st.pc = Host.addrOf (k + 201)) (hb : reg t.st.data .r14 = p)
    (hcx : (reg t.st.data .rcx).toNat = (reg t.st.data .rax).toNat + 1) (hax : (reg t.st.data .rax).toNat < 2 ^ 63)
    (hl : ¬ lib (Host.addrOf (k + 201))) (hnw : NoWrap p poolBytes) (hmap : Mapped (r.s m).mem (entryAt p) 8)
    (hjb : ¬ Closed (wordsAt (r.s m).mem p).entry → (wordsAt (r.s m).mem p).entry + 1 < closedBit)
    (hn0 : ¬ JoinedH r p i m) (hinv : PoolAt r p T m) : PoolAt r p T (m + 1) := by
  have hbufs := direct_bufs hsp ht hr (hpc ▸ hl) (by rw [hpc]; exact fun e ↦ hl (e ▸ hsys))
    (flushAt_lock (hp.1.getElem?_of joinD_at rfl) hpc) hs
  obtain ⟨-, _l, -, -, -, ⟨-, hrax, he, hx⟩ | ⟨-, hmem⟩⟩ := join_step hsys hsp hp ht hr hpc hl hb hnw hmap hcx hs
  · have hopen : ¬ Closed (wordsAt (r.s m).mem p).entry := by unfold Closed closedBit; omega
    have hc := hjb hopen
    refine ⟨bufC_nil hinv.1 (wordEnts_nil_of_open hinv.1 hopen) (fun j _ ↦ hbufs j) (hbufs i), ?_⟩
    rcases hinv.2 with hbal | ⟨hcl, -⟩
    · exact .inl (balance_join hbal hi hT hn0 (joinedH_join ⟨hw, hs⟩ he) (joinedH_others hw) he hc hx)
    · exact absurd hcl hopen
  · exact poolInv_same ⟨by simp only [wordsAt, hmem], by simp only [wordsAt, hmem]⟩ (.inl (hbufs 0))
      (fun j _ e he ↦ .inl (by rw [hbufs j] at he; exact he)) hinv

/-- While a worker is joined, the pool is balanced. -/
theorem balance_of_joined {r : Run (arch lib Call Spawn)} {p : BitVec 64} {m T i : Nat} (hi : 1 ≤ i) (hT : i < T)
    (hn : JoinedH r p i m) (hinv : PoolAt r p T m) : Balance (fun j ↦ JoinedH r p j m) T p (r.s m) :=
  hinv.2.resolve_right fun ⟨_, h0⟩ ↦ not_joined_of_zero (J := fun j ↦ JoinedH r p j m) h0 hi hT hn

/-- While a worker is joined, `exited` is below `2^64 - 1`: it is at most the joins, below `2^63`. -/
theorem exited_lt {r : Run (arch lib Call Spawn)} {p : BitVec 64} {m T i : Nat} (hi : 1 ≤ i) (hT : i < T)
    (hn : JoinedH r p i m) (hinv : PoolAt r p T m) : (wordsAt (r.s m).mem p).exited + 1 < 2 ^ 64 := by
  have hbal := balance_of_joined hi hT hn hinv
  have hlt := Nat.mod_lt (wordsAt (r.s m).mem p).entry (show 0 < closedBit by decide)
  unfold Balance joins at hbal
  unfold closedBit at hlt hbal
  omega

/-- **A worker's exit keeps the invariant**: the worker is joined (it returned from `drain`), so thread 0 buffers
neither store of `0`. -/
theorem poolInv_exit (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (hp : Placed Closure0Closure1Closure12.code k) {r : Run (arch lib Call Spawn)} {m T i : Nat} (hi : 1 ≤ i)
    (hT : i < T) (hw : r.who m = i) (hs : Step (arch lib Call Spawn) i (r.s m) (r.s (m + 1)))
    {t : Thr MachineState} {p : BitVec 64} (ht : (r.s m).thr i = some t) (hr : t.mode = .run)
    (hpc : t.st.pc = Host.addrOf (k + 205)) (hl : ¬ lib (Host.addrOf (k + 205))) (hb : reg t.st.data .r14 = p)
    (hnw : NoWrap p poolBytes) (hmap : Mapped (r.s m).mem (exitedAt p) 8) (hn : JoinedH r p i m)
    (hinv : PoolAt r p T m) : PoolAt r p T (m + 1) := by
  have hbal := balance_of_joined hi hT hn hinv
  have hxe := exited_lt hi hT hn hinv
  have hbufs := direct_bufs hsp ht hr (hpc ▸ hl) (by rw [hpc]; exact fun e ↦ hl (e ▸ hsys))
    (flushAt_lock (hp.1.getElem?_of exitD_at rfl) hpc) hs
  obtain ⟨-, -, he, hx⟩ := exit_step hsys hsp hp ht hr hpc hl hb hnw hmap hxe hs
  exact ⟨bufC_nil hinv.1 (wordEnts_nil_of_joined hinv.1 hi hT hn) (fun j _ ↦ hbufs j) (hbufs i),
    .inl (balance_exit hbal hi hT hn (joinedH_exit ⟨hw, hs⟩ he hx) (joinedH_others hw) he hx)⟩

end

/-! ## `drain`'s `F` for a worker -/

/-- **The two words are apart from `drain`'s frame**: `F` of a worker's `drain` (the entry word and `exited`, which
its join and exit write) meets `Hyp.fFr`. -/
theorem words_not_frame {x : MachineData} (g : ProverAsm.Runtime.DrainWalk.Geo x) {q : BitVec 64}
    (h : WordByte (reg x .rdi) q) : ¬ InRange (DrainWalk.frame x) 88 q := by
  have ha := g.apart
  have hp := g.pool
  unfold Apart NoWrap poolBytes at *
  unfold WordByte entryAt exitedAt InRange DrainWalk.frame at *
  bv_omega

/-- **The two words are apart from the counter**: `F` meets `Hyp.fCtr`. -/
theorem words_not_ctr {x : MachineData} (g : ProverAsm.Runtime.DrainWalk.Geo x) {q : BitVec 64}
    (h : WordByte (reg x .rdi) q) : ¬ InRange (DrainWalk.ctrAt x) 8 q := by
  have hp := g.pool
  unfold NoWrap poolBytes at hp
  unfold WordByte entryAt exitedAt InRange DrainWalk.ctrAt poolCounter at *
  bv_omega

/-! ## The loop's segments in the relation -/

/-- **The rely of the worker's loop between the pool's words**: its frame agrees. -/
def RW (sp : BitVec 64) (d₁ d₂ : DataMem) : Prop := Ag (InRange (wframe sp) 80) (InRange (wframe sp) 80) d₁ d₂

/-- **The two words are apart from the worker's frame**, when the frame and the pool are. -/
theorem words_not_wframe {sp p : BitVec 64} (ha : Apart (wframe sp) 80 p poolBytes) (hp : NoWrap p poolBytes)
    (hw : NoWrap (wframe sp) 80) {q : BitVec 64} (h : WordByte p q) : ¬ InRange (wframe sp) 80 q := by
  unfold Apart NoWrap poolBytes at *
  unfold WordByte entryAt exitedAt InRange at *
  bv_omega

/-- **A segment of the worker's loop is a run within `RW`**, keeping any `F` apart from the frame (the pool's
words: `F`'s bytes are named by none of its entries once `StepAt`'s writes avoid `F`). -/
theorem wseg [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
    {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop} {tb sp : BitVec 64}
    (hlib : LibOffProg lib) {F : BitVec 64 → Prop}
    (hF : ∀ q, F q → ¬ InRange (wframe sp) 80 q) {Q : MachineState → Prop} {s : MachineState}
    (h : Eventually (WAcc sp) Q s) : Eventually (Lift.StepAt lib Call Spawn tb F (RW sp) (fun _ ↦ True)) Q s :=
  Lift.eventually_stepAt (fun _ _ h ↦ h) (fun _ _ _ _ h h₁ h₂ hag ↦ Lift.ag_resp h h₁ h₂ hag)
    (fun _ h ↦ DrainWalk.mem_bytesOf h) hF (Eventually.offLib hlib h)

/-! ## Along a run -/

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- **The pool's invariant along a run, up to `M`**: it holds at the start, and every step before `M` keeps it once
it has held up to the step's moment (flushes keep it by `bufC_flush`, and change no status; the steps of the
workers by `poolInv_quiet`, `poolInv_join`, `poolInv_exit`; thread 0's are the sites'). -/
theorem poolInv_upto {T : Nat} {p : BitVec 64} (r : Run (arch lib Call Spawn)) (h0 : PoolAt r p T 0) {M : Nat}
    (hstep : ∀ m, m < M → (∀ m' ≤ m, PoolAt r p T m') →
      Step (arch lib Call Spawn) (r.who m) (r.s m) (r.s (m + 1)) → PoolAt r p T (m + 1)) :
    ∀ m ≤ M, PoolAt r p T m :=
  inv_upto (fun m ↦ m) (PoolAt r p T) h0 fun m hm ih ↦ by
    by_cases hst : Step (arch lib Call Spawn) (r.who m) (r.s m) (r.s (m + 1))
    · exact hstep m hm ih hst
    have hj : ∀ j, JoinedH r p j (m + 1) ↔ JoinedH r p j m :=
      fun j ↦ joinedH_other fun h ↦ hst (by rw [h.1]; exact h.2)
    rcases r.next m with h | h | ⟨-, -, he⟩
    · exact absurd h hst
    · obtain ⟨hc, hs⟩ := ih m (Nat.le_refl _)
      exact poolInv_congr (fun j _ ↦ hj j) (bufC_flush hc hs h)
    · show PoolInv _ T p (r.s (m + 1))
      rw [he]; exact poolInv_congr (fun j _ ↦ hj j) (ih m (Nat.le_refl _))

/-- **The pool's invariant along a run**: `poolInv_upto` at every bound. -/
theorem poolInv_run {T : Nat} {p : BitVec 64} (r : Run (arch lib Call Spawn)) (h0 : PoolAt r p T 0)
    (hstep : ∀ m, (∀ m' ≤ m, PoolAt r p T m') →
      Step (arch lib Call Spawn) (r.who m) (r.s m) (r.s (m + 1)) → PoolAt r p T (m + 1)) :
    ∀ m, PoolAt r p T m :=
  fun m ↦ poolInv_upto r h0 (fun m' _ ↦ hstep m') m (Nat.le_refl _)

/-- **While worker `i` is joined, no site's wait ends**, at every moment of a run that keeps the invariant: the half
of a worker's rely that the pool gives (`drain_ends`' `hkeep`: thread 0 stays in its spin, so the job's words stay). -/
theorem joined_blocks_run {T : Nat} {p : BitVec 64} (r : Run (arch lib Call Spawn))
    (hinv : ∀ m, PoolAt r p T m) {i m : Nat} (hi : 1 ≤ i) (hT : i < T) (hj : JoinedH r p i m) :
    (wordsAt (r.s m).mem p).exited ≠ joins (wordsAt (r.s m).mem p).entry :=
  joined_blocks (J := fun j ↦ JoinedH r p j m) (hinv m).2 hi hT hj

/-- **A worker's step inside `drain` is quiet**: `drain_safe` up to the step's next moment (`SafeAt`), with the
worker's `F` the two words, gives `QuietAt` at every step before `drain`'s first end. So `poolInv_worker` takes
every step of `drain` and its claims, with no fact about their places. -/
theorem quietAt_of_safe {r : Run (arch lib Call Spawn)} {p : BitVec 64} {i n m : Nat} {x : MachineData}
    {J : DataMem → Prop} (hs : DrainWalk.SafeAt r i n (F := WordByte p) x J AtStop (m + 1)) (hnm : n ≤ m)
    (hIS : Lift.IS r i m)
    (hnot : ∀ n', n ≤ n' → n' ≤ m → ¬ ∃ t', (r.s n').thr i = some t' ∧ t'.mode = .run ∧
      DrainWalk.EndsAt x J AtStop t' ((r.s n').view (arch lib Call Spawn) i)) :
    Lift.QuietAt r i (WordByte p) m := by
  rcases hs with ⟨hq, -⟩ | ⟨n', h1, -, hq, -, hend⟩
  · exact hq m hnm (Nat.lt_succ_self m) hIS
  · rcases Nat.lt_or_ge m n' with h | h
    · exact hq m hnm h hIS
    · exact absurd hend (hnot n' h1 h)

/-- **A worker's step at a step within a rely whose writes avoid the words** is quiet: a segment of its loop
(`wseg`), a load of a word, or a step of its parking path. -/
theorem quietAt_of_stepAt (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    {r : Run (arch lib Call Spawn)} {p : BitVec 64} {i m : Nat} {t : Thr MachineState} {s : MachineState}
    {tb : BitVec 64} {R : DataMem → DataMem → Prop} {mid : MachineState → Prop} (ht : (r.s m).thr i = some t)
    (htb : t.tb = tb) (hr : t.mode = .run) (hat : Lift.At R t ((r.s m).view (arch lib Call Spawn) i) s)
    (hst : Lift.StepAt lib Call Spawn tb (WordByte p) R (fun _ ↦ True) s mid) (hIS : Lift.IS r i m) :
    Lift.QuietAt r i (WordByte p) m := by
  obtain ⟨l, -, -, -, hk, hbuf⟩ := (Lift.can_step_buf hsys hsp ht htb hr hat trivial hst).2 _ hIS.2 trivial
  exact ⟨hk, hbuf⟩

/-- **`drain`'s rely for a joined worker, up to `M`** (`drain_safe`'s `hkeep`; `drain_ends`' with `M` every moment):
from its join on, worker `i` stays joined while its steps are quiet on the words (`joinedH_stays`), so by the
invariant no site's wait ends (`joined_blocks`); the moves of thread 0 keep `R` while its site waits (the site's
guarantee: it writes neither the job's words nor `R`'s bytes in its spin), and the moves of the other workers keep
`R` (their claims' footprints, `XaddAt.apart`). -/
theorem worker_keepOn {r : Run (arch lib Call Spawn)} {p : BitVec 64} {T i n M : Nat}
    {R : DataMem → DataMem → Prop} (hi : 1 ≤ i) (hT : i < T) (hpool : ∀ m, m < M → PoolAt r p T m)
    (hlw : WordsOff r p i M) (hj : JoinedH r p i n)
    (hsite : ∀ m, n ≤ m → m < M → ¬ Lift.IS r i m → r.who m = 0 →
      (wordsAt (r.s m).mem p).exited ≠ joins (wordsAt (r.s m).mem p).entry →
      R ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i))
    (hoth : ∀ m, n ≤ m → m < M → ¬ Lift.IS r i m → r.who m ≠ 0 →
      R ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i)) :
    Lift.KeepOn r i (WordByte p) R n n M := fun m h1 h2 hIS hq ↦ by
  by_cases h0 : r.who m = 0
  · have hJ := joinedH_stays hlw hj (m - n) (by omega) (by rwa [Nat.add_sub_cancel' h1])
    rw [Nat.add_sub_cancel' h1] at hJ
    exact hsite m h1 h2 hIS h0 (joined_blocks (J := fun j ↦ JoinedH r p j m) (hpool m h2).2 hi hT hJ)
  · exact hoth m h1 h2 hIS h0

/-- **What a worker's step at `m` is**, for the invariant, the worker of the loop at `k`: quiet on the two words
(every step but its join and its exit: `quietAt_of_stepAt`, `quietAt_of_safe`), its join (at 201, not joined), or
its exit (at 205, joined). -/
def WStep (k : Nat) (r : Run (arch lib Call Spawn)) (p : BitVec 64) (i m : Nat) : Prop :=
  Lift.QuietAt r i (WordByte p) m ∨
    (∃ t, (r.s m).thr i = some t ∧ t.mode = .run ∧ t.st.pc = Host.addrOf (k + 201) ∧ reg t.st.data .r14 = p ∧
      (reg t.st.data .rcx).toNat = (reg t.st.data .rax).toNat + 1 ∧ (reg t.st.data .rax).toNat < 2 ^ 63 ∧
      ¬ JoinedH r p i m) ∨
    (∃ t, (r.s m).thr i = some t ∧ t.mode = .run ∧ t.st.pc = Host.addrOf (k + 205) ∧ reg t.st.data .r14 = p ∧
      JoinedH r p i m)

/-- **A worker's step keeps the invariant**, whichever it is. -/
theorem worker_step (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    {k : Nat} (hp : Placed Closure0Closure1Closure12.code k) (hl201 : ¬ lib (Host.addrOf (k + 201)))
    (hl205 : ¬ lib (Host.addrOf (k + 205))) {r : Run (arch lib Call Spawn)} {p : BitVec 64} {T N m i : Nat}
    (hnw : NoWrap p poolBytes) (hmapE : ∀ m, m ≤ N → Mapped (r.s m).mem (entryAt p) 8)
    (hmapX : ∀ m, m ≤ N → Mapped (r.s m).mem (exitedAt p) 8) (hjb : JoinsBounded r p T N) (hmN : m < N)
    (hi : 1 ≤ i)
    (hT : i < T) (hw : r.who m = i) (hs : Step (arch lib Call Spawn) i (r.s m) (r.s (m + 1)))
    (hlw : WordsOff r p i N) (hws : WStep k r p i m) (hist : ∀ m' ≤ m, PoolAt r p T m')
    (hns : ∀ m' ≤ m, ∀ j, 1 ≤ j → j < T → ¬ ∃ t, (r.s m').thr j = some t ∧ AtStop t.st) : PoolAt r p T (m + 1) := by
  have hinv := hist m (Nat.le_refl _)
  rcases hws with hq | ⟨t, ht, hr, hpc, hb, hcx, hax, hn⟩ | ⟨t, ht, hr, hpc, hb, hn⟩
  · exact poolInv_worker hi hs hq hlw hmN hinv
  · exact poolInv_join hsys hsp hp hi hT hw hs ht hr hpc hb hcx hax hl201 hnw (hmapE m hmN.le) (hjb m hmN hist hns) hn
      hinv
  · exact poolInv_exit hsys hsp hp hi hT hw hs ht hr hpc hl205 hb hnw (hmapX m hmN.le) hn hinv

/-- **The pool's invariant along a run up to `M`, the workers discharged**: it holds at every moment up to `M` when
it holds at the start, every step is by a thread below `T`, thread 0's steps before `M` keep it (the sites'
obligation, given each worker's earlier step a `WStep`, so a site can carry `CW`/`Win` by `cw_next`/`win_next`), each
worker's step before `M` is a `WStep` once the invariant has held up to it, and no worker stands
at a stop entry before `M`. -/
theorem poolInv_run_workers (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) {k : Nat} (hp : Placed Closure0Closure1Closure12.code k)
    (hl201 : ¬ lib (Host.addrOf (k + 201))) (hl205 : ¬ lib (Host.addrOf (k + 205))) (r : Run (arch lib Call Spawn))
    {p : BitVec 64} {T N : Nat} (hnw : NoWrap p poolBytes) (hmapE : ∀ m, m ≤ N → Mapped (r.s m).mem (entryAt p) 8)
    (hmapX : ∀ m, m ≤ N → Mapped (r.s m).mem (exitedAt p) 8) (hjb : JoinsBounded r p T N) (h0 : PoolAt r p T 0)
    (hT : ∀ m, Step (arch lib Call Spawn) (r.who m) (r.s m) (r.s (m + 1)) → r.who m < T)
    (hlw : ∀ i, 1 ≤ i → i < T → WordsOff r p i N)
    {M : Nat} (hMN : M ≤ N)
    (hsite : ∀ m, m < M → (∀ m' ≤ m, PoolAt r p T m') →
      (∀ m', m' < m → 1 ≤ r.who m' → Step (arch lib Call Spawn) (r.who m') (r.s m') (r.s (m' + 1)) →
        WStep k r p (r.who m') m') → r.who m = 0 →
      Step (arch lib Call Spawn) 0 (r.s m) (r.s (m + 1)) → PoolAt r p T (m + 1))
    (hwork : ∀ m, m < M → (∀ m' ≤ m, PoolAt r p T m') → 1 ≤ r.who m →
      Step (arch lib Call Spawn) (r.who m) (r.s m) (r.s (m + 1)) → WStep k r p (r.who m) m)
    (hns : ∀ m < M, ∀ j, 1 ≤ j → j < T → ¬ ∃ t, (r.s m).thr j = some t ∧ AtStop t.st) :
    ∀ m ≤ M, PoolAt r p T m :=
  poolInv_upto r h0 fun m hm ih hs ↦ by
    rcases Nat.eq_zero_or_pos (r.who m) with h | h
    · exact hsite m hm ih (fun m' hm' hi hs' ↦ hwork m' (by omega) (fun m'' h'' ↦ ih m'' (by omega)) hi hs') h
        (h ▸ hs)
    · exact worker_step hsys hsp hp hl201 hl205 hnw hmapE hmapX hjb (by omega) h (hT m hs) rfl hs (hlw _ h (hT m hs))
        (hwork m hm ih h hs) ih fun m' h' ↦ hns m' (by omega)

end

end ProverAsm.Threads.Pool
