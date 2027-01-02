import ProverX64V3Clmul.Runtime.Threads.Pool.Keeps

/-!
# The settled pool: the balance of joins, or a closed entry word and no worker joined (threads, step 2)

`Balance` does not hold at every moment: a site's opening stores `0` to `exited` before it stores `0` to the entry
word, so between the two `exited` is `0` while the entry word still counts the last dispatch's joins. Then the entry
word is closed and no worker is joined (the last site's wait ended, `site_quiet`), and a join cannot succeed.
`Settled` is the disjunction, and it is what every move keeps:

- `settled_same`: a move that changes neither word nor who is joined;
- `settled_flush`: a flush of an entry that holds neither word's bytes;
- `joined_blocks`: while a worker is joined, `exited` is not the entry word's joins, so no site's wait ends: the
  fact that keeps a joined worker's job in place (`drain_ends`' rely).

Who is joined is a predicate `J` on thread numbers (`Pool/Balance.lean`); a worker's join and exit are
`poolInv_join` and `poolInv_exit` (`Pool/Run.lean`), the opening's stores of `0` `opening_keeps`.
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverX64V3Clmul.Pool
open ProverAsm.Threads.DrainWalk (wordOf_tr in_lt)

/-- **The pool is settled**: the balance of joins holds, or the entry word is closed and no worker is joined. -/
def Settled (J : Nat → Prop) (T : Nat) (p : BitVec 64) {B G : Type} (S : Sys MachineState DataMem B G) : Prop :=
  Balance J T p S ∨ (Closed (wordsAt S.mem p).entry ∧ joinedAny J T = 0)

section
variable {J J' : Nat → Prop} {T : Nat} {p : BitVec 64} {B G : Type} {S S' : Sys MachineState DataMem B G} {i : Nat}

open Classical in
theorem not_joined_of_zero (h : joinedAny J T = 0) (hi : 1 ≤ i) (hT : i < T) : ¬ J i :=
  fun hj ↦ by
    have hm : i ∈ joinedSet J T := Finset.mem_filter.2 ⟨Finset.mem_range.2 hT, hi, hj⟩
    rw [Finset.card_eq_zero.mp h] at hm
    exact Finset.notMem_empty _ hm

/-- **A joined worker blocks the end of a site's wait**: `exited` is not the entry word's joins. -/
theorem joined_blocks (hs : Settled J T p S) (hi : 1 ≤ i) (hT : i < T) (hj : J i) :
    (wordsAt S.mem p).exited ≠ joins (wordsAt S.mem p).entry := by
  rcases hs with hb | ⟨-, h0⟩
  · exact fun he ↦ not_joined_of_zero (site_quiet hb he) hi hT hj
  · exact absurd hj (not_joined_of_zero h0 hi hT)

/-- **A move that changes neither word nor who is joined keeps the pool settled.** -/
theorem settled_same (hs : Settled J T p S) (h : ∀ j, 1 ≤ j → (J' j ↔ J j))
    (he : (wordsAt S'.mem p).entry = (wordsAt S.mem p).entry)
    (hx : (wordsAt S'.mem p).exited = (wordsAt S.mem p).exited) : Settled J' T p S' := by
  rcases hs with hb | ⟨hc, h0⟩
  · exact .inl (balance_same hb h he hx)
  · exact .inr ⟨he ▸ hc, (joinedAny_same h).trans h0⟩

end

/-! ## Flushes -/

/-- An entry that holds no byte `q` leaves `q` as it was. -/
theorem apply_get (m : DataMem) (e : Ent) (q : BitVec 64) (h : ∀ x ∈ e.bytes, x.1 ≠ q) :
    (Ent.apply m e).get? q = m.get? q := by
  rw [apply_eq]
  suffices ∀ (bs : List (BitVec 64 × Option UInt8)) (m : DataMem), (∀ x ∈ bs, x.1 ≠ q) →
      (bs.foldl put m).get? q = m.get? q
    from this _ m h
  intro bs
  induction bs with
  | nil => intro m _; rfl
  | cons x bs ih =>
    intro m h
    rw [List.foldl_cons, ih _ fun y hy ↦ h y (List.mem_cons_of_mem _ hy), get_put]
    simp [h x List.mem_cons_self]

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- **A flush lands one entry of the thread's buffer, or none.** -/
theorem flush_mem {S S' : Sys MachineState DataMem Ent G} {j : Nat} (h : Flush (arch lib Call Spawn) j S S') :
    S'.mem = S.mem ∨ ∃ g ∈ S.buf j, ∃ e ∈ g, S'.mem = Ent.apply S.mem e := by
  cases h with
  | head _ =>
    unfold Sys.pop
    split <;> rename_i hb
    · exact .inl rfl
    · exact .inl rfl
    · exact .inr ⟨_, by rw [hb]; exact List.mem_cons_self, _, List.mem_cons_self, rfl⟩
    · exact .inr ⟨_, by rw [hb]; exact List.mem_cons_self, _, List.mem_cons_self, rfl⟩
  | pass _ _ hk hj _ => exact .inr ⟨_, List.mem_of_getElem? hk, _, List.mem_of_getElem? hj, rfl⟩

/-- The words' bytes: the entry word's and `exited`'s. -/
def WordByte (p q : BitVec 64) : Prop := InRange (entryAt p) 8 q ∨ InRange (exitedAt p) 8 q

/-- **A flush of entries off a word leaves the word as it was.** -/
theorem flush_word {S S' : Sys MachineState DataMem Ent G} {j : Nat} (h : Flush (arch lib Call Spawn) j S S')
    {a : BitVec 64} (hav : ∀ g ∈ S.buf j, ∀ e ∈ g, ∀ x ∈ e.bytes, ¬ InRange a 8 x.1) :
    wordOf S'.mem a 8 = wordOf S.mem a 8 := by
  rcases flush_mem h with hm | ⟨g, hg, e, he, hm⟩
  · rw [hm]
  · rw [hm]
    exact wordOf_tr fun n hn ↦ apply_get _ _ _ fun x hx hxq ↦ hav g hg e he x hx (hxq ▸ in_lt hn (by decide))

/-- **A flush of entries that hold neither word keeps the pool settled.** -/
theorem settled_flush {J : Nat → Prop} {T : Nat} {p : BitVec 64} {S S' : Sys MachineState DataMem Ent G}
    {j : Nat} (hs : Settled J T p S) (h : Flush (arch lib Call Spawn) j S S')
    (hav : ∀ g ∈ S.buf j, ∀ e ∈ g, ∀ x ∈ e.bytes, ¬ WordByte p x.1) : Settled J T p S' :=
  settled_same hs (fun _ _ ↦ Iff.rfl) (flush_word h fun g hg e he x hx h' ↦ hav g hg e he x hx (.inl h'))
    (flush_word h fun g hg e he x hx h' ↦ hav g hg e he x hx (.inr h'))

/-! ## An opening's stores of `0`, landing -/

/-- **While the entry word is closed and no worker is joined**, a flush off the entry word (the opening's store of
`0` to `exited`, or to the job's words and the counter) keeps it so. -/
theorem settled_flush_closed {J : Nat → Prop} {T : Nat} {p : BitVec 64}
    {S S' : Sys MachineState DataMem Ent G} {j : Nat}
    (hc : Closed (wordsAt S.mem p).entry ∧ joinedAny J T = 0) (h : Flush (arch lib Call Spawn) j S S')
    (hav : ∀ g ∈ S.buf j, ∀ e ∈ g, ∀ x ∈ e.bytes, ¬ InRange (entryAt p) 8 x.1) : Settled J T p S' :=
  .inr ⟨by show closedBit ≤ wordOf S'.mem (entryAt p) 8; rw [flush_word h hav]; exact hc.1, hc.2⟩

omit [Host] in
/-- **The opening's store of `0` to the entry word, landed after its store of `0` to `exited`**: both words `0`, no
worker joined, so the balance holds. -/
theorem settled_zero {J : Nat → Prop} {T : Nat} {p : BitVec 64} {B G : Type}
    {S : Sys MachineState DataMem B G} (he : (wordsAt S.mem p).entry = 0) (hx : (wordsAt S.mem p).exited = 0)
    (h0 : joinedAny J T = 0) : Settled J T p S :=
  .inl (by simp [Balance, joins, he, hx, h0])

/-! ## Plain steps -/

/-- **A plain step** (at no draining instruction, no place of the library, not the `syscall`) leaves memory and the
other threads as they were: its entries join its buffer. -/
theorem plain_step (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) {S S' : Sys MachineState DataMem Ent G}
    {i : Nat} {t : Thr MachineState} (ht : S.thr i = some t) (hr : t.mode = .run) (hl : ¬ lib t.st.pc)
    (hns : t.st.pc ≠ Kraken.label! "syscall") (hnd : ¬ FlushAt Host.exe t.st)
    (h : Step (arch lib Call Spawn) i S S') :
    S'.mem = S.mem ∧ (∀ j, j ≠ i → S'.thr j = S.thr j) ∧ ∃ l, S'.thr i = some { t with st := l } := by
  cases h with
  | @exec _ _ l _ ht' _ _ _ _ _ _ _ =>
    rw [ht] at ht'; cases ht'
    exact ⟨by simp only [Sys.set]; rw [Lift.landed_nolib hl]; rfl, fun j hj ↦ by simp [Sys.set, hj], l,
      by simp only [Sys.set, ite_true]⟩
  | execD ht' _ _ _ _ hd _ _ =>
    rw [ht] at ht'; cases ht'
    exact absurd (hd.resolve_right fun h ↦ hns h.1) hnd
  | sleep ht' _ _ hw => rw [ht] at ht'; cases ht'; simp [arch, hns] at hw
  | wake _ _ ht' _ _ hk => rw [ht] at ht'; cases ht'; simp [arch, hns] at hk
  | spurious ht' hm => rw [ht] at ht'; cases ht'; rw [hr] at hm; cases hm
  | resume ht' hm => rw [ht] at ht'; cases ht'; rw [hr] at hm; cases hm
  | spawn _ ht' _ _ _ hs => rw [ht] at ht'; cases ht'; exact absurd (hsp _ _ _ _ _ _ hs.1) hl

end

end ProverAsm.Threads.Pool
