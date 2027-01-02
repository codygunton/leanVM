import ProverX64V3Clmul.Runtime.Threads.Pool.Keep0

/-!
# Thread 0's steps from the previous close to the opening keep the pool's invariant (threads, step 2)

`site_feet`'s `hsite` before the site's phase `Q`: thread 0's steps from the moment `w` at which the previous
site's wait ended after its close, up to its store of `0` to the entry word at `s - 1`. The pool is closed and quiet
at `w` (`CW`, `cw_of_wait`). Thread 0's steps up to its store to `exited` at `x` keep the words (its code between
the sites) or store `0` to the counter; then the store to `exited`, then no step of thread 0 until the store to the
entry word (`OpenTail`). The windows `CW` and `Win` (`Pool/Window.lean`) carry the facts across the other threads'
moves (`tail_carry`), and each of thread 0's steps keeps `PoolAt` (`tail_keep`).

A site's window is stated on the real run re-based at `w` (`Run.after`), so its moment `0` is `w`.
-/

/-- **The run from moment `w` on** (a site's window re-based at `w`): a run again, moment `n` being `w + n`. -/
def ProverAsm.Threads.Run.after {L M B G : Type} {A : ProverAsm.Threads.Arch L M B G} (r : ProverAsm.Threads.Run A)
    (w : Nat) : ProverAsm.Threads.Run A where
  s n := r.s (w + n)
  who n := r.who (w + n)
  next n := by simpa only [Nat.add_assoc] using r.next (w + n)

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverX64V3Clmul.Pool
open ProverAsm.Threads.Lift (IS)

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {r : Run (arch lib Call Spawn)} {p : BitVec 64} {T m : Nat}

/-- **An empty buffer names no byte**: at the first window, every worker parked with an empty buffer, `site_feet`'s
`hb0e` is an instance of this. -/
theorem bufIn_nil {j : Nat} {B : BitVec 64 → Prop} (h : (r.s m).buf j = []) : BufIn r j m B :=
  fun e he ↦ by simp [h] at he

/-- **Closed and quiet, kept by a step of thread 0 that keeps the words on its view** (none of them the library's
after it): it leaves the words, and whatever it adds to its buffer is off them. -/
theorem cw_quietAt (h : CW r p T m) (hIS : IS r 0 m) (hq : Lift.QuietAt r 0 (WordByte p) m)
    (hlw : ∀ q, WordByte p q → ¬ Call.own (r.s (m + 1)).lib q) : CW r p T (m + 1) := by
  refine cw_quiet0 h hIS.2 (wordsSame_of_quietAt hIS.2 hq hlw) (List.filter_eq_nil_iff.2 fun e he hw ↦ ?_)
  obtain ⟨x, hx, hxw⟩ : OnWords p e := by simpa using hw
  rcases hq.2 e he with ho | hoff
  · obtain ⟨g, hg, heg⟩ := List.mem_flatten.1 ho
    have := mem_wordEnts hg heg ⟨x, hx, hxw⟩
    rw [h.2.1] at this; cases this
  · exact hoff x hx hxw

/-- **Thread 0's steps from the previous close `w` to its store to the entry word at `s - 1`**: up to its store of
`0` to `exited` at `x`, each keeps the words on its view or stores `0` to the counter (the pool's word at 128); then
the store to `exited`; then no step of thread 0 until the store of `0` to the entry word. -/
def OpenTail (r : Run (arch lib Call Spawn)) (p : BitVec 64) (w s : Nat) : Prop :=
  ∃ x eX eE, w ≤ x ∧ x + 1 < s ∧
    (∀ m, w ≤ m → m < x → IS r 0 m → Lift.QuietAt r 0 (WordByte p) m ∨ ∃ e, Store0 r m e ∧ IsZ (p + 128#64) e) ∧
    IS r 0 x ∧ Store0 r x eX ∧ IsZ (exitedAt p) eX ∧
    (∀ m, x < m → m + 1 < s → ¬ IS r 0 m) ∧
    Store0 r (s - 1) eE ∧ IsZ (entryAt p) eE

variable (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
  {k : Nat} (hp : Placed Closure0Closure1Closure12.code k) (hl201 : ¬ lib (Host.addrOf (k + 201)))
  (hnw : NoWrap p poolBytes) {N : Nat} (hmapE : ∀ m, m ≤ N → Mapped (r.s m).mem (entryAt p) 8)
  (hT : ∀ m, Step (arch lib Call Spawn) (r.who m) (r.s m) (r.s (m + 1)) → r.who m < T)
  (hlF : ∀ m q, m ≤ N → WordByte p q → ¬ Call.own (r.s m).lib q)
include hsys hsp hp hl201 hnw hmapE hT hlF

/-- **The windows along the tail**: with the pool closed and quiet at `w`, the invariant up to `M` and each worker's
step below `M` a `WStep`, the pool is closed and quiet up to the store to `exited` at `x` (`cw_quietAt`,
`cw_counter`, `cw_next`), and between the two stores after it (`win_of_exited`, `win_next`). -/
theorem tail_carry {w s x : Nat} {eX : Ent} (hwx : w ≤ x) (hcw : CW r p T w)
    (hsh : ∀ m, w ≤ m → m < x → IS r 0 m → Lift.QuietAt r 0 (WordByte p) m ∨ ∃ e, Store0 r m e ∧ IsZ (p + 128#64) e)
    (hx : IS r 0 x) (hX : Store0 r x eX) (hzX : IsZ (exitedAt p) eX) (hno : ∀ m, x < m → m + 1 < s → ¬ IS r 0 m)
    {M : Nat} (hMN : M ≤ N) (hpool : ∀ m' ≤ M, PoolAt r p T m')
    (hwk : ∀ m', m' < M → 1 ≤ r.who m' → Step (arch lib Call Spawn) (r.who m') (r.s m') (r.s (m' + 1)) →
      WStep k r p (r.who m') m') :
    ∀ m, w ≤ m → m ≤ M → m < s → (m ≤ x → CW r p T m) ∧ (x < m → Win r p T m) := by
  intro m hwm
  induction m, hwm using Nat.le_induction with
  | base => exact fun _ _ ↦ ⟨fun _ ↦ hcw, fun h ↦ absurd h (by omega)⟩
  | succ m hwm ih =>
    intro hM hs
    have ih := ih (by omega) (by omega)
    have hinv := hpool m (by omega)
    have hwork := hwk m (by omega)
    have hlw : ∀ i, 1 ≤ i → i < T → WordsOff r p i (m + 1) := fun _ _ _ m' q hm' ↦ hlF m' q (by omega)
    by_cases h0 : IS r 0 m
    · rcases Nat.lt_trichotomy m x with hmx | hmx | hxm
      · -- a step of the code between the sites, or the store to the counter
        have hc := ih.1 hmx.le
        have hc' : CW r p T (m + 1) := by
          rcases hsh m hwm hmx h0 with hq | ⟨e, he, hz⟩
          · exact cw_quietAt hc h0 hq (hlF (m + 1) · (by omega))
          · exact cw_counter hc h0.2 he (counter_off hz)
        exact ⟨fun _ ↦ hc', fun h ↦ absurd h (by omega)⟩
      · -- the store to `exited`
        subst hmx
        exact ⟨fun h ↦ absurd h (by omega), fun _ ↦ (win_of_exited (ih.1 le_rfl) hx.2 hX hzX hinv).2⟩
      · exact absurd h0 (hno m hxm (by omega))
    · -- another thread's move, or a flush
      refine ⟨fun h ↦ cw_next hsys hsp hp hl201 hnw (hmapE m (by omega)) hinv (hT m) hwork hlw h0 (ih.1 (by omega)),
        fun h ↦ ?_⟩
      have hxm : x < m := by
        rcases Nat.lt_or_ge x m with h' | h'
        · exact h'
        · obtain rfl : m = x := by omega
          exact absurd hx h0
      exact win_next hsys hsp hp hl201 hnw (hmapE m (by omega)) hinv (hT m) hwork hlw h0 (ih.2 hxm)

/-- **Thread 0's steps along the tail keep the pool's invariant** (`site_feet`'s `hsite` from `w` to `s`): a step of
the code between the sites on a buffer with no entry on the words (`keep0_quiet`), the store to the counter
(`opening_off`), the store to `exited` in the closed and quiet pool (`win_of_exited`), the store to the entry word in
the window between the two (`opening_entry_of_win`). -/
theorem tail_keep {w s : Nat} (hcw : CW r p T w) (ht : OpenTail r p w s) {m : Nat} (hwm : w ≤ m) (hms : m < s)
    (hmN : m < N)
    (hpool : ∀ m' ≤ m, PoolAt r p T m')
    (hwk : ∀ m', m' < m → 1 ≤ r.who m' → Step (arch lib Call Spawn) (r.who m') (r.s m') (r.s (m' + 1)) →
      WStep k r p (r.who m') m') (hIS : IS r 0 m) :
    PoolAt r p T (m + 1) := by
  obtain ⟨x, eX, eE, hwx, hxs, hsh, hx, hX, hzX, hno, hEs, hzE⟩ := ht
  have hc := tail_carry hsys hsp hp hl201 hnw hmapE hT hlF hwx hcw hsh hx hX hzX hno hmN.le hpool hwk m hwm le_rfl
    hms
  have hinv := hpool m le_rfl
  rcases Nat.lt_trichotomy m x with hmx | hmx | hxm
  · rcases hsh m hwm hmx hIS with hq | ⟨e, he, hz⟩
    · exact (keep0_quiet hIS hq (hlF (m + 1) · hmN) (hc.1 hmx.le).2.1).1 hinv
    · exact opening_off he (counter_off hz) hinv
  · subst hmx
    exact (win_of_exited (hc.1 le_rfl) hIS.2 hX hzX hinv).1
  · have hm : m = s - 1 := by
      by_contra hne
      exact hno m hxm (by omega) hIS
    subst hm
    exact opening_entry_of_win (hc.2 hxm) hEs hzE hinv

end

/-! ## The next window's start, re-based at `b` -/

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {r : Run (arch lib Call Spawn)} {p : BitVec 64} {T b : Nat}

/-- A thread that never steps is never joined. -/
theorem joinedH_never {j : Nat} (h : ∀ m, ¬ IS r j m) : ∀ m, ¬ JoinedH r p j m := by
  intro m
  induction m with
  | zero => exact fun h0 ↦ h0
  | succ m ih =>
    rintro (hJ | ⟨-, hJ⟩)
    · obtain ⟨hIS, -⟩ := hJ
      exact h m hIS
    · exact ih hJ

/-- **The pool's invariant at a window's start, re-based**: at a moment `b` with the pool closed and quiet (`CW`: no
worker joined) and the threads from `T` on never stepping, the invariant at `b` is the re-based run's at `0`, where
no worker has joined yet (`site_feet`'s `PS.P0` at the next window, from `pool_feet_at`'s exported `PoolAt`). -/
theorem poolAt_after (hinv : PoolAt r p T b) (hcw : CW r p T b) (hnone : ∀ j m, T ≤ j → ¬ IS r j m) :
    PoolAt (r.after b) p T 0 := by
  have hz := joinedAny_zero_iff.mp hcw.2.2.2
  refine poolInv_congr (fun j hj ↦ ⟨fun h ↦ False.elim h, fun h ↦ ?_⟩) hinv
  rcases Nat.lt_or_ge j T with hjT | hjT
  · exact absurd h (hz j hj hjT)
  · exact absurd h (joinedH_never (fun m ↦ hnone j m hjT) b)

/-- **Closed and quiet at a window's start, re-based** (`site_feet`'s `PS.cw` at the next window). -/
theorem cw_after (hcw : CW r p T b) : CW (r.after b) p T 0 :=
  ⟨hcw.1, hcw.2.1, hcw.2.2.1, joinedAny_zero_iff.mpr fun _ _ _ h ↦ False.elim h⟩

/-- **Buffers well formed at a window's start, re-based** (`site_feet`'s `h0` at the next window): from the previous
window's start `w`, at any later moment `b` (`bufsOk_run`). -/
theorem h0_after {w : Nat} (h0 : BufsOk ((r.after w).s 0)) (hwb : w ≤ b) : BufsOk ((r.after b).s 0) := by
  have h : BufsOk (r.s (w + (b - w))) := bufsOk_run (r.after w) h0 (b - w)
  show BufsOk (r.s (b + 0))
  rwa [show b + 0 = w + (b - w) by omega]

/-- **The entry word at a window's start, re-based** (`site_feet`'s `PS.gs` at the next window): closed. -/
theorem gs_after (hcw : CW r p T b) :
    ¬ Closed (wordsAt ((r.after b).s 0).mem p).entry → (wordsAt ((r.after b).s 0).mem p).entry = 0 :=
  fun h ↦ absurd hcw.2.2.1 h

end

end ProverAsm.Threads.Pool
