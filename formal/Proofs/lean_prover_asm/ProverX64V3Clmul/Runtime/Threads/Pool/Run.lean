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

/-- **The pool's invariant**: the buffer clause and the settled pool. -/
def PoolInv (J : Nat → Prop) (T : Nat) (p : BitVec 64) (S : Sys MachineState DataMem Ent) : Prop :=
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

section
variable {J J' : Nat → Prop} {T : Nat} {p : BitVec 64}

/-- **The same state with a status that agrees** keeps the invariant. -/
theorem poolInv_congr {S : Sys MachineState DataMem Ent} (h : ∀ j, 1 ≤ j → (J' j ↔ J j)) (hi : PoolInv J T p S) :
    PoolInv J' T p S :=
  ⟨⟨hi.1.workers, hi.1.one, hi.1.shape, by rw [joinedAny_same h]; exact hi.1.quiet⟩, settled_same hi.2 h rfl rfl⟩

open Classical in
/-- **A step that changes neither word nor who is joined, and buffers no entry on the words**, keeps the
invariant. Thread `i`'s buffer is as it was, or has one more group `es`, off the words. -/
theorem poolInv_quiet {S S' : Sys MachineState DataMem Ent} {i : Nat} {es : List Ent} (h : PoolInv J T p S)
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
theorem wordEnts_nil_of_open {S : Sys MachineState DataMem Ent} (hc : BufC J T p S)
    (ho : ¬ Closed (wordsAt S.mem p).entry) : wordEnts p (S.buf 0) = [] :=
  Classical.byContradiction fun h ↦ ho (hc.quiet h).1

/-- With a worker joined, thread 0 buffers neither store of `0`. -/
theorem wordEnts_nil_of_joined {S : Sys MachineState DataMem Ent} (hc : BufC J T p S) {i : Nat} (hi : 1 ≤ i)
    (hT : i < T) (hj : J i) : wordEnts p (S.buf 0) = [] :=
  Classical.byContradiction fun h ↦ not_joined_of_zero (hc.quiet h).2 hi hT hj

/-- **A move that empties no buffer's words and leaves thread 0's buffer with none** keeps the clause, whatever it
does to the words in memory. -/
theorem bufC_nil {S S' : Sys MachineState DataMem Ent} {i : Nat} (hc : BufC J T p S)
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
variable [Host] {lib : Int64 → Prop} {Call : LibCalls}
  {Spawn : BitVec 64 → MachineState → MachineState → Option (Thr MachineState) → Prop} {k : Nat}

/-- A draining step of thread `i` leaves every buffer as it was (thread `i`'s was empty). -/
theorem direct_bufs (hsp : ∀ tb st st' o, Spawn tb st st' o → lib st.pc) {S S' : Sys MachineState DataMem Ent}
    {i : Nat} {t : Thr MachineState} (ht : S.thr i = some t) (hr : t.mode = .run) (hl : ¬ lib t.st.pc)
    (hns : t.st.pc ≠ Kraken.label! "syscall") (hd : FlushAt Host.exe t.st) (h : Step (arch lib Call Spawn) i S S') :
    ∀ j, S'.buf j = S.buf j := by
  cases h with
  | exec ht' _ _ _ _ hnd _ => rw [ht] at ht'; cases ht'; exact absurd (.inl hd) hnd
  | execD ht' _ _ _ hb _ _ _ =>
    rw [ht] at ht'; cases ht'
    intro j; by_cases hj : j = i
    · subst hj; simp [Sys.set, hb]
    · simp [Sys.set, hj]
  | sleep ht' _ _ hw => rw [ht] at ht'; cases ht'; simp [arch, hns] at hw
  | wake _ ht' _ _ hk => rw [ht] at ht'; cases ht'; simp [arch, hns] at hk
  | spurious ht' hm => rw [ht] at ht'; cases ht'; rw [hr] at hm; cases hm
  | resume ht' hm => rw [ht] at ht'; cases ht'; rw [hr] at hm; cases hm
  | spawn _ ht' _ _ _ hs => rw [ht] at ht'; cases ht'; exact absurd (hsp _ _ _ _ hs.1) hl

/-- **The pool's invariant at moment `m` of a run**, with the history status of the workers of the loop at `k`. -/
abbrev PoolAt (r : Run (arch lib Call Spawn)) (k T : Nat) (p : BitVec 64) (m : Nat) : Prop :=
  PoolInv (fun j ↦ JoinedH r k j m) T p (r.s m)

/-- At a step of thread `i`, every other thread's status is as it was. -/
theorem joinedH_others {r : Run (arch lib Call Spawn)} {m i : Nat} (hw : r.who m = i) :
    ∀ j, j ≠ i → (JoinedH r k j (m + 1) ↔ JoinedH r k j m) :=
  fun _ hji ↦ joinedH_other fun h ↦ hji (h.1.symm.trans hw)

/-- **A worker's join keeps the invariant**: a success needs the entry word open (it held RAX, below `2^63`), so
thread 0 buffers neither store of `0`; a failure changes nothing. The worker was not joined (it is in its loop), and
the entry word stays below `2^63 - 1` (`JoinsBounded`). -/
theorem poolInv_join (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb st st' o, Spawn tb st st' o → lib st.pc)
    (hp : Placed Closure0Closure1Closure12.code k) {r : Run (arch lib Call Spawn)} {m T i : Nat} (hi : 1 ≤ i)
    (hT : i < T) (hw : r.who m = i) (hs : Step (arch lib Call Spawn) i (r.s m) (r.s (m + 1)))
    {t : Thr MachineState} {p sp : BitVec 64} (ht : (r.s m).thr i = some t) (hr : t.mode = .run)
    (hj : AtJoin k sp p t.st) (hl : ¬ lib (Host.addrOf (k + 201))) (hnw : NoWrap p poolBytes)
    (hmap : Mapped (r.s m).mem (entryAt p) 8) (hc : (wordsAt (r.s m).mem p).entry + 1 < closedBit)
    (hn0 : ¬ JoinedH r k i m) (hinv : PoolAt r k T p m) : PoolAt r k T p (m + 1) := by
  obtain ⟨⟨hpc, -, hb, -⟩, hcx, -⟩ := hj
  have hbufs := direct_bufs hsp ht hr (hpc ▸ hl) (by rw [hpc]; exact fun e ↦ hl (e ▸ hsys))
    (flushAt_lock (hp.1.getElem?_of joinD_at rfl) hpc) hs
  have hjoin := joinedH_join hp ⟨hw, hs⟩ ht hpc
  have hoth := joinedH_others (k := k) hw
  obtain ⟨-, l, hl', -, ⟨hzf, -, he, hx⟩ | ⟨hzf, hmem⟩⟩ := join_step hsys hsp hp ht hr hpc hl hb hnw hmap hcx hs
  · have h1 : JoinedH r k i (m + 1) := hjoin.2 (.inl ⟨_, hl', hzf⟩)
    have hopen : ¬ Closed (wordsAt (r.s m).mem p).entry := by unfold Closed; omega
    refine ⟨bufC_nil hinv.1 (wordEnts_nil_of_open hinv.1 hopen) (fun j _ ↦ hbufs j) (hbufs i), ?_⟩
    rcases hinv.2 with hbal | ⟨hcl, -⟩
    · exact .inl (balance_join hbal hi hT hn0 h1 hoth he hc hx)
    · exact absurd hcl hopen
  · have h1 : ¬ JoinedH r k i (m + 1) := fun h ↦ (hjoin.1 h).elim (fun ⟨t', ht', hz⟩ ↦ by
        obtain rfl := Option.some.inj (hl'.symm.trans ht')
        have hz' : l.data.status.zf = true := hz
        rw [hzf] at hz'; cases hz') hn0
    refine poolInv_quiet (i := i) (es := []) hinv (fun j _ ↦ ?_) (by rw [wordsAt, wordsAt, hmem])
      (by rw [wordsAt, wordsAt, hmem]) (fun j _ ↦ hbufs j) (.inl (hbufs i))
    by_cases hji : j = i
    · subst hji; exact ⟨fun h ↦ absurd h h1, fun h ↦ absurd h hn0⟩
    · exact hoth j hji

/-- **A worker's exit keeps the invariant**: the worker is joined (it returned from `drain`), so thread 0 buffers
neither store of `0`. -/
theorem poolInv_exit (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb st st' o, Spawn tb st st' o → lib st.pc)
    (hp : Placed Closure0Closure1Closure12.code k) {r : Run (arch lib Call Spawn)} {m T i : Nat} (hi : 1 ≤ i)
    (hT : i < T) (hw : r.who m = i) (hs : Step (arch lib Call Spawn) i (r.s m) (r.s (m + 1)))
    {t : Thr MachineState} {p : BitVec 64} (ht : (r.s m).thr i = some t) (hr : t.mode = .run)
    (hpc : t.st.pc = Host.addrOf (k + 205)) (hl : ¬ lib (Host.addrOf (k + 205))) (hb : reg t.st.data .r14 = p)
    (hnw : NoWrap p poolBytes) (hmap : Mapped (r.s m).mem (exitedAt p) 8)
    (hxe : (wordsAt (r.s m).mem p).exited + 1 < 2 ^ 64) (hn : JoinedH r k i m) (hinv : PoolAt r k T p m) :
    PoolAt r k T p (m + 1) := by
  have hbufs := direct_bufs hsp ht hr (hpc ▸ hl) (by rw [hpc]; exact fun e ↦ hl (e ▸ hsys))
    (flushAt_lock (hp.1.getElem?_of exitD_at rfl) hpc) hs
  obtain ⟨-, -, he, hx⟩ := exit_step hsys hsp hp ht hr hpc hl hb hnw hmap hxe hs
  have h1 := joinedH_exit hp ⟨hw, hs⟩ ht hpc
  refine ⟨bufC_nil hinv.1 (wordEnts_nil_of_joined hinv.1 hi hT hn) (fun j _ ↦ hbufs j) (hbufs i), ?_⟩
  rcases hinv.2 with hbal | ⟨-, h0⟩
  · exact .inl (balance_exit hbal hi hT hn h1 (joinedH_others hw) he hx)
  · exact absurd hn (not_joined_of_zero (J := fun j ↦ JoinedH r k j m) h0 hi hT)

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
theorem wseg [Host] {lib : Int64 → Prop} {Call : LibCalls}
    {Spawn : BitVec 64 → MachineState → MachineState → Option (Thr MachineState) → Prop} {tb sp : BitVec 64}
    (hlib : ∀ pc, lib pc → Host.exe.directivesAtAddress pc = []) {F : BitVec 64 → Prop}
    (hF : ∀ q, F q → ¬ InRange (wframe sp) 80 q) {Q : MachineState → Prop} {s : MachineState}
    (h : Eventually (WAcc sp) Q s) : Eventually (Lift.StepAt lib Call Spawn tb F (RW sp)) Q s :=
  Lift.eventually_stepAt hlib (fun _ _ h ↦ h) (fun _ _ _ _ h h₁ h₂ hag ↦ Lift.ag_resp h h₁ h₂ hag)
    (fun _ h ↦ DrainWalk.mem_bytesOf h) hF h

/-! ## Along a run -/

section
variable [Host] {lib : Int64 → Prop} {Call : LibCalls}
  {Spawn : BitVec 64 → MachineState → MachineState → Option (Thr MachineState) → Prop}

/-- **The pool's invariant along a run**: it holds at the start, and every step keeps it once it has held up to the
step's moment (flushes keep it by `bufC_flush`, and change no status; the steps of the workers by `poolInv_quiet`,
`poolInv_join`, `poolInv_exit`; thread 0's are the sites'). -/
theorem poolInv_run {k T : Nat} {p : BitVec 64} (r : Run (arch lib Call Spawn)) (h0 : PoolAt r k T p 0)
    (hstep : ∀ m, (∀ m' ≤ m, PoolAt r k T p m') →
      Step (arch lib Call Spawn) (r.who m) (r.s m) (r.s (m + 1)) → PoolAt r k T p (m + 1)) :
    ∀ m, PoolAt r k T p m :=
  inv_run (fun m ↦ m) (PoolAt r k T p) h0 fun m ih ↦ by
    by_cases hst : Step (arch lib Call Spawn) (r.who m) (r.s m) (r.s (m + 1))
    · exact hstep m ih hst
    have hj : ∀ j, JoinedH r k j (m + 1) ↔ JoinedH r k j m :=
      fun j ↦ joinedH_other fun h ↦ hst (by rw [h.1]; exact h.2)
    rcases r.next m with h | h | ⟨-, -, he⟩
    · exact absurd h hst
    · obtain ⟨hc, hs⟩ := ih m (Nat.le_refl _)
      exact poolInv_congr (fun j _ ↦ hj j) (bufC_flush hc hs h)
    · show PoolInv _ T p (r.s (m + 1))
      rw [he]; exact poolInv_congr (fun j _ ↦ hj j) (ih m (Nat.le_refl _))

/-- **While worker `i` is joined, no site's wait ends**, at every moment of a run that keeps the invariant: the half
of a worker's rely that the pool gives (`drain_ends`' `hkeep`: thread 0 stays in its spin, so the job's words stay). -/
theorem joined_blocks_run {k T : Nat} {p : BitVec 64} (r : Run (arch lib Call Spawn))
    (hinv : ∀ m, PoolAt r k T p m) {i m : Nat} (hi : 1 ≤ i) (hT : i < T) (hj : JoinedH r k i m) :
    (wordsAt (r.s m).mem p).exited ≠ joins (wordsAt (r.s m).mem p).entry :=
  joined_blocks (hinv m).2 hi hT hj

end

end ProverAsm.Threads.Pool
