import ProverX64V3Clmul.Runtime.Threads.Pool.FeetL
import ProverX64V3Clmul.Runtime.Threads.Pool.Carry

/-!
# A site's dispatch inside the footprint table: one induction over time (threads, step 2)

The site's joint rely (`site_rely_at`: the dispatch's threads in `drain` keep one another's bytes) and the pool's
footprint table (`pool_feet_at`: every thread within its place's footprint) each need the other's conclusion below
the move: a worker out of `drain` is within its footprint by where it stands (`WPos`), which needs `drain`'s safety up
to the move (`DrainHyp`), which needs `drain`'s rely, which needs the others' footprints. Here they are one induction:
`pool_feet_at` at the site's pieces, within the horizon `m < b` (the window's end, the next opening).

- the table's `Dw` is what a thread of the dispatch writes in `drain` (`WrD`) or may still buffer of it (`WrE`);
  thread 0's `W0` is that or `Wo0` (its own writes out of `drain`); a worker's reads are `RdAt` in `drain`, `RoW`
  out of it, thread 0's `Ro0`;
- the fact carried beside the footprints (`Ex`) is `drain`'s own footprint and `lock xadd`s (`XOn`) for a thread in
  `drain`, so the table's footprints give the site's (`WrS`, `RdS` with `Wo`/`Ro` a worker's own footprint and
  thread 0's `Wo0`/`Ro0`), and from them the counter's bound (`ctrUp_feet`);
- the phases with their own rely are `drain` (`InD`: `entry_rd` and `rd_foot`; its rely by `site_rely_at`) and thread
  0's `Q` (`hAq`, `hBq`, `site0_q`'s);
- `DrainHyp` at each horizon `M` is `entry_rd` with the rely from the footprints below `M`, a worker's entry of
  `drain` in the window being its entry of the dispatch (`hent`); at its exit a worker is within `exited` and what
  `drain` left (`ret_foot`, from `Ex` at its last move in `drain`; `WPos.ret` remembers that `drain`: `RetFrom`).

- `WorkerWords`, `words_in`, `words_not_own`: the words a worker's `drain` keeps are its own, off its claims' stack;
- `site_feet`: the table at a site's window, with the counter's bound and each thread's `drain` safe;
- `site_apart`: its `hCo`, `hCr`, `hCc` from the layout, thread 0's as `site0_apart`, a worker's own footprint's.
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverX64V3Clmul.Pool
open ProverAsm.Threads.Site ProverAsm.Threads.DrainWalk ProverAsm.Threads.Start
open ProverAsm.Threads.Lift (IS)

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- **A worker's own words**: its stack, its thread-local block, its `Thread`'s count. -/
def WorkerWords (L : PoolLayout) (j : Nat) (q : BitVec 64) : Prop :=
  InRange (L.stack j).1 (L.stack j).2 q ∨ InRange (L.tls j).1 (L.tls j).2 q ∨ InRange (L.record j) 8 q

/-- **The words a worker's `drain` keeps are its own**: the loop frame's two words lie in its stack (`StackIn` of
`ParkLayAt`), `CURRENT` in its thread-local block (`ParkFeet.hcT`), the count at its `Thread`. -/
theorem words_in {k : Nat} {r : Run (arch lib Call Spawn)} {L : PoolLayout} {rt : Runtime} {j num N : Nat}
    {sp0 : BitVec 64} {Wf : Nat → Nat → BitVec 64 → Prop} (P : ParkFeet Call k r L rt j num N sp0 Wf) {q : BitVec 64}
    (hq : FWordByte (sp0 - 376#64) q ∨
      XB (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel)) (L.record j + 16#64) q) :
    WorkerWords L j q := by
  rcases hq with hq | hq | hq
  · have Y := P.hY
    unfold ParkLayAt at Y
    have hs := Y.stack
    have hn := Y.nwS
    refine .inl ?_
    simp only [StackIn, NoWrap, InRange, wframe] at hs hn ⊢
    rcases hq with hq | hq <;> simp only [InRange] at hq <;> bv_omega
  · exact .inr (.inl (P.hcT q hq))
  · rw [BitVec.add_sub_cancel] at hq
    exact .inr (.inr hq)

/-- **The words a worker's `drain` keeps are off its claims' stack** (`Own`, below `drain`'s entry RSP `sp - 8`, in
the worker's stack: `hOwn`): the loop frame's words above that RSP, `CURRENT` and the count apart from the stack
(`ParkLayAt`'s `aCura`, `aCount`). -/
theorem words_not_own {x : MachineData} {S : Nat} {L : PoolLayout} {rt : Runtime} {j num : Nat}
    {sp0 : BitVec 64} (Y : ParkLayAt L rt j num sp0) (hx : rspOf x = (sp0 - 376#64) - 8#64) (hS : S + 200 < 2 ^ 64)
    (hOwn : ∀ q, Own x S q → InRange (L.stack j).1 (L.stack j).2 q) {q : BitVec 64}
    (hq : FWordByte (sp0 - 376#64) q ∨
      XB (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel)) (L.record j + 16#64) q) :
    ¬ Own x S q := by
  unfold ParkLayAt at Y
  intro ho
  rcases hq with hq | hq | hq
  · simp only [FWordByte, Own, InRange, frame, hx] at hq ho
    rcases hq with hq | hq <;> bv_omega
  · obtain ⟨hnw, hap, -⟩ := Y.aCura
    have hnS := Y.nwS
    have hs := hOwn q ho
    simp only [Apart, NoWrap, InRange] at hnw hap hnS hs hq
    bv_omega
  · rw [BitVec.add_sub_cancel] at hq
    obtain ⟨hnw, hap, -⟩ := Y.aCount
    have hnS := Y.nwS
    have hs := hOwn q ho
    simp only [Apart, NoWrap, InRange] at hnw hap hnS hs hq
    bv_omega

/-- **A move within its mover's footprint leaves a word apart from it**: a step keeps the word on the mover's view and
lands only the library's bytes in memory, or runs on an empty buffer (its view memory); a flush lands an entry of
the buffer, within the footprint; the idle move changes nothing. The word none of the library's after the move. -/
theorem word_still {r : Run (arch lib Call Spawn)} {m : Nat} {a : BitVec 64} {Wr Rd : BitVec 64 → Prop}
    (hf : FootAt r (r.who m) m Wr Rd) (hW : ∀ q, Wr q → ¬ InRange a 8 q)
    (hl : ∀ q, InRange a 8 q → ¬ Call.own (r.s (m + 1)).lib q) :
    wordOf (r.s (m + 1)).mem a 8 = wordOf (r.s m).mem a 8 := by
  rcases r.next m with hs | hfl | ⟨-, -, he⟩
  · rcases (step_bufs hs).2 with h | ⟨h0, h1⟩
    · exact wordOf_tr fun n hn ↦ h _ (hl _ (in_lt hn (by decide)))
    have hk := (hf.wr ⟨rfl, hs⟩).1
    have e0 : (r.s m).view (arch lib Call Spawn) (r.who m) = (r.s m).mem := by simp [Sys.view, Arch.view, h0]
    have e1 : (r.s (m + 1)).view (arch lib Call Spawn) (r.who m) = (r.s (m + 1)).mem := by
      simp [Sys.view, Arch.view, h1]
    rw [e0, e1] at hk
    exact wordOf_tr fun n hn ↦ hk _ ⟨fun hw ↦ hW _ hw (in_lt hn (by decide)), hl _ (in_lt hn (by decide))⟩
  · exact flush_word hfl fun g hg e he x hx hq ↦ hW _ (hf.buf e (List.mem_flatten.2 ⟨g, hg, he⟩) x hx) hq
  · rw [he]

/-- **The generation moves only where its mover's footprint holds it** (`word_still` at the generation), the
generation none of the library's. So at a site the generation moves only at thread 0's bump: the workers' footprints
and thread 0's out of its opening are apart from it (`genOnce_of`'s `hmv`). -/
theorem gen_still {r : Run (arch lib Call Spawn)} {m : Nat} {p : BitVec 64} {Wr Rd : BitVec 64 → Prop}
    (hf : FootAt r (r.who m) m Wr Rd) (hW : ∀ q, Wr q → ¬ GenByte p q)
    (hl : ∀ q, GenByte p q → ¬ Call.own (r.s (m + 1)).lib q) : ¬ GenMoves r p m :=
  fun h ↦ h (word_still hf hW hl)

/-- **Thread 0's opening moves the generation at most once** (OPEN, internal; each site's obligation): of thread 0's
steps from `s` to `e` (its opening, up to its call of `drain`), at most one moves the generation.
`QuietOpen` does not give this: its `quiet` lets each step of the opening's walk be an atomic access to the
generation (`(reg m .rdi, 8)`) any number of times, `μ` bounding only the walk's length; and without it a worker
could join again after each move, so the entry word's count would have no bound (`GenSite.once`). A site discharges
it from its code: the opening's tail has one `lock incq` on the pool (`openingTail`, `all_openings`) and no other
instruction of its walk from the opening to `drain`'s call is an atomic access to the generation (at `replicate`:
`repl_lockGen`). -/
def OpenOnceGen (r : Run (arch lib Call Spawn)) (p : BitVec 64) (s e : Nat) : Prop :=
  ∀ m m', s ≤ m → m < m' → m' < e → IS r 0 m → IS r 0 m' → GenMoves r p m → GenMoves r p m' → False

/-- **`GenSite.once` at a horizon `N`, from the window's pieces** (`site_feet`, at a moment `a` before the window
opens): below `a` the previous window's `GenSite` (`hpre`); at `a` the entry word closed (`hca`); from `a` on the
generation moves only at thread 0's steps in its opening `[s, e)` (`hmv`), and there at most once (`OpenOnceGen`).
Two moves on either side of `a` have `a` between them. -/
theorem genOnce_of {r : Run (arch lib Call Spawn)} {p : BitVec 64} {a s e N : Nat} (hpre : GenSite r p a)
    (hca : Closed (wordsAt (r.s a).mem p).entry)
    (hmv : ∀ m, a ≤ m → m < N → GenMoves r p m → IS r 0 m ∧ s ≤ m ∧ m < e) (hone : OpenOnceGen r p s e) :
    ∀ s₁ s₂, s₁ < s₂ → s₂ < N → GenMoves r p s₁ → GenMoves r p s₂ →
      ∃ c, s₁ < c ∧ c ≤ s₂ ∧ Closed (wordsAt (r.s c).mem p).entry := by
  intro s₁ s₂ h12 h2N g1 g2
  by_cases h2a : s₂ < a
  · exact hpre.once s₁ s₂ h12 h2a g1 g2
  by_cases h1a : s₁ < a
  · exact ⟨a, h1a, by omega, hca⟩
  obtain ⟨i1, l1, -⟩ := hmv s₁ (by omega) (by omega) g1
  obtain ⟨i2, -, u2⟩ := hmv s₂ (by omega) h2N g2
  exact (hone s₁ s₂ l1 h12 u2 i1 i2 g1 g2).elim

omit [Host] in
/-- The generation is apart from the pool's two words. -/
theorem gen_not_word {p q : BitVec 64} (h : GenByte p q) : ¬ WordByte p q := by
  unfold GenByte WordByte InRange entryAt exitedAt at *
  rintro (h' | h') <;> bv_omega

/-- **The generation is off a worker's loop frame**, the frame in the worker's stack and the stack apart from the
pool (`ParkLayAt`). -/
theorem gen_not_wframeL {L : PoolLayout} {rt : Runtime} {j num : Nat} {sp0 : BitVec 64}
    (Y : ParkLayAt L rt j num sp0) {q : BitVec 64} (hq : GenByte L.p q) :
    ¬ InRange (wframe (sp0 - 376#64)) 80 q := by
  unfold ParkLayAt at Y
  have hs := Y.stack
  have hp := Y.pool
  have hnS := Y.nwS
  have hnP := Y.nwP
  simp only [StackIn, Apart, NoWrap, InRange, GenByte, poolBytes] at hs hp hnS hnP hq ⊢
  generalize wframe (sp0 - 376#64) = w at hs ⊢
  intro h
  bv_omega

omit [Host] in
/-- An access off the pool (`AccIn`) is off the generation. -/
theorem accIn_gen {f : PF} {s : BitVec 64 × Nat} {a : BitVec 64} {n : Nat} (h : AccIn f s a n)
    (hnw : NoWrap f.p poolBytes) {q : BitVec 64} (hq : GenByte f.p q) : ¬ InRange a n q := by
  obtain ⟨h1, -, h3⟩ := h
  simp only [Apart, NoWrap, InRange, GenByte, poolBytes] at h1 h3 hnw hq ⊢
  intro h'
  bv_omega

/-- **The parking path's writes are off the generation** (`ParkLayAt`): its accesses are `AccIn`, its stack below
the frame in the worker's stack, apart from the pool. -/
theorem parkWr_gen {L : PoolLayout} {rt : Runtime} {j num : Nat} {sp0 : BitVec 64}
    (Y : ParkLayAt L rt j num sp0) {q : BitVec 64} (hq : GenByte L.p q) :
    ¬ ParkWr ⟨sp0 - 376#64, L.p, Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel), BitVec.ofNat 64 (3 * num),
      0#64⟩ rt (L.record j) L.wp (L.tls j).1 L.errnoOff q := by
  unfold ParkLayAt at Y
  rintro (h | h | h | h | h)
  · exact accIn_gen Y.aFlag Y.nwP hq h
  · exact accIn_gen Y.aCount Y.nwP hq h
  · exact accIn_gen Y.aPark Y.nwP hq h
  · exact accIn_gen Y.aErrno Y.nwP hq h
  · have hs := Y.stack
    have hp := Y.pool
    have hnS := Y.nwS
    have hnP := Y.nwP
    simp only [StackIn, Apart, NoWrap, InRange, GenByte, poolBytes] at hs hp hnS hnP hq h
    have hb : (BitVec.ofNat 64 rt.budget).toNat = rt.budget := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have hsub : (wframe (sp0 - 376#64) - BitVec.ofNat 64 rt.budget).toNat =
        (wframe (sp0 - 376#64)).toNat - rt.budget := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hb]; omega), hb]
    generalize wframe (sp0 - 376#64) - BitVec.ofNat 64 rt.budget = c at h hsub
    generalize wframe (sp0 - 376#64) = w at hs hsub
    bv_omega

/-- **`PoolSetup.bog` at a worker's `PoolBo`**: its parking path's writes by `parkWr_gen`, its start's off the
generation (`hwS`, the start's layout, as `startWr_offFs`'s `hw` for the words). -/
theorem poolBo_gen {L : PoolLayout} {rt : Runtime} {j num : Nat} {sp0 box tp : BitVec 64}
    (Y : ParkLayAt L rt j num sp0) (hwS : ∀ q, Start.StartWr L j box tp L.wp num q → ¬ GenByte L.p q)
    {q : BitVec 64} (hq : GenByte L.p q) :
    ¬ PoolBo L j box tp L.wp num ⟨sp0 - 376#64, L.p, Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel),
      BitVec.ofNat 64 (3 * num), 0#64⟩ rt (L.record j) (L.tls j).1 L.errnoOff q :=
  fun h ↦ h.elim (fun h ↦ hwS q h hq) (parkWr_gen Y hq)

omit [Host] in
/-- The pool's two words and the generation lie in the pool's bytes. -/
theorem fg_pool {p q : BitVec 64} (hnw : NoWrap p poolBytes) (h : FG p q) : InRange p poolBytes q := by
  unfold FG GenByte WordByte InRange entryAt exitedAt NoWrap poolBytes at *
  rcases h with (h | h) | h <;> bv_omega

omit [Host] in
/-- The counter lies in the pool's bytes. -/
theorem ctr_pool {p q : BitVec 64} (hnw : NoWrap p poolBytes) (h : InRange (p + 128#64) 8 q) :
    InRange p poolBytes q := by
  unfold InRange NoWrap poolBytes at *
  bv_omega

omit [Host] in
/-- The workers' array word lies in the pool's bytes. -/
theorem arr_pool {p q : BitVec 64} (hnw : NoWrap p poolBytes) (h : InRange (p + BitVec.ofNat 64 576) 8 q) :
    InRange p poolBytes q := by
  unfold InRange NoWrap poolBytes at *
  bv_omega

/-- **What `drain` may write at a site** (`WrAt` at `siteW`): its own stack and frame (`Own`), the counter, or a
claim's bytes. -/
theorem wrAt_in {r : Run (arch lib Call Spawn)} {x : MachineData} {W : Claim → BitVec 64 → Prop} {S wk i n m : Nat}
    (g : ProverAsm.Runtime.DrainWalk.Geo x) {q : BitVec 64} (h : WrAt r i n x (siteW x W S wk) m q) :
    Own x S q ∨ InRange (ctrAt x) 8 q ∨ ∃ c, W c q := by
  rcases h with hf | ⟨hc, -⟩ | ⟨_, _, _, _, -, -, -, -, hs | ho⟩
  · exact .inl (own_fr g hf)
  · exact .inr (.inl hc)
  · exact .inr (.inr ⟨_, hs⟩)
  · exact .inl ho

omit [Host] in
/-- The pool's words, the generation and the array word lie in the pool's bytes. -/
theorem z_pool {p q : BitVec 64} (hnw : NoWrap p poolBytes)
    (h : FG p q ∨ InRange (p + BitVec.ofNat 64 576) 8 q) : InRange p poolBytes q :=
  h.elim (fg_pool hnw) (arr_pool hnw)

omit [Host] in
/-- **The counter, the pool's word at 128, is apart from its words, the generation and the array word.** -/
theorem ctr_not_z {p q : BitVec 64} (hnw : NoWrap p poolBytes) (hc : InRange (p + 128#64) 8 q) :
    ¬ (FG p q ∨ InRange (p + BitVec.ofNat 64 576) 8 q) := by
  unfold FG GenByte WordByte InRange entryAt exitedAt NoWrap poolBytes at *
  rintro (((h | h) | h) | h) <;> bv_omega

/-- **What POOL's setup gives a site's window at its start** (`site_feet`; each field only the setup, or the
previous window, can show). The window's run starts at moment `0`: the real run re-based (`Run.after`) at the moment
`w` the previous site's wait reached `out` after its close, or at the setup's end for the first site; the workers
may stand at any `WorkerAt` place there (ThreadPool18's re-basing at moment 0: `Walked0`, `ParkStart0`, `StartIn`,
`site_feet`'s `hPF0`, `hPS0`, `hS`), their buffers naming only their frame and `Bo` (`hb0e`). `s` is the
moment after this site's opening stores `0` to the entry word:
- `gs`: the entry word closed or `0` at moment `0`;
- `P0`: `PoolAt` at moment `0`. At the first window the setup's pool (`PoolThere`); at a later one the previous
  window's induction at its `out` (`pool_feet_at`'s `hpool`; the previous `DrainEnds`' proof, not its statement);
- `cw`: the pool closed and quiet at moment `0` (`CW`): at a later window `cw_of_wait` at the previous `out`, from
  the previous `DrainEnds`' conclusion there (`I`, `Waited`: the entry word closed, `exited` its joins; thread 0's
  view the memory, so no entry on the words in its buffer) and `PoolAt`; at the first window the setup's (no worker
  ever joined, the entry word closed since the pool's creation);
- `tail`: thread 0's steps from moment `0` to `s` (`OpenTail`): up to the opening's store to `exited` they keep the
  words on thread 0's view, or store `0` to the counter; then the stores to `exited` and the entry word. The three
  stores and their order are the opening's directives (`opening_prog`, `all_openings`). That the steps before them
  keep the entry word is `between_jobs`' `Quiet r 0 (IdleW L)` (`IdleBytes` holds the entry word) from the previous
  `drain`'s return to the opening; that they keep `exited` is proved by nothing yet: `exited` is not in `IdleW` (the
  opening's store writes it), so it needs `exited` out of what thread 0's code between the sites writes before the
  opening's tail;
- `bog`: each worker's `Bo` off the generation. At `Bo := PoolBo` by `poolBo_gen` from `ParkLayAt`, with the start's
  writes (`StartWr`: the worker's stack and thread-local block, its box, its `Thread`'s block, its record in the
  workers' array, std's `DTORS` key, its `errno` word) apart from the pool: each is a live block other than the pool
  (`PoolLive`, `LiveDisjoint`), a thread's own region apart from every live block, or a static. No start premise
  gives this (`StartWordsApart.reads` is apart from the workers' array word only); it is a fact about the pool's
  objects, so the setup's. -/
structure PoolSetup (r : Run (arch lib Call Spawn)) (L : PoolLayout) (Bo : Nat → BitVec 64 → Prop) (s : Nat) :
    Prop where
  gs : ¬ Closed (wordsAt (r.s 0).mem L.p).entry → (wordsAt (r.s 0).mem L.p).entry = 0
  P0 : PoolAt r L.p L.T 0
  bog : ∀ j q, 1 ≤ j → j < L.T → Bo j q → ¬ GenByte L.p q
  cw : CW r L.p L.T 0
  tail : OpenTail r L.p 0 s

/-- **`SomeOn` is `MapInv` at the moment**: the same two clauses. -/
theorem someOn_of_mapInv {r : Run (arch lib Call Spawn)} {K : BitVec 64 → Prop} {m : Nat} (h : MapInv K (r.s m)) :
    SomeOn r K m :=
  ⟨h.1, fun j ↦ h.2 j⟩

/-- **`SomeOn` at every moment of a window** (`site_feet`'s `hJs`, `site0_rely`'s `hSo` and `hSw`): `K` mapped at
the window's start with no buffered entry unmapping a byte of it (`MapInv`), none of it the library's after any move,
and the library's contracts: no call unmaps a byte it does not own at its end (`LibContracts.mapsKept`), nor does
`pthread_create` (`SpawnOk`). -/
theorem someOn_run {rt : Runtime} {L : PoolLayout} {r : Run (arch lib Call Spawn)} {K : BitVec 64 → Prop}
    (hMK : MapsKept Call) (hSO : SpawnOk Call Spawn rt L) (h0 : MapInv K (r.s 0))
    (hown : ∀ m q, K q → ¬ Call.own (r.s (m + 1)).lib q) (m : Nat) : SomeOn r K m :=
  someOn_of_mapInv (mapInv_run (N := m) h0 (fun m' _ ↦ hown m') (fun m' _ ↦ libKeepsAt_of hMK hSO (hown m')) m
    (Nat.le_refl m))

/-- **The footprint table at a site's window, as one induction with the site's** (`pool_feet_at` at the site's
pieces, within the horizon `m < b`, no worker at a stop entry before `b`: `hNS`). The pool's premises are
`pool_feet_at`'s; the site's are `site_rely_at`'s and `entry_rd`'s (the layout `hl`, the counter `0` at `a`, `hz0`,
`hroom`, the entries `E`, thread 0's phase `Q`, `hAq`, `hBq`, the apartness `hCo`, `hCr`, `hB0`, `hBc`, `hCc`, the
library `hAC` …), at `Wo`/`Ro` a worker's own footprint and reads (`WorkerOwn`, `RoW`) and thread 0's (`Wo0`, `Ro0`).
The dispatch's threads are indexed by drain, not by thread: drain `u` is thread `th u`'s, entered at `n u` with
`X u`. A worker may run two drains of one dispatch, one after the other: it reads the generation before the opening's
bump lands, is delayed, and joins once the opening's `0` has landed on the entry word; after its exit it reads the
new generation, unlike the one it last saw, and joins again while the entry word is still open. This is harmless in
the real code: the job is written before the store that opens the entry word, the second drain reads the same job and
claims only the tasks left on the shared counter, and each join is followed by one exit, so the wait's
`exited = joins` counts both. So the apartness premises are between drains of different threads (`th i ≠ th j`).
The drains are among the canonical ones (`Drains`, `hDs`, `hnD`): thread 0's and the workers' first arrivals at
`drain`'s entry after a join. At each move `m` those entered by `m` lie in a set of at most `2^48` (`drains_card`):
each maps to a join before `m`, and a worker joins at most five times, its joins before `b` falling in one stretch
from `a` over which the entry word stays open (`OpenWindow`, `hwin`: a join needs it open, `JoinsUpTo.opn`) and
counted at the horizon `m` by `pool_feet_at` (`JoinsUpTo`). So a drain is entered from `a` on (`drains_start`, with
thread 0's `ha0`). The counter has room for `2^48 + 2` batches (`hroom`).
What a thread out of `drain` writes and reads comes from the table; left are:
- `hent`: a worker's first arrival at `drain`'s entry after a join, in the window (`FirstArr`, by its own step), is a
  drain of the dispatch, with
  its data (the table holds each drain a thread runs at a move, so no premise says that a thread runs one at a
  time);
- `hmX`, `hXR`: `exited` mapped on a worker's view and among its reads (at its exit it came back from the dispatch's
  `drain`, `RetFrom`, `hent`);
- `h0o`: thread 0, out of `drain` and `Q` before `b`, within `Wo0` and what its `drain` left, reading `Ro0`;
- `hFw`, `hXsp`, `hS200`, `hOwnS`, `hcw`, `hWw`: a worker's `drain` keeps the pool's words (`F`), its loop frame's
  words, `CURRENT` and the count (`FWordByte`, `XB`: its own words, `words_in`, off its claims' stack,
  `words_not_own`, off the counter and the claims' bytes; the library's never, by `ParkFeet`).
Thread 0's premises on the pool are asked within the window and see the table below: `GenSite` up to the horizon
`M` is `once` (`genOnce_of` at moment `0`, where the entry word is closed, `PoolSetup.cw`: thread 0's opening
`[s, e)` moving the generation at most once, `hone`, and the generation moving only at thread 0's steps in
`[s, e)`, which the table gives: every footprint apart
from it, thread 0's `Wo0` out of `[s, e)` (`hW0g`), a worker's `Bo` (`PoolSetup.bog`) and `drain`'s writes (off the
pool: `hDP`), and in `[s, e)` thread 0's buffer off it (`hb0g`, in `hAq`'s form: `site0_gen`), the generation none
of the library's, the pool being a live block, `hlive`), `PoolSetup.gs` (at the start) and `entry0`,
which, with `PoolAt` kept (the move `m` included in the table), is asked only of its steps out of `Q` and of `drain`.
Those keep `PoolAt`: up to `s` along the opening's tail (`tail_keep` from `PoolSetup.cw` and `PoolSetup.tail`);
from `s` on thread 0 is in `Q` or `drain` (`h0Q`). There `entry0` is shown:
before `a - 1` the entry word is closed (`OpenWindow`), the move at
`a - 1` lands the counter's `0` (`hz0`), off the pool (`hDP`), and from `a` on such a step leaves memory (`hmem0`: the
opening's stores before `s` are buffered). In `drain` its steps are within `drain`'s writes (`Ex`), apart from the
pool (`hDP`), whose bytes are none of the library's (`hlive`, which gives the workers' `WordsOff` too). In `Q`
(`hsiteQ`, in `hAq`'s form: `site0_keep`) its step keeps `PoolAt` and the entry word where its rely held below,
which the table gives (`hBq`).
The table's pieces are named by their equations (`eDw`, `eW0`, `eRt`, `eR0`, `eEx`, `eWo`, `eRo`). Every thread is
within the table at every move with `Ex`, the counter does not fall or wrap in the window (`CtrUp`), each thread of
the dispatch runs `drain` safely up to each `M ≤ b` (`SafeRd`), and each thread in `Q` has its rely. At `b`: the
pool's invariant up to it, where each worker stands (`WPos`), its parking premises at the horizon `b` (`ParkFeet`)
and what its paths not walked leave buffered up to `b` (`OffBuf`): the next window's start. -/
theorem site_feet {r : Run (arch lib Call Spawn)} {k kD : Nat} {L : PoolLayout} {rt : Runtime} {a b : Nat}
    (hNS : NoStopBefore r L.T b)
    (hp : Placed Closure0Closure1Closure12.code k) (hlibP : LibOffProg lib) (hl201 : ¬ lib (Host.addrOf (k + 201)))
    (hl205 : ¬ lib (Host.addrOf (k + 205)))
    (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (hst0 : LabelsAlone ProverX64V3Clmul.DispKit.stopLabels) (hnw : NoWrap L.p poolBytes)
    -- `drain` and the library
    (hC0 : MemCalls rt.loose Call) (hLA : LibApart) (hlibM : ∀ pc, MemPc pc → lib pc)
    (hspM : ∀ tb g st g' st' o, Spawn tb g st g' st' o → ¬ MemPc st.pc) (hpD : Placed ParallelDrain.code kD)
    (hT0 : 0 < L.T) (hT4 : 4 * L.T < 2 ^ 64) (htn : NoWrap (addrOf topologyLabel) topoBytes)
    {job : Job} {Inv : DataMem → Prop} {J R : BitVec 64 → Prop} {eff : Claim → DataMem → DataMem}
    {W : Claim → BitVec 64 → Prop} {S : Nat} {stop : MachineState → Prop} (hst : ∀ s, stop s → AtStop s)
    -- the counter has room for `2^48 + 2` batches past the tasks
    (hroom : job.tasks + 4096 * (2 ^ 48 + 2) ≤ 2 ^ 64)
    -- the pool's pieces
    {sp0 : Nat → BitVec 64} {num : Nat → Nat} {Bo K : Nat → BitVec 64 → Prop}
    {Kb : Nat → Nat → BitVec 64 → Prop} {St : Nat → Prop}
    -- the dispatch's drains: drain `u` by thread `th u`, entered at `n u` with `X u`
    {X : Nat → MachineData} {cell : Nat → BitVec 64} {wk : Nat → Nat} {ctr : BitVec 64}
    {D : Nat → Prop} {th n : Nat → Nat} {F B : Nat → BitVec 64 → Prop}
    {Q : Nat → Nat → Prop} {Rq : Nat → Nat → DataMem → DataMem → Prop}
    -- the footprints: out of `drain`, thread 0's `Wo0`/`Ro0`, a worker's reads `RoW`; the table's and the site's
    {Wo0 Ro0 : Nat → BitVec 64 → Prop} {RoW : Nat → Nat → BitVec 64 → Prop}
    {Dw : Nat → Nat → BitVec 64 → Prop} {W0 : Nat → BitVec 64 → Prop} {Rt : Nat → Nat → BitVec 64 → Prop}
    {R0 : Nat → BitVec 64 → Prop} {Ex : Nat → Nat → Prop} {Wo Ro : Nat → Nat → BitVec 64 → Prop}
    (eDw : Dw = fun j m q ↦ ∃ u, th u = j ∧
      ((InD r D th n X AtStop b u m ∧ WrD r j (n u) (X u) W S (wk u) (B u) m q) ∨
        (KpD D n b u m ∧ WrE r j (n u) (X u) W S (wk u) (B u) m q)))
    (eW0 : W0 = fun m q ↦ Wo0 m q ∨ Dw 0 m q)
    (eRt : Rt = fun j m q ↦ (∃ u, th u = j ∧ InD r D th n X AtStop b u m ∧
      RdAt r j (n u) (X u) job (siteRd (X u) R W S (wk u)) m q) ∨ RoW j m q)
    (eR0 : R0 = fun m q ↦ (∃ u, th u = 0 ∧ InD r D th n X AtStop b u m ∧
      RdAt r 0 (n u) (X u) job (siteRd (X u) R W S (wk u)) m q) ∨ Ro0 m q)
    (eEx : Ex = fun j m ↦ ∀ u, th u = j → InD r D th n X AtStop b u m →
      FootAt r j m (WrD r j (n u) (X u) W S (wk u) (B u) m) (RdAt r j (n u) (X u) job (siteRd (X u) R W S (wk u)) m) ∧
        XOn r j (X u) job (n u) (m + 1))
    (eWo : Wo = fun j m q ↦ (j = 0 ∧ Wo0 m q) ∨ (1 ≤ j ∧ j < L.T ∧ WorkerOwn L.p (sp0 j - 376#64) (Bo j) q))
    (eRo : Ro = fun j m q ↦ (j = 0 ∧ Ro0 m q) ∨ (1 ≤ j ∧ j < L.T ∧ RoW j m q))
    (h0 : BufsOk (r.s 0))
    (hnone : ∀ j m, L.T ≤ j → ¬ IS r j m ∧ (r.s m).buf j = [])
    (hmapG : ∀ j m, 1 ≤ j → j < L.T → m ≤ b → Mapped (Vw r j m) (L.p + BitVec.ofNat 64 0) 8)
    (hmapE : ∀ j m, 1 ≤ j → j < L.T → m ≤ b → Mapped (Vw r j m) (L.p + BitVec.ofNat 64 256) 8)
    (hmapEm : ∀ m, m ≤ b → Mapped (r.s m).mem (entryAt L.p) 8)
    (hmapXm : ∀ m, m ≤ b → Mapped (r.s m).mem (exitedAt L.p) 8)
    (hT : ∀ m, Step (arch lib Call Spawn) (r.who m) (r.s m) (r.s (m + 1)) → r.who m < L.T)
    (hT32 : L.T < 2 ^ 32)
    -- the generation: thread 0's opening `[s, e)` moving it at most once, its buffer there off it
    {s e : Nat} (PS : PoolSetup r L Bo s) (hone : OpenOnceGen r L.p s e)
    (hb0g : ∀ M, (∀ m, m < M → Q 0 m → ¬ IS r 0 m →
        Rq 0 m ((r.s m).view (arch lib Call Spawn) 0) ((r.s (m + 1)).view (arch lib Call Spawn) 0)) →
      ∀ m, m < M → (∀ j' m', a ≤ m' → m' < m →
        FootAt r j' m' (WrS r (InD r D th n X AtStop b) (KpD D n b) th n X W S wk B Wo j' m')
          (RdS r (InD r D th n X AtStop b) th n X job R W S wk Ro j' m')) → s ≤ m → m < e →
        BufIn r 0 m (fun q ↦ ¬ GenByte L.p q))
    -- from `s` on thread 0 is in its phase `Q` or in its `drain`
    (h0Q : ∀ m, s ≤ m → m < b → IS r 0 m → Q 0 m ∨ ∃ u, th u = 0 ∧ InD r D th n X AtStop b u m)
    -- thread 0's steps in the window out of `Q` and of `drain` (the opening's stores before `s`) leave memory
    (hmem0 : ∀ m, a ≤ m → m < b → ¬ Q 0 m → (∀ u, th u = 0 → ¬ InD r D th n X AtStop b u m) →
      r.who m = 0 → Step (arch lib Call Spawn) 0 (r.s m) (r.s (m + 1)) → (r.s (m + 1)).mem = (r.s m).mem)
    -- the generation apart from thread 0's `Wo0` out of its opening
    (hW0g : ∀ m q, m < b → (m < s ∨ e ≤ m) → Wo0 m q → ¬ GenByte L.p q)
    (hsiteQ : ∀ M, (∀ m, m < M → Q 0 m → ¬ IS r 0 m →
        Rq 0 m ((r.s m).view (arch lib Call Spawn) 0) ((r.s (m + 1)).view (arch lib Call Spawn) 0)) →
      ∀ m, m < M → (∀ j' m', a ≤ m' → m' < m →
        FootAt r j' m' (WrS r (InD r D th n X AtStop b) (KpD D n b) th n X W S wk B Wo j' m')
          (RdS r (InD r D th n X AtStop b) th n X job R W S wk Ro j' m')) → Q 0 m → IS r 0 m →
        Keep0At r L.p L.T m)
    -- the workers at `L`
    (hPF0 : ∀ j, 1 ≤ j → j < L.T →
      ParkFeet Call k r L rt j (num j) 0 (sp0 j) (PoolWf (· < b) L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0))
    (hPS0 : ∀ j, 1 ≤ j → j < L.T → ¬ St j →
      ¬ (Walked0 k r L.p (sp0 j - 376#64) (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel))
        (BitVec.ofNat 64 (3 * num j)) j ∧ XAtL r L j 0) → ParkStart0 k r L rt j (num j) (sp0 j))
    (mapF : ∀ j m, 1 ≤ j → j < L.T → m ≤ b → Mapped (Vw r j m) (wframe (sp0 j - 376#64)) 80)
    (refused : ∀ j, 1 ≤ j → j < L.T → RefusedOff k r j (OffFs L.p (sp0 j - 376#64) (Bo j)) b)
    (hb0e : ∀ j, 1 ≤ j → j < L.T → BufIn r j 0 fun q ↦ ¬ OffFs L.p (sp0 j - 376#64) (Bo j) q)
    (hpk : ∀ j, 1 ≤ j → j < L.T → ∀ n₀ t₀, n₀ ≤ b → (r.s n₀).thr j = some t₀ →
      ParkAt k (sp0 j - 376#64) L.p (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel))
        (BitVec.ofNat 64 (3 * num j)) t₀.st (Vw r j n₀) →
      t₀.mode = .run ∧ t₀.tb = (L.tls j).1)
    (hBo : ∀ j, 1 ≤ j → j < L.T → ∀ q, ParkWr ⟨sp0 j - 376#64, L.p,
      Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel), BitVec.ofNat 64 (3 * num j), 0#64⟩ rt (L.record j) L.wp
      (L.tls j).1 L.errnoOff q → Bo j q)
    (xF : ∀ j, 1 ≤ j → j < L.T →
      ∀ q, XB (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel)) (L.record j + 16#64) q →
        ¬ InRange (wframe (sp0 j - 376#64)) 80 q ∧ ¬ WordByte L.p q)
    -- the starts
    (hSt : ∀ j, St j → 1 ≤ j ∧ j < L.T) (hthr : ∀ j, St j → ((r.s 0).thr j).isSome)
    (hS : ∀ j, St j → StartIn k r L.p (sp0 j - 376#64) (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel))
      (BitVec.ofNat 64 (3 * num j)) (L.record j) j (OffFs L.p (sp0 j - 376#64) (Bo j))
      (fun m ↦ StartRl (K j) (L.record j) (Kb j m)) b)
    (hfK : ∀ j, St j → ∀ q, InRange (wframe (sp0 j - 376#64)) 80 q → K j q)
    -- the workers' reads out of `drain`: in a start, at a walked place, on a path not walked, at the exit
    (hRs : ∀ j m, St j → m < b → IS r j m → ∀ t, (r.s m).thr j = some t →
      ∀ q, Reads lib Call t.tb (r.s m).lib t.st ((r.s m).view (arch lib Call Spawn) j) q → RoW j m q)
    (hRw : ∀ j m, 1 ≤ j → j < L.T → m < b → ∀ q, InRange (wframe (sp0 j - 376#64)) 80 q ∨
      InRange (L.p + BitVec.ofNat 64 0) 8 q ∨ InRange (L.p + BitVec.ofNat 64 256) 8 q → RoW j m q)
    (hrd : ∀ j m, 1 ≤ j → j < L.T → m < b →
      (∃ n₀, n₀ ≤ m ∧ OffFrom k r L.p (sp0 j - 376#64) (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel))
        (BitVec.ofNat 64 (3 * num j)) (L.record j + 16#64) (Bo j) j n₀ ∧ ∀ m', n₀ < m' → m' ≤ m → ¬ Back k r j m') →
      IS r j m → ∀ t, (r.s m).thr j = some t →
        ∀ q, Reads lib Call t.tb (r.s m).lib t.st ((r.s m).view (arch lib Call Spawn) j) q → RoW j m q)
    (hXR : ∀ j m, 1 ≤ j → j < L.T → m < b → ∀ q, InRange (exitedAt L.p) 8 q → RoW j m q)
    (hap0 : ∀ i m, St i → m < b → i ≠ 0 → ∀ q, StartK (K i) (L.record i) q ∨ Kb i m q → ¬ W0 m q)
    -- the layout (`PoolApart`), and thread 0's footprint and `drain`'s writes apart from what the workers keep
    {box : Nat → BitVec 64} (hPA : PoolApart L L.p (fun j ↦ sp0 j - 376#64) Bo K (fun j ↦ L.record j) box)
    (hKb : ∀ i m q, Kb i m q → InRange (box i) 24 q)
    (hDw : ∀ i j m, St i → m < b → j ≠ i → ∀ q, StartK (K i) (L.record i) q ∨ Kb i m q → ¬ Dw j m q)
    (h0S : ∀ i, 1 ≤ i → i < L.T → ∀ m q, m < b → InRange (L.stack i).1 (L.stack i).2 q → ¬ W0 m q)
    (h0A : ∀ m q, m < b → InRange (L.p + BitVec.ofNat 64 576) 8 q → ¬ W0 m q)
    (h0C : ∀ i, 1 ≤ i → i < L.T → ∀ m q, m < b → InRange (L.record i) 8 q → ¬ W0 m q)
    (h0U : ∀ i, 1 ≤ i → i < L.T → ∀ m q, m < b →
      InRange (Start.blockOf (L.tls i).1 (addrOf currentDtpoffLabel)) 8 q → ¬ W0 m q)
    (hDS : ∀ i, 1 ≤ i → i < L.T → ∀ j m q, m < b → j ≠ i → InRange (L.stack i).1 (L.stack i).2 q → ¬ Dw j m q)
    -- what the dispatch's drains may write but the counter (their buffers at entry, stacks and claims' bytes) apart
    -- from the pool
    (hDP : ∀ q, (∃ u, D u ∧ (B u q ∨ Own (X u) S q ∨ ∃ c, W c q)) → ¬ InRange L.p poolBytes q)
    (hDC : ∀ i, 1 ≤ i → i < L.T → ∀ j m q, m < b → j ≠ i → InRange (L.record i) 8 q → ¬ Dw j m q)
    (hDU : ∀ i, 1 ≤ i → i < L.T → ∀ j m q, m < b → j ≠ i →
      InRange (Start.blockOf (L.tls i).1 (addrOf currentDtpoffLabel)) 8 q → ¬ Dw j m q)
    (hlib : ∀ i m, St i → m < b → ∀ q, (StartK (K i) (L.record i) q ∨ Kb i m q) ∨ DtorsB q →
      ¬ Call.own (r.s (m + 1)).lib q)
    (hD : ∀ i m, St i → m < b → DtorsOnce r i m) (hmap : ∀ i m, St i → m < b → DtorsMapped r i (m + 1))
    -- the site: the layout, the counter (`0` from `a`, the move before it landing thread 0's store of it), the
    -- entries
    (hl : DispLay th X job J R W cell S ctr) (hctr : ctr = L.p + 128#64)
    (hz0 : ∃ a₀ e, a = a₀ + 1 ∧ IsZ ctr e ∧ (r.s a).mem = Ent.apply (r.s a₀).mem e)
    (hJs : ∀ m, a < m → m ≤ b → SomeOn r J m)
    (hDT : ∀ u, D u → th u < L.T)
    -- the dispatch's drains are among the canonical ones (`Drains`: thread 0's, drain `0`, and the workers'
    -- first arrivals at `drain`'s entry after a join), and the workers' joins before `b` fall in one stretch from
    -- `a` over which the entry word stays open
    (hDs : ∀ u, D u → Drains k r L.p (fun j ↦ sp0 j - 376#64)
      (fun j ↦ Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel)) (fun j ↦ BitVec.ofNat 64 (3 * num j)) L.T (b + 1)
      u)
    (hnD : ∀ u, D u → n u = drN L.T (n 0) u)
    (hwin : OpenWindow r L.p a b) (hab : a ≤ b)
    (sh : ∀ u, D u → Shape L.T job Inv J R eff W)
    (hrun : ∀ u, D u → SeqOffLib.Claims lib rt S L.T job (cell u) Inv J eff W (fun _ ↦ R) stop)
    (E : ∀ u, D u → SiteEntry r (th u) (n u) (X u) job Inv J R (cell u) S (wk u) L.T (F u))
    {Bl : G → BitVec 64 → Nat → Prop} {Img Th : BitVec 64 → Prop}
    (hAC : ∀ g, Call.ok g → (∀ p n, Bl g p n → ∀ i < n, ¬ Call.own g (p + BitVec.ofNat 64 i)) ∧
      ∀ q, Img q → ¬ Call.own g q)
    (hok : ∀ k, k ≤ b → Call.ok (r.s k).lib) (hTh : OwnApart Call Th)
    -- the dispatch's bytes and the pool's live blocks, image or threads' own in the window's states (a later job
    -- frees the dispatch's)
    (hlive : ∀ k q, k ≤ b → DispB D X job J R W cell S ctr q →
      (∃ a n, Bl (r.s k).lib a n ∧ InRange a n q) ∨ Img q ∨ Th q)
    (hlivP : ∀ k q, k ≤ b → InRange L.p poolBytes q → (∃ a n, Bl (r.s k).lib a n ∧ InRange a n q) ∨ Img q ∨ Th q)
    (hbuf : ∀ u, D u → BufIn r (th u) (n u) (B u)) (ha0 : a ≤ n 0)
    (hrunK : ∀ u m, KpD D n b u m → ∃ t, (r.s m).thr (th u) = some t ∧ t.mode = .run)
    (hQ : ∀ j m, Q j m → (∀ u, th u = j → ¬ InD r D th n X AtStop b u m) ∧ a ≤ m ∧ m < b)
    (hAq : ∀ j M, (∀ m, m < M → Q j m → ¬ IS r j m →
        Rq j m ((r.s m).view (arch lib Call Spawn) j) ((r.s (m + 1)).view (arch lib Call Spawn) j)) →
      ∀ m, m < M → (∀ j' m', a ≤ m' → m' < m →
        FootAt r j' m' (WrS r (InD r D th n X AtStop b) (KpD D n b) th n X W S wk B Wo j' m')
          (RdS r (InD r D th n X AtStop b) th n X job R W S wk Ro j' m')) → Q j m →
        FootAt r j m (fun q ↦ Wo j m q ∨
          ∃ u, th u = j ∧ KpD D n b u m ∧ WrE r j (n u) (X u) W S (wk u) (B u) m q) (Ro j m))
    (hBq : ∀ i m, Q i m → ¬ IS r i m →
      (r.who m ≠ i → FootAt r (r.who m) m (WrS r (InD r D th n X AtStop b) (KpD D n b) th n X W S wk B Wo (r.who m) m)
        (RdS r (InD r D th n X AtStop b) th n X job R W S wk Ro (r.who m) m)) →
      Rq i m ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i))
    (hCo : ∀ i j m, KpD D n b i m → (∀ u, th u = j → ¬ InD r D th n X AtStop b u m) → j ≠ th i →
      ∀ q, KC r (th i) (n i) (X i) job R W (cell i) S (wk i) m q → ¬ Wo j m q)
    (hCr : ∀ i j m, KpD D n b i m → (∀ u, th u = j → ¬ InD r D th n X AtStop b u m) → j ≠ th i →
      ∀ q, SW r (th i) (n i) (X i) W S (wk i) m q → ¬ Ro j m q)
    (hB0 : ∀ i j m, KpD D n b i m → KpD D n b j m → th j ≠ th i →
      ∀ q, KC r (th i) (n i) (X i) job R W (cell i) S (wk i) m q → ¬ B j q)
    (hBc : ∀ u q, B u q → ¬ InRange ctr 8 q)
    (hCc : ∀ j m, a ≤ m → m < b → (∀ u, th u = j → ¬ InD r D th n X AtStop b u m) → ∀ q, InRange ctr 8 q →
      ¬ Wo j m q)
    -- a worker's arrival at `drain`'s entry in the window is a drain of the dispatch; `exited` at its exit; thread 0
    -- out of `drain` and `Q`
    (hent : ∀ j n' t, 1 ≤ j → j < L.T → n' ≤ b → (r.s n').thr j = some t →
      AtDrain k (sp0 j - 376#64) L.p (view t.st ((r.s n').view (arch lib Call Spawn) j)) →
        FirstArr k r L.p (sp0 j - 376#64) (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel))
          (BitVec.ofNat 64 (3 * num j)) j n' →
      ∃ u, D u ∧ th u = j ∧ n u = n' ∧ X u = (view t.st ((r.s n').view (arch lib Call Spawn) j)).data)
    (hmX : ∀ j m, 1 ≤ j → j < L.T → m ≤ b → Mapped (Vw r j m) (exitedAt L.p) 8)
    (h0o : ∀ m, m < b → (∀ u, th u = 0 → ¬ InD r D th n X AtStop b u m) → ¬ Q 0 m →
      FootAt r 0 m (fun q ↦ Wo0 m q ∨
        ∃ u, th u = 0 ∧ KpD D n b u m ∧ WrE r 0 (n u) (X u) W S (wk u) (B u) m q) (Ro0 m))
    -- a worker's `drain` keeps the pool's words (`F`) and its own (`WorkerWords`): entered at RSP `sp - 8`, its
    -- claims' stack in its stack, the counter and the claims' bytes off its words
    (hFw : ∀ u, D u → 1 ≤ th u → th u < L.T → F u = WordByte L.p)
    (hXsp : ∀ u, D u → 1 ≤ th u → th u < L.T → rspOf (X u) = (sp0 (th u) - 376#64) - 8#64)
    (hS200 : S + 200 < 2 ^ 64)
    (hOwnS : ∀ u, D u → 1 ≤ th u → th u < L.T → ∀ q, Own (X u) S q →
      InRange (L.stack (th u)).1 (L.stack (th u)).2 q)
    (hcw : ∀ j, 1 ≤ j → j < L.T → ∀ q, InRange ctr 8 q → ¬ WorkerWords L j q)
    (hWw : ∀ j, 1 ≤ j → j < L.T → ∀ c q, W c q → ¬ WorkerWords L j q) :
    (∀ j m, FootAt r j m (PoolWf (· < b) L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0 j m)
      (PoolRd (· < b) L.T Rt R0 j m) ∧ Ex j m) ∧
    CtrUp r ctr a b ∧
    (∀ u M, D u → n u ≤ M → M ≤ b →
      SafeRd r (th u) (n u) (F := F u) (X u) job (SiteJ Inv J (cell u) (wk u) (X u) S) AtStop
        (siteW (X u) W S (wk u)) (siteRd (X u) R W S (wk u)) M) ∧
    (∀ i m, Q i m → ¬ IS r i m →
      Rq i m ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i)) ∧
    (∀ m ≤ b, PoolAt r L.p L.T m) ∧
    (∀ j, 1 ≤ j → j < L.T →
      WPos (lib := lib) (Call := Call) (Spawn := Spawn) k r L.p (sp0 j - 376#64)
        (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel)) (BitVec.ofNat 64 (3 * num j)) (L.record j + 16#64)
        (Bo j) j b) ∧
    (∀ j, 1 ≤ j → j < L.T →
      ParkFeet Call k r L rt j (num j) b (sp0 j) (PoolWf (· < b) L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0)) ∧
    ∀ j, 1 ≤ j → j < L.T →
      OffBuf k r L.p (sp0 j - 376#64) (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel))
        (BitVec.ofNat 64 (3 * num j)) (L.record j + 16#64) j (Bo j) L.T b := by
  obtain ⟨hgs, h0P, hBog, hCW, htail⟩ := PS
  -- the generation's history before the window: none, the window starting at moment `0`
  have hpre : GenSite r L.p 0 :=
    ⟨fun _ _ _ h ↦ absurd h (Nat.not_lt_zero _), fun _ h ↦ absurd h (Nat.not_lt_zero _), hgs⟩
  -- the counter at the window's start: `0`, mapped (`ctr_window_start`)
  obtain ⟨hc0, hm0⟩ : wordOf (r.s a).mem ctr 8 ≤ job.tasks ∧ Mapped (r.s a).mem ctr 8 := by
    obtain ⟨a₀, e, rfl, hz, hm⟩ := hz0
    exact ctr_window_start hz hm job.tasks
  -- the pool's words and the generation are none of the library's: the pool is a live block in the window's states
  have hlP : ∀ m q, m ≤ b → InRange L.p poolBytes q → ¬ Call.own (r.s m).lib q :=
    notOwn_of hAC hok hTh (Z := fun q ↦ InRange L.p poolBytes q) hlivP
  have hlF : ∀ m q, m ≤ b → FG L.p q → ¬ Call.own (r.s m).lib q := fun m q hm h ↦ hlP m q hm (fg_pool hnw h)
  -- what a drain of the dispatch writes is off the pool's words, the generation and the array word: its stack and
  -- claims' bytes and its buffer at entry off the pool (`hDP`), the counter the pool's word at 128
  have wrDZ : ∀ u m q, D u → WrD r (th u) (n u) (X u) W S (wk u) (B u) m q →
      ¬ (FG L.p q ∨ InRange (L.p + BitVec.ofNat 64 576) 8 q) := by
    intro u m q hD h hz
    rcases h with hb | hw | ⟨_, -, -, hw, -⟩
    · exact hDP q ⟨u, hD, .inl hb⟩ (z_pool hnw hz)
    all_goals
      rcases wrAt_in (hl.geo u) hw with ho | hc | hc
      · exact hDP q ⟨u, hD, .inr (.inl ho)⟩ (z_pool hnw hz)
      · rw [hl.ctrX u, hctr] at hc; exact ctr_not_z hnw hc hz
      · exact hDP q ⟨u, hD, .inr (.inr hc)⟩ (z_pool hnw hz)
  have hDwF : ∀ u m q, D u → WrD r (th u) (n u) (X u) W S (wk u) (B u) m q → ¬ FG L.p q :=
    fun u m q hD h hF ↦ wrDZ u m q hD h (.inl hF)
  have hDA : ∀ j m q, m < b → InRange (L.p + BitVec.ofNat 64 576) 8 q → ¬ Dw j m q := by
    intro j m q _ hq hd
    subst eDw
    obtain ⟨u, rfl, ⟨hi, hw⟩ | ⟨hk, hw⟩⟩ := hd
    · exact wrDZ u m q hi.1 hw (.inr hq)
    · exact wrDZ u m q hk.1 (Or.imp_right Or.inr hw) (.inr hq)
  -- thread 0's step in the window out of `Q` and `drain` changes the entry word only to a closed one: before `a - 1`
  -- it is closed (`OpenWindow`), at `a - 1` the move lands the counter's `0`, off the entry word, and from `a` on it
  -- leaves memory (`hmem0`)
  have hent0 : ∀ m, m < b → ¬ Q 0 m → (∀ u, th u = 0 → ¬ InD r D th n X AtStop b u m) →
      r.who m = 0 → Step (arch lib Call Spawn) 0 (r.s m) (r.s (m + 1)) → Entry0At r L.p m := by
    intro m hmb hq hd hw hst he
    by_cases ham : a ≤ m
    · exact (he (by rw [hmem0 m ham (by omega) hq hd hw hst])).elim
    by_cases hm1 : m + 1 < a
    · obtain ⟨o, hao, hw⟩ := hwin
      exact Classical.byContradiction fun hcl ↦ absurd (hw (m + 1) (by omega) hcl).1 (by omega)
    obtain ⟨a₀, e, rfl, hz, hm⟩ := hz0
    obtain rfl : m = a₀ := by omega
    refine (he ?_).elim
    show wordOf _ (L.p + 256#64) 8 = wordOf _ (L.p + 256#64) 8
    rw [hm]
    exact wordOf_tr fun i hi ↦ apply_get _ _ _ fun x hx hxq ↦ by
      have hc := (hz.bytes x hx).1
      rw [hctr, hxq] at hc
      exact ctr_not_z hnw hc (.inl (.inl (.inl (in_lt hi (by decide)))))
  -- the table's pieces, by their equations
  have dwD : ∀ u j m q, th u = j → InD r D th n X AtStop b u m → WrD r j (n u) (X u) W S (wk u) (B u) m q →
      Dw j m q := by
    subst eDw; exact fun u _ _ _ hu h1 h2 ↦ ⟨u, hu, .inl ⟨h1, h2⟩⟩
  have dwE : ∀ u j m q, th u = j → KpD D n b u m → WrE r j (n u) (X u) W S (wk u) (B u) m q → Dw j m q := by
    subst eDw; exact fun u _ _ _ hu h1 h2 ↦ ⟨u, hu, .inr ⟨h1, h2⟩⟩
  have rtD : ∀ u m q, InD r D th n X AtStop b u m →
      RdAt r (th u) (n u) (X u) job (siteRd (X u) R W S (wk u)) m q → Rt (th u) m q := by
    subst eRt; exact fun u _ _ h1 h2 ↦ .inl ⟨u, rfl, h1, h2⟩
  have r0D : ∀ u m q, th u = 0 → InD r D th n X AtStop b u m →
      RdAt r 0 (n u) (X u) job (siteRd (X u) R W S (wk u)) m q → R0 m q := by
    subst eR0; exact fun u _ _ h0 h1 h2 ↦ .inl ⟨u, h0, h1, h2⟩
  have exE : ∀ j m, Ex j m → ∀ u, th u = j → InD r D th n X AtStop b u m →
      FootAt r j m (WrD r j (n u) (X u) W S (wk u) (B u) m) (RdAt r j (n u) (X u) job (siteRd (X u) R W S (wk u)) m) ∧
        XOn r j (X u) job (n u) (m + 1) := by
    subst eEx; exact fun _ _ h ↦ h
  have exI : ∀ j m, (∀ u, th u = j → InD r D th n X AtStop b u m →
      FootAt r j m (WrD r j (n u) (X u) W S (wk u) (B u) m) (RdAt r j (n u) (X u) job (siteRd (X u) R W S (wk u)) m) ∧
        XOn r j (X u) job (n u) (m + 1)) → Ex j m := by
    subst eEx; exact fun _ _ h ↦ h
  -- what the dispatch's drains write is within the table
  have hdw : ∀ j m q, m < b → Dw j m q → PoolWf (· < b) L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0 j m q := by
    intro j m q _ h
    have hjT : j < L.T := by
      subst eDw
      obtain ⟨u, rfl, h | h⟩ := h
      exacts [hDT u h.1.1, hDT u h.1.1]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact .inr (.inl ⟨rfl, by subst eW0; exact .inr h⟩)
    · exact .inr (.inr ⟨hj, hjT, .inr (.inr (.inr (.inr h)))⟩)
  -- the site's footprint out of `drain` (`Wo`, `Ro`) within the table
  have hwo : ∀ j m q, Wo j m q → PoolWf (· < b) L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0 j m q := by
    subst eWo
    rintro j m q (⟨rfl, h⟩ | ⟨h1, h2, h⟩)
    · exact .inr (.inl ⟨rfl, by subst eW0; exact .inl h⟩)
    · refine .inr (.inr ⟨h1, h2, ?_⟩)
      rcases h with h | h | h | h
      exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h)), .inr (.inr (.inr (.inl h)))]
  have hro : ∀ j m q, Ro j m q → PoolRd (· < b) L.T Rt R0 j m q := by
    subst eRo
    rintro j m q (⟨rfl, h⟩ | ⟨h1, h2, h⟩)
    · exact .inr (.inl ⟨rfl, by subst eR0; exact .inr h⟩)
    · exact .inr (.inr ⟨h1, h2, by subst eRt; exact .inr h⟩)
  have hrt : ∀ u j m q, th u = j → InD r D th n X AtStop b u m →
      RdAt r j (n u) (X u) job (siteRd (X u) R W S (wk u)) m q → PoolRd (· < b) L.T Rt R0 j m q := by
    intro u j m q hu hin h
    subst hu
    rcases Nat.eq_zero_or_pos (th u) with h0 | hj
    · rw [h0] at h ⊢
      exact .inr (.inl ⟨rfl, r0D u m q h0 hin h⟩)
    · exact .inr (.inr ⟨hj, hDT u hin.1, rtD u m q hin h⟩)
  -- the table's footprint and `Ex` at a move of the window give the site's
  have hcv : ∀ j m, m < b →
      FootAt r j m (PoolWf (· < b) L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0 j m) (PoolRd (· < b) L.T Rt R0 j m) ∧
        Ex j m →
      FootAt r j m (WrS r (InD r D th n X AtStop b) (KpD D n b) th n X W S wk B Wo j m)
        (RdS r (InD r D th n X AtStop b) th n X job R W S wk Ro j m) := by
    intro j m hmb ⟨hf, hx⟩
    by_cases hin : ∃ u, th u = j ∧ InD r D th n X AtStop b u m
    · obtain ⟨u, hu, hin⟩ := hin
      exact (exE j m hx u hu hin).1.mono (fun q h ↦ .inl ⟨u, hu, hin, h⟩) fun q h ↦ .inl ⟨u, hu, hin, h⟩
    have hno : ∀ u, th u = j → ¬ InD r D th n X AtStop b u m := fun u hu h ↦ hin ⟨u, hu, h⟩
    -- what the dispatch's drains write, out of any of them: what their buffers may still hold
    have hdE : ∀ q, Dw j m q → ∃ u, th u = j ∧ KpD D n b u m ∧ WrE r j (n u) (X u) W S (wk u) (B u) m q := by
      intro q h
      subst eDw
      obtain ⟨u, hu, ⟨hi, -⟩ | ⟨hk, hw⟩⟩ := h
      · exact absurd hi (hno u hu)
      · exact ⟨u, hu, hk, hw⟩
    have hrE : ∀ q, (∃ u, th u = j ∧ InD r D th n X AtStop b u m ∧
        RdAt r j (n u) (X u) job (siteRd (X u) R W S (wk u)) m q) → False := fun q ⟨u, hu, hi, _⟩ ↦ hno u hu hi
    subst eW0 eRt eR0 eWo eRo
    refine hf.mono (fun q h ↦ .inr ⟨hno, ?_⟩) fun q h ↦ .inr ⟨hno, ?_⟩
    · rcases h with hM | ⟨rfl, hw | hd⟩ | ⟨h1, h2, hw⟩
      · exact absurd hmb hM
      · exact .inl (.inl ⟨rfl, hw⟩)
      · exact .inr (hdE q hd)
      · rcases workerFoot_cases hw with ho | hd
        · exact .inl (.inr ⟨h1, h2, ho⟩)
        · exact .inr (hdE q hd)
    · rcases h with hM | ⟨rfl, hi | ho⟩ | ⟨h1, h2, hi | ho⟩
      · exact absurd hmb hM
      · exact (hrE q hi).elim
      · exact .inl ⟨rfl, ho⟩
      · exact (hrE q hi).elim
      · exact .inr ⟨h1, h2, ho⟩
  -- the words a worker's `drain` keeps: off what `drain` writes, and the library's never
  have hKd : ∀ u, D u → 1 ≤ th u → th u < L.T → ∀ q, FWordByte (sp0 (th u) - 376#64) q ∨
        XB (Start.blockOf (L.tls (th u)).1 (addrOf currentDtpoffLabel)) (L.record (th u) + 16#64) q →
      ¬ InRange (frame (X u)) 88 q ∧ ¬ InRange ctr 8 q ∧ ¬ Own (X u) S q ∧ ∀ c, ¬ W c q := fun u hD hj hjT q hq ↦
    have hno := words_not_own (hPF0 (th u) hj hjT).hY (hXsp u hD hj hjT) hS200 (hOwnS u hD hj hjT) hq
    have hw := words_in (hPF0 (th u) hj hjT) hq
    ⟨fun hf ↦ hno (own_fr (hl.geo u) hf), fun hc ↦ hcw (th u) hj hjT q hc hw, hno,
      fun c hc ↦ hWw (th u) hj hjT c q hc hw⟩
  have hKl : ∀ j, 1 ≤ j → j < L.T → ∀ k q, FWordByte (sp0 j - 376#64) q ∨
        XB (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel)) (L.record j + 16#64) q →
      ¬ Call.own (r.s k).lib q := fun j hj hjT k q hq ↦ by
    have P := hPF0 j hj hjT
    rcases words_in P hq with h | h | h
    · exact P.hOA _ q ⟨j, hjT, .inl h⟩
    · exact P.hOA _ q ⟨j, hjT, .inr (.inl h)⟩
    · exact P.hcown k q h
  -- the site's pieces: none of the dispatch's bytes the library's
  have hroom' : job.tasks + 4096 ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) _) hroom
  have hlo : ∀ k q, k ≤ b → DispB D X job J R W cell S ctr q → ¬ Call.own (r.s k).lib q := fun k q hk h ↦ by
    rcases hlive k q hk h with h | h | h
    · exact ownOff_of hAC (hok k hk) (.inl h)
    · exact ownOff_of hAC (hok k hk) (.inr h)
    · exact hTh _ q h
  have hLg : ∀ u, D u → ∀ k, k ≤ b → siteLg Call (X u) job J R (cell u) S (r.s k).lib := fun u hD k hk q hq ↦
    hlo k q hk (hq.elim .inl fun h ↦ h.elim (fun h ↦ .inr (.inr (.inr ⟨u, hD, h⟩)))
      fun h ↦ .inr (.inr (.inl (hl.ctrX u ▸ h))))
  have hlb : ∀ i m, KpD D n b i m → r.who m ≠ th i → ∀ q, KC r (th i) (n i) (X i) job R W (cell i) S (wk i) m q →
      ¬ Call.own (r.s (m + 1)).lib q := fun i m hi _ q hq ↦
    hlo (m + 1) q hi.2.2 (hq.elim (fun h ↦ .inr (.inr (.inr ⟨i, hi.1, h⟩)))
      fun ⟨_, _, _, _, _, _, _, _, h⟩ ↦ .inr (.inl ⟨_, h⟩))
  have hlc : ∀ m q, m < b → InRange ctr 8 q → ¬ Call.own (r.s (m + 1)).lib q := fun m q hm h ↦
    hlP (m + 1) q hm (ctr_pool hnw (hctr ▸ h))
  have hInKp : ∀ u m, InD r D th n X AtStop b u m → KpD D n b u m := fun _ _ h ↦ ⟨h.1, h.2.1, h.2.2.1⟩
  -- a drain entered before `b` is among the canonical ones up to `b`
  have hDsb : ∀ u, D u → n u < b → Drains k r L.p (fun j ↦ sp0 j - 376#64)
      (fun j ↦ Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel)) (fun j ↦ BitVec.ofNat 64 (3 * num j)) L.T b u :=
    fun u hD hub ↦ by
      have h := drains_le (n0 := n 0) (m := b - 1) (hDs u hD) (by rw [← hnD u hD]; omega)
      rwa [show b - 1 + 1 = b by omega] at h
  -- a drain is entered from `a` on: a worker's after its join, where the entry word is open (`drains_start`)
  have hKp : ∀ m, JoinsUpTo r L.p L.T m → ∀ u m', m' ≤ m → KpD D n b u m' → a ≤ n u ∧ n u ≤ m' ∧ m' < b :=
    fun m hFJ u m' hm' h ↦ ⟨by
      rw [hnD u h.1]
      exact drains_start (n0 := n 0) hFJ hwin ha0 (hDsb u h.1 (by have := h.2; omega))
        (by rw [← hnD u h.1]; have := h.2.1; omega), h.2⟩
  -- the drains entered by `m` lie in the canonical set up to `m + 1`, of at most `2^48` where the workers' joins
  -- below `m` are counted (`JoinsUpTo`)
  let Um : Nat → Finset Nat := fun m ↦ drainsSet k r L.p (fun j ↦ sp0 j - 376#64)
    (fun j ↦ Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel)) (fun j ↦ BitVec.ofNat 64 (3 * num j)) L.T (m + 1)
  have hUm : ∀ u m, D u → n u ≤ m → u ∈ Um m := fun u m hD h ↦
    drains_mem (drains_le (n0 := n 0) (hDs u hD) (by rw [← hnD u hD]; exact h))
  have hroomU : ∀ m, m ≤ b → JoinsUpTo r L.p L.T m → job.tasks + 4096 * ((Um m).card + 2) ≤ 2 ^ 64 :=
    fun m hmb hFJ ↦ by
      have hc : (Um m).card ≤ 2 ^ 48 := drains_card (k := k) (sp := fun j ↦ sp0 j - 376#64)
        (cura := fun j ↦ Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel))
        (q56 := fun j ↦ BitVec.ofNat 64 (3 * num j)) (b := m + 1) hT32 fun j hj hjT ↦
        joins_window_le hFJ (B := m + 1 - 1) (by omega) (by omega) hwin hj hjT
      exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4096 (Nat.add_le_add_right hc 2)) _) hroom
  -- the `lock xadd`s of a thread in a drain, from `Ex`
  have hxo : ∀ j m, Ex j m → ∀ u, th u = j → InD r D th n X AtStop b u m → XOn r j (X u) job (n u) (m + 1) :=
    fun j m hx u hu hin ↦ (exE j m hx u hu hin).2
  -- drain `i`'s rely at a move, from the table's footprints below it and the mover's
  have hRl : ∀ i m, (∀ j m', m' < m →
        FootAt r j m' (PoolWf (· < b) L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0 j m')
          (PoolRd (· < b) L.T Rt R0 j m') ∧ Ex j m') → JoinsUpTo r L.p L.T m → KpD D n b i m → ¬ IS r (th i) m →
      (r.who m ≠ th i → FootAt r (r.who m) m
        (PoolWf (· < b) L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0 (r.who m) m)
        (PoolRd (· < b) L.T Rt R0 (r.who m) m) ∧ Ex (r.who m) m) →
      Lift.Keeps (KC r (th i) (n i) (X i) job R W (cell i) S (wk i) m)
        ((r.s m).view (arch lib Call Spawn) (th i)) ((r.s (m + 1)).view (arch lib Call Spawn) (th i)) ∧
      NoRd r (th i) (n i) (X i) W S (wk i) m ∧
      RelyRest (X i) J S ((r.s m).view (arch lib Call Spawn) (th i))
        ((r.s (m + 1)).view (arch lib Call Spawn) (th i)) :=
    fun i m hg hFJ hi hn hf ↦
    site_rely_at (U := Um m) hl hc0 hm0 (hroomU m hi.2.2.le hFJ) hJs (fun u _ h ↦ hbuf u h.1) hInKp hrunK hCo
      hCr hB0 hBc hCc hlb hlc h0 (hKp m hFJ) (fun u m' hm' h ↦ hUm u m h.1 (by have := h.2.1; omega))
      (fun j m' _ h2 ↦ ⟨hcv j m' (by have := hi.2.2; omega) (hg j m' h2), hxo j m' (hg j m' h2).2⟩)
      hi hn fun hw ↦ ⟨hcv _ m hi.2.2 (hf hw), hxo _ m (hf hw).2⟩
  -- a drain up to `M ≤ b`, its rely from the table's footprints below `M`
  have hsafe : ∀ M, M ≤ b → (∀ j m, m < M →
        FootAt r j m (PoolWf (· < b) L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0 j m)
          (PoolRd (· < b) L.T Rt R0 j m) ∧ Ex j m) → (∀ m, m < M → JoinsUpTo r L.p L.T m) → ∀ u, D u → n u ≤ M →
      SafeRd r (th u) (n u) (F := F u) (X u) job (SiteJ Inv J (cell u) (wk u) (X u) S) AtStop
        (siteW (X u) W S (wk u)) (siteRd (X u) R W S (wk u)) M := fun M hMb hg hFJ u hD hnM ↦
    have hR := fun m (h1 : n u ≤ m) (h2 : m < M) (hIS : ¬ IS r (th u) m) ↦
      hRl u m (fun j' m' h ↦ hg j' m' (by omega)) (hFJ m h2) ⟨hD, h1, by omega⟩ hIS fun _ ↦ hg _ m h2
    entry_rd hC0 hLA hlibM hspM hpD hlibP hT0 hT4 hroom' htn hst DrainWalk.noMem_atStop hsys hsp (sh u hD) (hrun u hD)
      (E u hD) hnM (fun k hk ↦ hLg u hD k (hk.trans hMb))
      (fun m h1 h2 hIS ↦ ⟨(hR m h1 h2 hIS).1, (hR m h1 h2 hIS).2.1⟩)
      (fun m h1 h2 hIS ↦ (hR m h1 h2 hIS).2.2)
  -- a drain running at `m`, with its rely at its moves before `M > m`, is within `drain`'s footprint
  have hAd : ∀ u M, (∀ m, m < M → InD r D th n X AtStop b u m → ¬ IS r (th u) m →
        Lift.Keeps (KC r (th u) (n u) (X u) job R W (cell u) S (wk u) m)
          ((r.s m).view (arch lib Call Spawn) (th u)) ((r.s (m + 1)).view (arch lib Call Spawn) (th u)) ∧
        NoRd r (th u) (n u) (X u) W S (wk u) m ∧
        RelyRest (X u) J S ((r.s m).view (arch lib Call Spawn) (th u))
          ((r.s (m + 1)).view (arch lib Call Spawn) (th u))) →
      ∀ m, m < M → InD r D th n X AtStop b u m →
        FootAt r (th u) m (WrD r (th u) (n u) (X u) W S (wk u) (B u) m)
          (RdAt r (th u) (n u) (X u) job (siteRd (X u) R W S (wk u)) m) ∧ XOn r (th u) (X u) job (n u) (m + 1) := by
    intro u M hk m hm hj
    obtain ⟨hD, hnm, hmb, hne⟩ := hj
    have hin : ∀ m', n u ≤ m' → m' < m + 1 → InD r D th n X AtStop b u m' := fun m' h1 h2 ↦
      ⟨hD, h1, by omega, fun n' h1' h2' ↦ hne n' h1' (by omega)⟩
    refine rd_foot (fun _ _ hw hq ↦ wrAt_ctr hl hw hq)
      (entry_rd hC0 hLA hlibM hspM hpD hlibP hT0 hT4 hroom' htn hst DrainWalk.noMem_atStop hsys hsp (sh u hD)
        (hrun u hD) (E u hD) (by omega) (fun k hk ↦ hLg u hD k (by omega))
        (fun m' h1 h2 hIS ↦ ⟨(hk m' (by omega) (hin m' h1 h2) hIS).1, (hk m' (by omega) (hin m' h1 h2) hIS).2.1⟩)
        (fun m' h1 h2 hIS ↦ (hk m' (by omega) (hin m' h1 h2) hIS).2.2)) hne (hbuf u hD) hnm
  -- thread 0's step in `Q` (its rely from the table below, `hBq`) and in its `drain` (within `Ex`)
  have hk0Q : ∀ m, FeetBelow r (· < b) L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0 Rt R0 Ex (m + 1) → Q 0 m →
      IS r 0 m → Keep0At r L.p L.T m := fun m hg hq hIS ↦ by
    have hmb := (hQ 0 m hq).2.2
    exact hsiteQ (m + 1) (fun m' hm' hq' hn ↦ hBq 0 m' hq' hn fun _ ↦
        hcv _ m' (hQ 0 m' hq').2.2 (hg _ m' hm')) m (Nat.lt_succ_self m)
      (fun j' m' _ h2 ↦ hcv j' m' (by omega) (hg j' m' (by omega))) hq hIS
  have hk0D : ∀ m u, FeetBelow r (· < b) L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0 Rt R0 Ex (m + 1) → th u = 0 →
      InD r D th n X AtStop b u m → IS r 0 m → Keep0At r L.p L.T m := fun m u hg hu hin hIS ↦
    keep0_foot hIS (exE 0 m (hg 0 m (Nat.lt_succ_self m)).2 u hu hin).1
      (fun q h hw ↦ hDwF u m q hin.1 (by rw [hu]; exact h) (.inl hw)) fun q h ↦ hlF (m + 1) q hin.2.2.1 (.inl h)
  -- what the dispatch's drains write is off the generation
  have dwG : ∀ j m q, Dw j m q → ¬ GenByte L.p q := by
    subst eDw
    rintro j m q ⟨u, rfl, ⟨hi, hw⟩ | ⟨hk, hw⟩⟩ hq
    · exact hDwF u m q hi.1 hw (.inr hq)
    · exact hDwF u m q hk.1 (Or.imp_right Or.inr hw) (.inr hq)
  -- the generation moves only at thread 0's steps in its opening: every other move is within a footprint off it
  -- (`gen_still`): thread 0's flush in the opening by `hb0g`, the others' by the table
  have hmvM : ∀ M, FeetBelow r (· < b) L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0 Rt R0 Ex M → M ≤ b →
      ∀ m, 0 ≤ m → m < M → GenMoves r L.p m → IS r 0 m ∧ s ≤ m ∧ m < e := by
    intro M hg hM m _ hmM hmv
    have hlg : ∀ q, GenByte L.p q → ¬ Call.own (r.s (m + 1)).lib q := fun q h ↦ hlF (m + 1) q (by omega) (.inr h)
    -- a mover other than thread 0 in its opening is within the table, off the generation
    have htab : ¬ (r.who m = 0 ∧ s ≤ m ∧ m < e) → ¬ GenMoves r L.p m := fun hn ↦
      gen_still (hg (r.who m) m hmM).1 (fun q hw hq ↦ by
        rcases hw with hM' | ⟨h0, hw⟩ | ⟨h1, h2, hw⟩
        · exact hM' (by omega)
        · subst eW0
          rcases hw with hw | hw
          · refine hW0g m q (by omega) ?_ hw hq
            exact (Nat.lt_or_ge m s).imp_right fun h ↦ Nat.le_of_not_lt fun h' ↦ hn ⟨h0, h, h'⟩
          · exact dwG 0 m q hw hq
        · rcases hw with hf | hb | he | hx | hd
          · exact gen_not_wframeL (hPF0 _ h1 h2).hY hq hf
          · exact hBog _ q h1 h2 hb hq
          · exact gen_not_word hq (.inl he)
          · exact gen_not_word hq (.inr hx)
          · exact dwG _ m q hd hq) hlg
    by_cases hop : r.who m = 0 ∧ s ≤ m ∧ m < e
    · by_cases hIS : IS r 0 m
      · exact ⟨hIS, hop.2⟩
      -- thread 0's flush or idle move in its opening: its buffer is off the generation
      have hb : BufIn r 0 m (fun q ↦ ¬ GenByte L.p q) :=
        hb0g (m + 1) (fun m' hm' hq' hn ↦ hBq 0 m' hq' hn fun _ ↦
            hcv _ m' (hQ 0 m' hq').2.2 (hg _ m' (by omega))) m (Nat.lt_succ_self m)
          (fun j' m' _ h2 ↦ hcv j' m' (by omega) (hg j' m' (by omega))) hop.2.1 hop.2.2
      have hf : FootAt r (r.who m) m (fun q ↦ ¬ GenByte L.p q) (fun _ ↦ True) := by
        rw [hop.1]; exact ⟨fun h ↦ absurd h hIS, fun h ↦ absurd h hIS, hb⟩
      exact (gen_still hf (fun _ h ↦ h) hlg hmv).elim
    · exact (htab hop hmv).elim
  -- `GenSite` at each horizon: `entry0` by thread 0's phase
  have hgen : ∀ M, FeetBelow r (· < b) L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0 Rt R0 Ex M → M ≤ b →
      GenSite r L.p M := fun M hg hM ↦
    { once := genOnce_of hpre hCW.2.2.1 (hmvM M hg hM) hone
      entry0 := fun s hs hw hst ↦ by
        have hg' : FeetBelow r (· < b) L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0 Rt R0 Ex (s + 1) :=
          fun j m' h ↦ hg j m' (by omega)
        by_cases hq : Q 0 s
        · exact (hk0Q s hg' hq ⟨hw, hst⟩).2
        by_cases hd : ∃ u, th u = 0 ∧ InD r D th n X AtStop b u s
        · obtain ⟨u, hu, hin⟩ := hd
          exact (hk0D s u hg' hu hin ⟨hw, hst⟩).2
        · exact hent0 s (by omega) hq (fun u hu h ↦ hd ⟨u, hu, h⟩) hw hst
      start := hgs }
  -- `drain`'s clauses for a worker at each horizon `M ≤ b`: its arrivals up to `M` are drains of the dispatch
  have hDrL : ∀ M, FeetBelow r (· < b) L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0 Rt R0 Ex M → M ≤ b →
      (∀ m, m < M → JoinsUpTo r L.p L.T m) → ∀ j, 1 ≤ j → j < L.T →
      DrainHyp k r L.p (sp0 j - 376#64) (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel))
        (BitVec.ofNat 64 (3 * num j)) (L.record j + 16#64) L.T j M := by
    intro M hg hM hFJ j hj hjT
    have hsf := fun M' (hM' : M' ≤ M) ↦ hsafe M' (by omega) (fun j' m' h ↦ hg j' m' (by omega))
      fun m hm ↦ hFJ m (by omega)
    -- `drain` keeps the loop frame's words and `CURRENT` and the count at each of its steps below `M`
    have hkeep : ∀ n' t, (r.s n').thr j = some t →
        AtDrain k (sp0 j - 376#64) L.p (view t.st ((r.s n').view (arch lib Call Spawn) j)) →
        FirstArr k r L.p (sp0 j - 376#64) (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel))
          (BitVec.ofNat 64 (3 * num j)) j n' →
        ∀ m, n' ≤ m → m < M →
        (∀ n'', n' ≤ n'' → n'' ≤ m →
          ¬ Ended r j (view t.st ((r.s n').view (arch lib Call Spawn) j)).data AtStop n'') → IS r j m →
        Lift.Keeps (fun q ↦ FWordByte (sp0 j - 376#64) q ∨
            XB (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel)) (L.record j + 16#64) q)
          ((r.s m).view (arch lib Call Spawn) j) ((r.s (m + 1)).view (arch lib Call Spawn) j) := by
      intro n' t ht hat har m h1 h2 hne hIS
      obtain ⟨u, hD, rfl, rfl, hX⟩ := hent j n' t hj hjT (by omega) ht hat har
      rw [← hX] at hne
      exact keep_of_safeRd (hsf (m + 1) (by omega) u hD (by omega)) h1 hne hIS
        (fun q hq ↦ have hk := hKd u hD hj hjT q hq
          not_wrAt_of hk.1 (by rw [hl.ctrX u]; exact hk.2.1) (fun _ _ h ↦ h.elim (hk.2.2.2 _) hk.2.2.1) m)
        (hKl (th u) hj hjT (m + 1))
    refine ⟨fun n' t ht _ hat har _ _ M' h1 h2 _ _ _ ↦ ?_, fun n' t ht _ hat har _ _ m h1 h2 hne hIS q hq ↦
      hkeep n' t ht hat har m h1 h2 hne hIS q (.inl hq), fun n' t ht _ hat har _ _ m h1 h2 hne hIS q hq ↦
      hkeep n' t ht hat har m h1 h2 hne hIS q (.inr hq)⟩
    obtain ⟨u, hD, rfl, rfl, hX⟩ := hent j n' t hj hjT (by omega) ht hat har
    rw [← hX]
    have h := hsf M' h2 u hD h1
    rw [hFw u hD hj hjT] at h
    exact ⟨_, safe_of_foot r (th u) (n u) (foot_of_rd r (th u) (n u) h)⟩
  -- the table, one induction with the site's
  obtain ⟨hF, hFJb, hPb⟩ := pool_feet_at (r := r) (k := k) (L := L) (rt := rt) (Hz := (· < b)) (sp0 := sp0)
    (num := num)
    (Bo := Bo)
    (K := K) (Kb := Kb) (Dw := Dw) (W0 := W0) (St := St) (Ro := Rt) (R0 := R0) (Ex := Ex) (box := box)
    (In' := fun j m ↦ (∃ u, th u = j ∧ InD r D th n X AtStop b u m) ∨ Q j m)
    (Rl' := fun i m d d' ↦ (∀ u, th u = i → InD r D th n X AtStop b u m →
      Lift.Keeps (KC r i (n u) (X u) job R W (cell u) S (wk u) m) d d' ∧ NoRd r i (n u) (X u) W S (wk u) m ∧
        RelyRest (X u) J S d d') ∧ (Q i m → Rq i m d d'))
    (hHz := fun m (hm : m < b) x hx ↦ hNS x (by omega)) (hHd := fun _ h ↦ Nat.lt_of_succ_lt h)
    (hHzN := fun _ h ↦ h) (hp := hp) (hlibP := hlibP)
    (hl201 := hl201) (hl205 := hl205) (hsys := hsys) (hsp := hsp) (hst0 := hst0) (hnw := hnw) (h0 := h0)
    (hnone := hnone) (hmapG := hmapG) (hmapE := hmapE) (hmapEm := hmapEm) (hmapXm := hmapXm) (hT := hT)
    (hT32 := hT32) (hgen := fun M hg (hM : M < b) ↦ hgen M hg hM.le) (h0P := h0P) (hPF0 := hPF0) (hPS0 := hPS0)
    (hlw := fun _ _ _ m q hm h ↦ hlF m q hm (.inl h))
    (hsite := fun m hg (hmb : m < b) hpool hwk hw hs ↦ by
      by_cases hq : Q 0 m
      · exact (hk0Q m hg hq ⟨hw, hs⟩).1 (hpool m (Nat.le_refl m))
      by_cases hd : ∃ u, th u = 0 ∧ InD r D th n X AtStop b u m
      · obtain ⟨u, hu, hin⟩ := hd
        exact (hk0D m u hg hu hin ⟨hw, hs⟩).1 (hpool m (Nat.le_refl m))
      -- up to `s` the opening's tail; from `s` on thread 0 is in `Q` or `drain`
      rcases Nat.lt_or_ge m s with hms | hms
      · exact tail_keep hsys hsp hp hl201 hnw hmapEm hT (fun m q hm h ↦ hlF m q hm (.inl h)) hCW htail (Nat.zero_le m)
          hms hmb hpool hwk ⟨hw, hs⟩
      · exact ((h0Q m hms hmb ⟨hw, hs⟩).elim hq fun h ↦ hd h).elim)
    (mapF := mapF) (refused := refused) (hb0e := hb0e) (hpk := hpk) (hBo := hBo) (xF := xF)
    (hSt := hSt) (hthr := hthr) (hS := hS) (hfK := hfK)
    (hRs := fun j m hs hm hIS t ht q h ↦ by subst eRt; exact .inr (hRs j m hs hm hIS t ht q h))
    (hRw := fun j m hj hjT hm q h ↦ by subst eRt; exact .inr (hRw j m hj hjT hm q h))
    (hrd := fun j m hj hjT hm hoff hIS t ht q h ↦ by subst eRt; exact .inr (hrd j m hj hjT hm hoff hIS t ht q h))
    (hap0 := hap0) (hPA := hPA) (hKb := hKb) (hDw := hDw) (h0S := h0S) (h0A := h0A) (h0C := h0C) (h0U := h0U)
    (hDS := hDS) (hDA := hDA) (hDC := hDC) (hDU := hDU) (hlib := hlib) (hD := hD) (hmap := hmap)
    (hDr := fun M hg (hM : M < b) hFJ ↦ hDrL M hg hM.le hFJ)
    (hdr := fun j m hj hjT (hmb : m < b) ⟨n', t₀, hnm, ht₀, hat, har, hne⟩ ↦ by
      obtain ⟨u, hD, hu, rfl, hX⟩ := hent j n' t₀ hj hjT (by omega) ht₀ hat har
      rw [← hX] at hne
      exact .inl ⟨u, hu, hD, hnm, hmb, fun n'' h1 h2 ↦ by rw [hu]; exact hne n'' h1 h2⟩)
    (hret := fun j m hj hjT (hmb : m < b) hg ⟨t, ht, hr, hw, n', e, t₀, hne, hem, ht₀, hat, har, hnE, hstill⟩ ↦ by
      obtain ⟨u, hD, rfl, rfl, hX⟩ := hent j n' t₀ hj hjT (by omega) ht₀ hat har
      rw [← hX] at hnE
      -- its buffer at `e` names only what `drain` left: at its entry `B u`, after a move in `drain` by `wrE_after`
      have hb : BufIn r (th u) e (WrE r (th u) (n u) (X u) W S (wk u) (B u) e) := by
        rcases Nat.eq_or_lt_of_le hne with h | h
        · rw [← h]; exact (hbuf u hD).mono fun _ h ↦ .inl h
        · have hin : InD r D th n X AtStop b u (e - 1) :=
            ⟨hD, by omega, by omega, fun n' g1 g2 ↦ hnE n' g1 (by omega)⟩
          have hb := wrE_after (exE (th u) (e - 1) (hg (th u) (e - 1) (by omega)).2 u rfl hin).1
            (fun q hq ↦ by rw [hl.ctrX u]; exact hBc u q hq) (fun q hw hq ↦ wrAt_ctr hl hw hq) (by omega)
          rwa [show e - 1 + 1 = e by omega] at hb
      exact (ret_foot hsys hsp hp hl205 hnw (Wo := fun _ _ q ↦ InRange (exitedAt L.p) 8 q) hD hne hem hmb hb hstill
        ht hr hw (hmX (th u) m hj hjT hmb.le) fun _ h ↦ h).mono
        (fun q h ↦ h.elim .inl fun h ↦ .inr (dwE u _ m q rfl h.1 h.2)) fun q h ↦ by
          subst eRt; exact .inr (hXR (th u) m hj hjT hmb q h))
    (h0F := fun m (hmb : m < b) _ hn ↦
      (h0o m hmb (fun u hu h ↦ hn (.inl ⟨u, hu, h⟩)) fun h ↦ hn (.inr h)).mono
        (fun q h ↦ by
          subst eW0
          rcases h with h | ⟨u, hu, hk, hw⟩
          · exact .inl h
          · exact .inr (dwE u 0 m q hu hk hw))
        fun q h ↦ by subst eR0; exact .inr h)
    (hEo := fun j m hn ↦ exI j m fun u hu h ↦ (hn (.inl ⟨u, hu, h⟩)).elim)
    (hA := fun j M hrely m hmM hg hin ↦ by
      -- each drain of thread `j` running at `m` is within `drain`'s footprint, from its rely below `M`
      have hAj : ∀ u, th u = j → InD r D th n X AtStop b u m →
          FootAt r j m (WrD r j (n u) (X u) W S (wk u) (B u) m)
            (RdAt r j (n u) (X u) job (siteRd (X u) R W S (wk u)) m) ∧ XOn r j (X u) job (n u) (m + 1) := by
        intro u hu hu'
        subst hu
        exact hAd u M (fun m' h1 h2 h3 ↦ (hrely m' h1 (.inl ⟨u, rfl, h2⟩) h3).1 u rfl h2) m hmM hu'
      rcases hin with ⟨u, hu, hin⟩ | hq
      · have h := hAj u hu hin
        exact ⟨h.1.mono (fun q hw ↦ hdw j m q hin.2.2.1 (dwD u j m q hu hin hw)) fun q hr ↦ hrt u j m q hu hin hr,
          exI j m hAj⟩
      · obtain ⟨hnq, -, hmb⟩ := hQ j m hq
        have h := hAq j M (fun m' h1 h2 h3 ↦ (hrely m' h1 (.inr h2) h3).2 h2) m hmM
          (fun j' m' _ h2 ↦ hcv j' m' (by omega) (hg j' m' h2)) hq
        exact ⟨h.mono (fun q hw ↦ hw.elim (hwo j m q) fun ⟨u, hu, hk, hw⟩ ↦
            hdw j m q hmb (dwE u j m q hu hk hw))
          (hro j m), exI j m fun u hu h ↦ absurd h (hnq u hu)⟩)
    (hB := fun i m hg hFJ hin hn hmv ↦
      ⟨fun u hu hIn ↦ by
        subst hu
        exact hRl u m hg (hFJ hIn.2.2.1) (hInKp u m hIn) hn hmv, fun hq ↦
        hBq i m hq hn fun hw ↦ hcv _ m (hQ i m hq).2.2 (hmv hw)⟩)
  -- the pool's invariant, each worker's place and parking premises at `b`, one move past the horizon
  have hgb : FeetBelow r (· < b) L.T L.p (fun j ↦ sp0 j - 376#64) Bo Dw W0 Rt R0 Ex b := fun j m _ ↦ hF j m
  refine ⟨hF, ?_, fun u M hD h1 h2 ↦ hsafe M h2 (fun j' m _ ↦ hF j' m) (fun m hm ↦ hFJb m (by omega)) u hD h1,
    fun i m hq hn ↦ hBq i m hq hn fun hw ↦ hcv _ m (hQ i m hq).2.2 (hF _ m),
    hPb b (fun _ h ↦ h) hNS (hgen b hgb le_rfl) (hDrL b hgb le_rfl fun m hm ↦ hFJb m hm)⟩
  -- the drains entered before `b`: in the set up to `b`, the joins below `b - 1` counted
  have hFb : JoinsUpTo r L.p L.T (b - 1) := by
    rcases Nat.eq_zero_or_pos b with h | h
    · rw [h]; exact joinsUpTo_zero
    · exact hFJb (b - 1) (by omega)
  exact (ctrUp_feet (U := Um (b - 1)) hl hc0 hm0 (hroomU (b - 1) (by omega) hFb) (In := InD r D th n X AtStop b)
    (n := n) (fun u m hm h ↦ ⟨hUm u (b - 1) h.1 (by have := h.2.1; omega), h.2.1⟩) (fun m _ h2 ↦ hcv _ m h2 (hF _ m))
    (fun m q h1 h2 hq hw ↦ wrS_ctr hl hBc hCc h1 h2 hq hw)
    (fun m u _ _ hu hin ↦ by rw [hu]; exact hxo _ m (hF _ m).2 u hu hin) hlc).1

/-- **`site_feet`'s `hCo`, `hCr` and `hCc` from the layout**, at its `Wo`/`Ro`: thread 0's by `site0_apart`'s
premises (what it writes lies in `Z`, what it reads in `Zr`), a worker's own footprint (`WorkerOwn`) apart from every
other thread's `KR` of the dispatch, from the claims' bytes and from the counter (`hOK`, `hOW`, `hOc`), and its reads
out of `drain` (`RoW`) apart from the claims' bytes and the other threads' stacks (`hRW`, `hRO`). -/
theorem site_apart {X : Nat → MachineData} {job : Job} {R : BitVec 64 → Prop} {W : Claim → BitVec 64 → Prop}
    {cell : Nat → BitVec 64} {S : Nat} {ctr : BitVec 64} {wk : Nat → Nat} {r : Run (arch lib Call Spawn)}
    {D : Nat → Prop} {n : Nat → Nat} {b T : Nat} {p : BitVec 64} {sp : Nat → BitVec 64}
    {Bo : Nat → BitVec 64 → Prop} {Wo0 Ro0 : Nat → BitVec 64 → Prop} {RoW : Nat → Nat → BitVec 64 → Prop}
    {Z Zr : BitVec 64 → Prop} (hWZ : ∀ m q, Wo0 m q → Z q) (hRZ : ∀ m q, Ro0 m q → Zr q)
    (hZK : ∀ i q, D i → i ≠ 0 → Z q → ¬ KR (X i) job R (cell i) S q) (hZW : ∀ c q, Z q → ¬ W c q)
    (hZc : ∀ q, Z q → ¬ InRange ctr 8 q) (hZrW : ∀ c q, Zr q → ¬ W c q)
    (hZrO : ∀ i q, D i → i ≠ 0 → Zr q → ¬ Own (X i) S q)
    (hOK : ∀ i j q, D i → j ≠ i → 1 ≤ j → j < T → WorkerOwn p (sp j) (Bo j) q → ¬ KR (X i) job R (cell i) S q)
    (hOW : ∀ j c q, 1 ≤ j → j < T → WorkerOwn p (sp j) (Bo j) q → ¬ W c q)
    (hOc : ∀ j q, 1 ≤ j → j < T → WorkerOwn p (sp j) (Bo j) q → ¬ InRange ctr 8 q)
    (hRW : ∀ j m c q, 1 ≤ j → j < T → RoW j m q → ¬ W c q)
    (hRO : ∀ i j m q, D i → j ≠ i → 1 ≤ j → j < T → RoW j m q → ¬ Own (X i) S q) :
    let Wo := fun j m q ↦ (j = 0 ∧ Wo0 m q) ∨ (1 ≤ j ∧ j < T ∧ WorkerOwn p (sp j) (Bo j) q)
    let Ro := fun j m q ↦ (j = 0 ∧ Ro0 m q) ∨ (1 ≤ j ∧ j < T ∧ RoW j m q)
    (∀ i j m, KpD D n b i m → j ≠ i → ∀ q, KC r i (n i) (X i) job R W (cell i) S (wk i) m q → ¬ Wo j m q) ∧
    (∀ i j m, KpD D n b i m → j ≠ i → ∀ q, SW r i (n i) (X i) W S (wk i) m q → ¬ Ro j m q) ∧
    (∀ j m q, InRange ctr 8 q → ¬ Wo j m q) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro i j m hi hji q hK (⟨rfl, hw⟩ | ⟨h1, h2, hw⟩)
    · exact kc_apart (P := Z) (fun q hq ↦ hZK i q hi.1 (Ne.symm hji) hq) hZW q hK (hWZ m q hw)
    · exact kc_apart (P := WorkerOwn p (sp j) (Bo j)) (fun q hq ↦ hOK i j q hi.1 hji h1 h2 hq)
        (fun c q hq ↦ hOW j c q h1 h2 hq) q hK hw
  · rintro i j m hi hji q ⟨_, _, _, _, -, -, -, -, hs⟩ (⟨rfl, hro⟩ | ⟨h1, h2, hro⟩)
    · exact hs.elim (hZrW _ q (hRZ m q hro)) (hZrO i q hi.1 (Ne.symm hji) (hRZ m q hro))
    · exact hs.elim (hRW j m _ q h1 h2 hro) (hRO i j m q hi.1 hji h1 h2 hro)
  · rintro j m q hq (⟨rfl, hw⟩ | ⟨h1, h2, hw⟩)
    · exact hZc q (hWZ m q hw) hq
    · exact hOc j q h1 h2 hw hq

end

end ProverAsm.Threads.Pool
