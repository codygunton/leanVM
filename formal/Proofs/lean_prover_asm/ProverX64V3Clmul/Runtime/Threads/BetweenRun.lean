import ProverX64V3Clmul.Runtime.Threads.Between
import ProverX64V3Clmul.Runtime.Threads.Pool.Self
import ProverX64V3Clmul.Runtime.Threads.Pool.Loads
import ProverX64V3Clmul.Runtime.Threads.Atom
import ProverX64V3Clmul.Runtime.Threads.Pool.NextOpen

/-!
# Between two dispatches: thread 0's sequential run is its real run

After a dispatch's end the pool's workers may still start, sleep and wake, and the library may be inside their
calls, up to the next opening. The other threads keep off thread 0's bytes (`KeepMine`, `DrainEnds`'s last clause),
and thread 0 keeps off the idle pool's. `between_jobs` lifts thread 0's whole stretch, a run of `StepMine` steps on its
view, to the real run, the rely following the blocks thread 0 holds along the run (`Held`).

- `LibIn`: the library's states a step of the stretch is proved from: they own no byte of thread 0's nor an idle
  one, are in order, and hold the blocks thread 0 holds live (`LiveHeld`, with `B` the live blocks of `LibContracts`);
- `StepMine`, `RunsMine`: the obligation of a sequential proof of the stretch: each step reads only thread 0's bytes
  (`Mine`), writes no idle byte, and at a library call holds its post of the call's own end, with the blocks held
  after it (`heldStep`);
- `lib_step`: a library call as the run takes it; `Between.rely`: another move keeps thread 0's bytes;
  `mine_step`: one step of the stretch is taken (`run_step`'s fairness, with the rely indexed by `Held`);
  `runs_mine`, `between_jobs`, `between_jobs_idle`;
- `not_stepMine_idle_read`: `StepMine` rejects a read of an idle byte (the pool loop's load of the generation).
-/

namespace ProverAsm.Threads.X64

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads

/-! ## Thread 0's stretch between two dispatches -/

section Stretch
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {B : G → BitVec 64 → Nat → Prop}

open ProverAsm.Threads.Lift (StepAt At EndIn Keeps IS QuietAt Quiet)

/-- The bytes thread 0 may not write in the stretch: the idle pool's and the statics its threads write. -/
def IdleW (L : PoolLayout) (q : BitVec 64) : Prop := IdleBytes L q ∨ L.statics q

/-- The library's state `g` owns no byte of `M`. -/
def NoOwn (Call : LibCalls G) (M : BitVec 64 → Prop) (g : G) : Prop := ∀ q, M q → ¬ Call.own g q

/-- **The blocks `H` are live in the library's state `g`**, `B` being the library's live blocks (those of
`LibContracts`, `AllocCalls`): what `free` and `realloc` ask of the block they take. -/
def LiveHeld (B : G → BitVec 64 → Nat → Prop) (H : List (BitVec 64 × Nat)) (g : G) : Prop :=
  ∀ p n, (p, n) ∈ H → B g p n

/-- **The library's states a step of the stretch holding `H` is proved from**: they own no byte of thread 0's
(`NoOwn`) and no idle byte (so a call's end takes none from it: `StepMine`'s clause that the library's bytes among
`IdleW L` stay its own), are in order (`ok`, which every `LibCallAt` contract asks) and hold `H` live (`LiveHeld`).
Each clause is one that a contract's precondition, or `StepMine` of the contract's every end, asks of the library's
state and that the sequential side cannot know by itself. -/
def LibIn (Call : LibCalls G) (B : G → BitVec 64 → Nat → Prop) (L : PoolLayout) (H : List (BitVec 64 × Nat))
    (g : G) : Prop :=
  NoOwn Call (Mine L H) g ∧ NoOwn Call (IdleW L) g ∧ Call.ok g ∧ LiveHeld B H g

variable (lib Call Spawn B) in
/-- **Thread 0's step in the stretch, holding the blocks `H`** (the OBLIGATION of each sequential proof that the
stretch lifts), to the ends `P` with the blocks held after it:

- a step within the rely "agree on `Mine L H`" (`StepAt`): proved from EVERY view that agrees with its own memory on
  thread 0's bytes, so it READS NOTHING OUTSIDE `Mine L H` but through a library call's contract; it WRITES NO BYTE
  of `IdleW L` (the idle pool's, the statics its threads write) and buffers none; a library call it makes is by the
  library's contracts, from every state of the library in `LibIn` (no byte of `Mine L H` nor an idle one its own,
  in order, `H` live);
- at a library call, its post holds of the CALL'S OWN END, with the blocks held after it (`heldStep`: an
  allocation's block joins, a freed one leaves), so the new block's bytes are as the real run has them. -/
def StepMine (tb : BitVec 64) (L : PoolLayout) (H : List (BitVec 64 × Nat)) (s : MachineState)
    (P : MachineState → List (BitVec 64 × Nat) → Prop) : Prop :=
  StepAt lib Call Spawn tb (IdleW L) (Keeps (Mine L H)) (LibIn Call B L H) s (fun s' ↦ P s' H) ∧
    (lib s.pc → ∀ g d, LibIn Call B L H g → Keeps (Mine L H) s.data.dmem d → ∀ Q : G → MachineState → Prop,
      (∀ g' st, (∀ q, IdleW L q → Call.own g q → Call.own g' q) →
        Keeps (fun q ↦ IdleW L q ∧ ¬ Call.own g q ∧ ¬ Call.own g' q) d st.data.dmem →
        P st (heldStep glibcAlloc s.pc s.data st.data H) → Q g' st) →
      Call.call tb g (view s d) Q)

variable (lib Call Spawn B) in
/-- **Thread 0's run in the stretch** from `s` holding `H` to `Q`: steps of `StepMine`, each from where the last
left it, with the blocks it left held. -/
inductive RunsMine (tb : BitVec 64) (L : PoolLayout) (Q : MachineState → List (BitVec 64 × Nat) → Prop) :
    MachineState → List (BitVec 64 × Nat) → Prop
  | done {s H} : Q s H → RunsMine tb L Q s H
  | step {s H P} : StepMine lib Call Spawn B tb L H s P → (∀ s' H', P s' H' → RunsMine tb L Q s' H') →
      RunsMine tb L Q s H

omit [Host] in
theorem keeps_trans {M : BitVec 64 → Prop} {a b c : DataMem} (h₁ : Keeps M a b) (h₂ : Keeps M b c) : Keeps M a c :=
  fun q hq ↦ (h₂ q hq).trans (h₁ q hq)

omit [Host] in
/-- `heldStep` reads the caller's registers only. -/
theorem heldStep_congr [Kraken.Labels] {A : AllocEntries} {pc : Int64} {m₁ m₂ m' : MachineData} {d : DataMem}
    {H : List (BitVec 64 × Nat)} (h : { m₁ with dmem := d } = { m₂ with dmem := d }) :
    heldStep A pc m₁ m' H = heldStep A pc m₂ m' H := by
  have hr : ∀ x, reg m₁ x = reg m₂ x := fun x ↦ by
    have := congrArg (fun m : MachineData ↦ reg m x) h
    simpa [reg] using this
  simp only [heldStep, hr]

/-- Without a step of thread 0 the held blocks stay. -/
theorem held_succ_not {r : Run (arch lib Call Spawn)} {H : List (BitVec 64 × Nat)} {n e : Nat}
    (h : ¬ IS r 0 (n + e)) : Held lib Call Spawn r H n (e + 1) = Held lib Call Spawn r H n e := by
  rw [Held]
  split
  · exact ite_eq_right fun ⟨h1, h2, _⟩ ↦ h ⟨h1, h2⟩
  · rfl

/-- A step of thread 0 at no place of the library keeps the held blocks. -/
theorem held_succ_nolib {r : Run (arch lib Call Spawn)} {H : List (BitVec 64 × Nat)} {n e : Nat}
    {t : Thr MachineState} (ht : (r.s (n + e)).thr 0 = some t) (hl : ¬ lib t.st.pc) :
    Held lib Call Spawn r H n (e + 1) = Held lib Call Spawn r H n e := by
  rw [Held]
  split
  · rename_i t₁ t₂ h₁ h₂
    rw [ht] at h₁; cases h₁
    exact ite_eq_right fun ⟨_, _, h⟩ ↦ hl h
  · rfl

/-- A library call of thread 0 moves the held blocks by `heldStep`. -/
theorem held_succ_lib {r : Run (arch lib Call Spawn)} {H : List (BitVec 64 × Nat)} {n e : Nat}
    {t t' : Thr MachineState} (ht : (r.s (n + e)).thr 0 = some t) (ht' : (r.s (n + e + 1)).thr 0 = some t')
    (hIS : IS r 0 (n + e)) (hl : lib t.st.pc) :
    Held lib Call Spawn r H n (e + 1) =
      heldStep glibcAlloc t.st.pc t.st.data t'.st.data (Held lib Call Spawn r H n e) := by
  rw [Held]
  split
  · rename_i t₁ t₂ h₁ h₂
    rw [ht] at h₁; cases h₁
    rw [ht'] at h₂; cases h₂
    exact ite_eq_left ⟨hIS.1, hIS.2, hl⟩
  · rename_i hne
    exact absurd ht' (hne t t' ht)

open Classical in
/-- **A library call of a thread standing at a step of `StepMine`, as the run takes it**: its state after it is an
end `l` of the call at which the post holds with the blocks `heldStep` leaves; its view after it is `l`'s memory
but at the bytes the library owns after it; it kept every byte of `IdleW L` that the library does not own after it,
and the entries it added name none. -/
theorem lib_step {S S' : Sys MachineState DataMem Ent G} {i : Nat} {t : Thr MachineState} {s : MachineState} {tb : BitVec 64}
    {L : PoolLayout} {H : List (BitVec 64 × Nat)} {P : MachineState → List (BitVec 64 × Nat) → Prop}
    (ht : S.thr i = some t) (htb : t.tb = tb) (hr : t.mode = .run)
    (hat : At (Keeps (Mine L H)) t (S.view (arch lib Call Spawn) i) s) (hg : LibIn Call B L H S.lib)
    (hl : lib s.pc) (hs : StepMine lib Call Spawn B tb L H s P) (hst : Step (arch lib Call Spawn) i S S') :
    ∃ l, S'.thr i = some { t with st := l } ∧ P l (heldStep glibcAlloc s.pc s.data l.data H) ∧
      (∀ q, ¬ Call.own S'.lib q → (S'.view (arch lib Call Spawn) i).get? q = l.data.dmem.get? q) ∧
      Keeps (fun q ↦ IdleW L q ∧ ¬ Call.own S'.lib q) (S.view (arch lib Call Spawn) i)
        (S'.view (arch lib Call Spawn) i) ∧
      ∀ e ∈ (S'.buf i).flatten, e ∈ (S.buf i).flatten ∨ ∀ y ∈ e.bytes, ¬ IdleW L y.1 := by
  subst htb
  obtain ⟨hv, hag⟩ := hat
  have hpc : t.st.pc = s.pc := congrArg (·.pc) hv
  have hl' : lib t.st.pc := hpc ▸ hl
  obtain ⟨hnl, -⟩ | ⟨-, hns, hsl⟩ := hs.1
  · exact absurd hl hnl
  have hns' : t.st.pc ≠ Kraken.label! "syscall" := hpc ▸ hns
  have hwk : (arch lib Call Spawn).wake t.st = none := by simp [arch, hns']
  have hwt : (arch lib Call Spawn).wait t.st = none := by simp [arch, hns']
  -- what every successor of the call from the view `d` gives
  let W : G → G → BitVec 64 → Prop := fun g g' q ↦
    Call.wr t.tb g (view t.st (S.view (arch lib Call Spawn) i)) q ∨ Call.own g q ∨ Call.own g' q
  have key : ∀ d, view t.st d = view s d → Keeps (Mine L H) s.data.dmem d → S.view (arch lib Call Spawn) i = d →
      ∀ g' x, Moves (arch lib Call Spawn) t.tb S.lib (t.st, d) g' x →
        LibEntries d x.1.data.dmem (W S.lib g') (Call.fenced t.tb S.lib (view t.st d)) x.2 ∧
        P x.1 (heldStep glibcAlloc s.pc s.data x.1.data H) ∧ (∀ q, IdleW L q → Call.own S.lib q → Call.own g' q) ∧
        Keeps (fun q ↦ IdleW L q ∧ ¬ Call.own S.lib q ∧ ¬ Call.own g' q) d x.1.data.dmem := by
    intro d hv' hR hd g' x hm
    subst hd
    have hc := hs.2 hl S.lib _ hg hR (fun g' st ↦ ∀ es, LibEntries (S.view (arch lib Call Spawn) i) st.data.dmem
        (W S.lib g') (Call.fenced t.tb S.lib (view t.st (S.view (arch lib Call Spawn) i))) es →
        LibEntries (S.view (arch lib Call Spawn) i) st.data.dmem (W S.lib g')
          (Call.fenced t.tb S.lib (view t.st (S.view (arch lib Call Spawn) i))) es ∧
        P st (heldStep glibcAlloc s.pc s.data st.data H) ∧ (∀ q, IdleW L q → Call.own S.lib q → Call.own g' q) ∧
        Keeps (fun q ↦ IdleW L q ∧ ¬ Call.own S.lib q ∧ ¬ Call.own g' q) (S.view (arch lib Call Spawn) i)
          st.data.dmem)
      fun g' st hmono hk hP es hes ↦ ⟨hes, hP, hmono, hk⟩
    rw [← hv'] at hc
    exact hm.2 (fun g' x ↦ LibEntries (S.view (arch lib Call Spawn) i) x.1.data.dmem (W S.lib g')
        (Call.fenced t.tb S.lib (view t.st (S.view (arch lib Call Spawn) i))) x.2 ∧
        P x.1 (heldStep glibcAlloc s.pc s.data x.1.data H) ∧ (∀ q, IdleW L q → Call.own S.lib q → Call.own g' q) ∧
        Keeps (fun q ↦ IdleW L q ∧ ¬ Call.own S.lib q ∧ ¬ Call.own g' q) (S.view (arch lib Call Spawn) i)
          x.1.data.dmem) (.inl ⟨hl', hc⟩)
  have hwF := (hsl S.lib _ hg hag).2.1
  -- the entries of the call that join the buffer name no byte of `IdleW L`
  have hoff : ∀ d g' (l : MachineState) (es : List Ent), view t.st d = view s d →
      LibEntries d l.data.dmem (W S.lib g') (Call.fenced t.tb S.lib (view t.st d)) es →
      (∀ q, IdleW L q → Call.own S.lib q → Call.own g' q) →
      Keeps (fun q ↦ IdleW L q ∧ ¬ Call.own S.lib q ∧ ¬ Call.own g' q) d l.data.dmem →
      S.view (arch lib Call Spawn) i = d →
      ∀ e ∈ es, (arch lib Call Spawn).now t.st g' e = false → ∀ y ∈ e.bytes, ¬ IdleW L y.1 := by
    intro d g' l es hv' hes hmono hk hd e he hn y hy hF
    subst hd
    obtain ⟨a, v, f, rfl, hw⟩ := hes.2.2 e he
    simp only [List.mem_singleton] at hy; subst hy
    have hno : ¬ Call.own g' a := fun ho ↦ by
      have : (arch lib Call Spawn).now t.st g' ⟨[(a, v)], f, f && Call.fenced t.tb S.lib
          (view t.st (S.view (arch lib Call Spawn) i))⟩ = true :=
        decide_eq_true ⟨hl', by simp, fun x hx ↦ by simp only [List.mem_singleton] at hx; subst hx; exact ho⟩
      rw [hn] at this; cases this
    rcases hw with (hw | hw | hw) | hne
    · rw [hv'] at hw; exact hwF a hw hF
    · exact hno (hmono a hF hw)
    · exact hno hw
    · exact hne (hk a ⟨hF, fun ho ↦ hno (hmono a hF ho), hno⟩).symm
  cases hst with
  | @exec _ g' l es ht' _ _ _ _ _ hm _ =>
    rw [ht] at ht'; cases ht'
    obtain ⟨hes, hP, hmono, hk⟩ := key _ hv hag rfl _ _ hm
    have hnd : ((es.flatMap Ent.bytes).map Prod.fst).Nodup := by rw [List.map_flatMap]; exact hes.2.1
    -- the view after the call, byte by byte: the end's memory, or at a byte the library owns after it what the
    -- view held before
    have hpt : ∀ q, ((S.set i { t with st := l } ((arch lib Call Spawn).view S.mem
          ((arch lib Call Spawn).landed t.st g' es))
        (if ((arch lib Call Spawn).held t.st g' es).isEmpty then S.buf i
          else S.buf i ++ [(arch lib Call Spawn).held t.st g' es]) g').view (arch lib Call Spawn) i).get? q =
          l.data.dmem.get? q ∨
        (((S.set i { t with st := l } ((arch lib Call Spawn).view S.mem
          ((arch lib Call Spawn).landed t.st g' es))
        (if ((arch lib Call Spawn).held t.st g' es).isEmpty then S.buf i
          else S.buf i ++ [(arch lib Call Spawn).held t.st g' es]) g').view (arch lib Call Spawn) i).get? q =
          (S.view (arch lib Call Spawn) i).get? q ∧ Call.own g' q) := by
      intro q
      simp only [Sys.view, Sys.set, ite_true]
      unfold Arch.view Arch.landed Arch.held
      rw [Lift.flatten_push]
      rcases Lift.split_get _ hes.1 hnd q with h | ⟨h, hq⟩
      · exact .inl h
      · refine .inr ⟨h, ?_⟩
        simp only [List.mem_map, List.mem_flatMap, List.mem_filter] at hq
        obtain ⟨y, ⟨e, ⟨-, hn⟩, hy⟩, rfl⟩ := hq
        exact (of_decide_eq_true hn).2.2 y hy
    refine ⟨l, by simp [Sys.set], hP, fun q hq ↦ (hpt q).resolve_right fun h ↦ hq h.2, fun q hF ↦ ?_,
      fun e he ↦ ?_⟩
    · rcases hpt q with h | h
      · rw [h]; exact hk q ⟨hF.1, fun ho ↦ hF.2 (hmono q hF.1 ho), hF.2⟩
      · exact h.1
    · simp only [Sys.set, ite_true] at he
      rw [Lift.flatten_push, List.mem_append] at he
      rcases he with he | he
      · exact .inl he
      · obtain ⟨he, hn⟩ := List.mem_filter.mp he
        exact .inr (hoff _ _ _ _ hv hes hmono hk rfl e he (by simpa using hn))
  | @execD _ g' l es m ht' _ _ _ hb _ hm hvw =>
    rw [ht] at ht'; cases ht'
    have hmem : S.view (arch lib Call Spawn) i = S.mem := by simp [Sys.view, Arch.view, hb]
    obtain ⟨hes, hP, hmono, hk⟩ := key _ (hmem ▸ hv) (hmem ▸ hag) hmem _ _ hm
    have hE : (S.set i { t with st := l } m [] g').view (arch lib Call Spawn) i = l.data.dmem := by
      simp only [Sys.view, Sys.set, ite_true, List.flatten_nil]
      rw [← hvw, ← hes.1]
      rfl
    refine ⟨l, by simp [Sys.set], hP, fun q _ ↦ by rw [hE], fun q hF ↦ ?_, fun e he ↦ by simp [Sys.set] at he⟩
    rw [hE, hmem]
    exact hk q ⟨hF.1, fun ho ↦ hF.2 (hmono q hF.1 ho), hF.2⟩
  | sleep ht' _ _ hw =>
    rw [ht] at ht'; cases ht'; rw [hwt] at hw; cases hw
  | wake _ ht' _ _ hk =>
    rw [ht] at ht'; cases ht'; rw [hwk] at hk; cases hk
  | spurious ht' hm =>
    rw [ht] at ht'; cases ht'; rw [hr] at hm; cases hm
  | resume ht' hm =>
    rw [ht] at ht'; cases ht'; rw [hr] at hm; cases hm
  | spawn _ ht' _ hb _ hsp' =>
    rw [ht] at ht'; cases ht'
    have hmem : S.view (arch lib Call Spawn) i = S.mem := by simp [Sys.view, Arch.view, hb]
    rw [hmem] at hv hag
    exact ((hsl _ _ hg hag).1 _ _ _ (hv ▸ hsp'.1)).elim

variable (lib Call Spawn B) in
/-- **The stretch's premises** for the run `r` whose dispatch ended at the moment `n` with thread 0 holding the
blocks `H`, the pool at `L`:

- `fair`: the run is fair (`Run.Fair`, the model's two assumptions);
- `bufs`: at its start each buffer group gives one value per byte (so with empty buffers), which makes thread 0's own
  flushes leave its view (`Pool.self_keeps`);
- `keep`: up to the next opening, and while no thread has stood at a stop (`EndStop`, `PanicStop`: `DrainEnds`' stop
  set), the other threads keep off
  thread 0's bytes (`KeepMine`): `DrainEnds`'s last clause
  for this dispatch; after the pool's SETUP, which is no dispatch but after which workers start late too, the
  setup's theorem in the thread model owes the same clause, with `H` its post's list, the spawn's blocks left out
  (they are handed to `pthread_create`, which `heldStep` does not drop) — an OBLIGATION of that theorem;
- `closed`: while thread 0 writes no idle byte, the pool does not open (only thread 0's store to `Pool::entry`
  opens it: the pool's invariant, `PoolAt`);
- `own`: every state of the library in the stretch is in `LibIn` for the blocks thread 0 holds then: it owns no byte
  of thread 0's and no idle byte (it owns no byte of a live block or of the image, `AllocCalls`, nor of a thread's
  own, `OwnApart`; the idle bytes are the workers' own, live blocks, and the image's statics),
  it is in order (`ok` at the run's start, kept by each call, `LibCalls.ok_keep`), and the held blocks are live in it
  (`LiveHeld` with `AllocCalls`' live blocks `B`: `malloc` makes its block live, `free` needs it live and removes it,
  and no other thread frees thread 0's blocks). -/
structure Between (r : Run (arch lib Call Spawn)) (L : PoolLayout) (H : List (BitVec 64 × Nat)) (n : Nat) : Prop where
  fair : r.Fair
  bufs : Pool.BufsOk (r.s 0)
  keep : ∀ k, n ≤ k → (∀ j, n ≤ j → j ≤ k → ¬ Opens L (r.s j)) → (∀ j, n ≤ j → j < k → NoStop (fun st ↦ EndStop lib st ∨ PanicStop lib st) (r.s j)) →
    KeepMine lib Call Spawn L H r n k
  closed : ∀ k, n ≤ k → Quiet r 0 (IdleW L) n k → ¬ Opens L (r.s k)
  own : ∀ k, n ≤ k → LibIn Call B L (Held lib Call Spawn r H n (k - n)) (r.s k).lib

variable {r : Run (arch lib Call Spawn)} {L : PoolLayout} {H₀ : List (BitVec 64 × Nat)} {n : Nat}

/-- **The rely in the stretch**: a move that is not thread 0's step keeps thread 0's bytes on its view, while thread
0 has written no idle byte since `n` and no thread has stood at a stop. -/
theorem Between.rely (hB : Between lib Call Spawn B r L H₀ n) {k : Nat} (hk : n ≤ k) (hq : Quiet r 0 (IdleW L) n k)
    (hns : ∀ j, n ≤ j → j < k → NoStop (fun st ↦ EndStop lib st ∨ PanicStop lib st) (r.s j)) (hn : ¬ IS r 0 k) {t : Thr MachineState} (ht : (r.s k).thr 0 = some t) (hr : t.mode = .run) :
    Keeps (Mine L (Held lib Call Spawn r H₀ n (k - n))) ((r.s k).view (arch lib Call Spawn) 0)
      ((r.s (k + 1)).view (arch lib Call Spawn) 0) := by
  have hno : ∀ j, n ≤ j → j ≤ k → ¬ Opens L (r.s j) := fun j h1 h2 ↦ hB.closed j h1 (hq.mono h2)
  obtain ⟨hbuf, hstep⟩ := hB.keep k hk hno hns
  have hH : Held lib Call Spawn r H₀ n (k + 1 - n) = Held lib Call Spawn r H₀ n (k - n) := by
    rw [show k + 1 - n = (k - n) + 1 by omega]
    exact held_succ_not (by rw [show n + (k - n) = k by omega]; exact hn)
  have hown := hB.own (k + 1) (by omega)
  rw [hH] at hown
  exact Pool.keep_other ht hr hn (fun hw hs q hq ↦ (hstep hw hs).1 q hq (hown.1 q hq)) (fun _ ↦ hown.1)
    (fun hw e he y hy ↦ hbuf _ hw e he y hy) fun _ hfl ↦ Pool.self_keeps hB.bufs hfl

/-- **One step of thread 0's stretch is taken in the run, or a thread stands at a stop first**: standing at `n'` at a
step of `StepMine` holding what the run says it holds, no thread at a stop since `n`, thread 0 takes it at some `m`,
writing no idle byte, and stands after it at an end of the step with the blocks the run says it holds then, its view
agreeing with that end on thread 0's bytes, no thread at a stop up to `m`; or at some `j` from `n'` on a thread
stands at a stop, thread 0 having written no idle byte before. -/
theorem mine_step (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) (hB : Between lib Call Spawn B r L H₀ n)
    {tb : BitVec 64} {H : List (BitVec 64 × Nat)} {s : MachineState}
    {P : MachineState → List (BitVec 64 × Nat) → Prop} (hs : StepMine lib Call Spawn B tb L H s P)
    {n' : Nat} {t : Thr MachineState} (hn : n ≤ n') (hq : Quiet r 0 (IdleW L) n n')
    (hns : ∀ j, n ≤ j → j < n' → NoStop (fun st ↦ EndStop lib st ∨ PanicStop lib st) (r.s j)) (ht : (r.s n').thr 0 = some t)
    (htb : t.tb = tb) (hr : t.mode = .run) (hH : Held lib Call Spawn r H₀ n (n' - n) = H)
    (hat : At (Keeps (Mine L H)) t ((r.s n').view (arch lib Call Spawn) 0) s) :
    (∃ j, n' ≤ j ∧ Quiet r 0 (IdleW L) n j ∧ ¬ NoStop (fun st ↦ EndStop lib st ∨ PanicStop lib st) (r.s j)) ∨
    ∃ m, n' ≤ m ∧ Quiet r 0 (IdleW L) n (m + 1) ∧ (∀ j, n ≤ j → j < m + 1 → NoStop (fun st ↦ EndStop lib st ∨ PanicStop lib st) (r.s j)) ∧
      ∃ t' s', (r.s (m + 1)).thr 0 = some t' ∧ t'.tb = tb ∧
      t'.mode = .run ∧ P s' (Held lib Call Spawn r H₀ n (m + 1 - n)) ∧
      At (Keeps (Mine L (Held lib Call Spawn r H₀ n (m + 1 - n)))) t' ((r.s (m + 1)).view (arch lib Call Spawn) 0)
        s' := by
  -- a first moment at which thread 0 steps, or cannot with an empty buffer
  have hex : ∃ k, n' ≤ k ∧ (IS r 0 k ∨ (¬ Enabled (arch lib Call Spawn) 0 (r.s k) ∧ (r.s k).buf 0 = [])) := by
    by_cases hany : ∃ k, n' ≤ k ∧ IS r 0 k
    · obtain ⟨k, hk, h⟩ := hany; exact ⟨k, hk, .inl h⟩
    · have hnone : ∀ k, n' ≤ k → ¬ IS r 0 k := fun k hk h ↦ hany ⟨k, hk, h⟩
      obtain ⟨ke, hke, hbe, -⟩ := (Lift.drain_wait r hB.fair 0 _ n' (Nat.le_refl _)).resolve_left
        fun ⟨k, hk, h⟩ ↦ hnone k hk h
      obtain ⟨k, hk, hk'⟩ := hB.fair.threads 0 ke
      rcases hk' with h | h
      · exact absurd h (hnone k (by omega))
      · have hs0 := Lift.size_mono r (a := ke) (k - ke) fun j h1 _ ↦ hnone j (by omega)
        rw [show ke + (k - ke) = k by omega, hbe] at hs0
        exact ⟨k, by omega, .inr ⟨h, Lift.size_eq_zero (by simp [Lift.size] at hs0 ⊢; omega)⟩⟩
  obtain ⟨K, hK⟩ := hex
  obtain ⟨k, hk, hmin⟩ := Lift.exists_min (P := fun k ↦ n' ≤ k ∧ (IS r 0 k ∨
    (¬ Enabled (arch lib Call Spawn) 0 (r.s k) ∧ (r.s k).buf 0 = []))) K K (Nat.le_refl _) hK
  -- up to `k` thread 0 stands where it stood, holding `H`
  have stay : ∀ e, n' + e ≤ k → (∀ j, n ≤ j → j < n' + e → NoStop (fun st ↦ EndStop lib st ∨ PanicStop lib st) (r.s j)) →
      (r.s (n' + e)).thr 0 = some t ∧
      At (Keeps (Mine L H)) t ((r.s (n' + e)).view (arch lib Call Spawn) 0) s ∧ Quiet r 0 (IdleW L) n (n' + e) ∧
      Held lib Call Spawn r H₀ n (n' + e - n) = H := by
    intro e
    induction e with
    | zero => exact fun _ _ ↦ ⟨ht, hat, hq, hH⟩
    | succ e ihe =>
      intro hek hnse
      have hnse' : ∀ j, n ≤ j → j < n' + e → NoStop (fun st ↦ EndStop lib st ∨ PanicStop lib st) (r.s j) := fun j h1 h2 ↦ hnse j h1 (by omega)
      obtain ⟨htj, hatj, hqj, hHj⟩ := ihe (by omega) hnse'
      have hnot : ¬ IS r 0 (n' + e) := fun h ↦ hmin (n' + e) (by omega) ⟨by omega, .inl h⟩
      have hR := hB.rely (by omega) hqj hnse' hnot htj hr
      rw [hHj] at hR
      refine ⟨(Lift.not_step_keeps r hnot).2 t htj hr, Lift.At.move (R := Keeps (Mine L H)) (fun _ _ _ h₁ h₂ ↦ keeps_trans h₁ h₂) hatj hR,
        hqj.next fun h ↦ absurd h hnot, ?_⟩
      rw [show n' + (e + 1) - n = (n' + e - n) + 1 by omega,
        held_succ_not (by rw [show n + (n' + e - n) = n' + e by omega]; exact hnot), hHj]
  -- a first stop in `[n', k]` ends the step there
  by_cases hst : ∃ j, n' ≤ j ∧ j ≤ k ∧ ¬ NoStop (fun st ↦ EndStop lib st ∨ PanicStop lib st) (r.s j)
  · obtain ⟨j₁, hj₁⟩ := hst
    obtain ⟨j, ⟨hj1, hj2, hjs⟩, hjmin⟩ := Lift.exists_min (P := fun j ↦ n' ≤ j ∧ j ≤ k ∧ ¬ NoStop (fun st ↦ EndStop lib st ∨ PanicStop lib st) (r.s j))
      j₁ j₁ (Nat.le_refl _) hj₁
    have hnsj : ∀ j', n ≤ j' → j' < n' + (j - n') → NoStop (fun st ↦ EndStop lib st ∨ PanicStop lib st) (r.s j') := fun j' h1 h2 ↦ by
      rcases Nat.lt_or_ge j' n' with h | h
      · exact hns j' h1 h
      · exact Classical.byContradiction fun hc ↦ hjmin j' (by omega) ⟨h, by omega, hc⟩
    obtain ⟨-, -, hqj, -⟩ := stay (j - n') (by omega) hnsj
    rw [show n' + (j - n') = j by omega] at hqj
    exact .inl ⟨j, hj1, hqj, hjs⟩
  have hnsk : ∀ j, n ≤ j → j < k + 1 → NoStop (fun st ↦ EndStop lib st ∨ PanicStop lib st) (r.s j) := fun j h1 h2 ↦ by
    rcases Nat.lt_or_ge j n' with h | h
    · exact hns j h1 h
    · exact Classical.byContradiction fun hc ↦ hst ⟨j, h, by omega, hc⟩
  refine .inr ?_
  obtain ⟨htk, hatk, hqk, hHk⟩ := (show n' + (k - n') = k by omega) ▸
    stay (k - n') (by omega) fun j h1 h2 ↦ hnsk j h1 (by omega)
  have hgk : LibIn Call B L H (r.s k).lib := hHk ▸ hB.own k (by omega)
  have hen := (Lift.can_step_buf hsys hsp htk htb hr hatk hgk hs.1).1
  rcases hk.2 with hIS | ⟨hne, hbe⟩
  · have hpc : t.st.pc = s.pc := congrArg (·.pc) hatk.1
    have hdata : { t.st.data with dmem := (r.s k).view (arch lib Call Spawn) 0 } =
        { s.data with dmem := (r.s k).view (arch lib Call Spawn) 0 } := congrArg (·.data) hatk.1
    have htk' : (r.s (n + (k - n))).thr 0 = some t := by rw [show n + (k - n) = k by omega]; exact htk
    by_cases hl : lib s.pc
    · obtain ⟨l, hl1, hP, hpt, hkp, hbuf⟩ := lib_step htk htb hr hatk hgk hl hs hIS.2
      have hHeld : Held lib Call Spawn r H₀ n (k + 1 - n) = heldStep glibcAlloc s.pc s.data l.data H := by
        rw [show k + 1 - n = (k - n) + 1 by omega,
          held_succ_lib htk' (by rw [show n + (k - n) + 1 = k + 1 by omega]; exact hl1)
            (by rw [show n + (k - n) = k by omega]; exact hIS) (hpc ▸ hl), hHk, hpc]
        exact heldStep_congr hdata
      have hown := hB.own (k + 1) (by omega)
      rw [hHeld] at hown
      refine ⟨k, hk.1, hqk.next fun _ ↦ ⟨hkp, hbuf⟩, hnsk, { t with st := l }, l, hl1, htb, hr, hHeld ▸ hP, rfl,
        fun q hq ↦ ?_⟩
      rw [hHeld] at hq
      exact hpt q (hown.1 q hq)
    · have hHeld : Held lib Call Spawn r H₀ n (k + 1 - n) = H := by
        rw [show k + 1 - n = (k - n) + 1 by omega, held_succ_nolib htk' (hpc ▸ hl), hHk]
      have hown := hB.own (k + 1) (by omega)
      rw [hHeld] at hown
      obtain ⟨l, hl1, -, ⟨m₁, hm₁, hag₁, heq₁⟩, hkp, hbuf⟩ :=
        (Lift.can_step_buf hsys hsp htk htb hr hatk hgk hs.1).2 _ hIS.2 hown
      exact ⟨k, hk.1, hqk.next fun _ ↦ ⟨hkp, hbuf⟩, hnsk, _, ⟨m₁, l.pc⟩, hl1, htb, hr, hHeld ▸ hm₁,
        hHeld ▸ Lift.at_end hag₁ heq₁⟩
  · exact absurd (hen (.inl hbe)) hne

/-- **Thread 0's whole stretch is taken in the run, or a thread stands at a stop first** (`mine_step`, step by
step). -/
theorem runs_mine (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) (hB : Between lib Call Spawn B r L H₀ n)
    {tb : BitVec 64} {Q : MachineState → List (BitVec 64 × Nat) → Prop} {s : MachineState}
    {H : List (BitVec 64 × Nat)} (h : RunsMine lib Call Spawn B tb L Q s H) :
    ∀ n' t, n ≤ n' → Quiet r 0 (IdleW L) n n' → (∀ j, n ≤ j → j < n' → NoStop (fun st ↦ EndStop lib st ∨ PanicStop lib st) (r.s j)) →
      (r.s n').thr 0 = some t → t.tb = tb → t.mode = .run →
      Held lib Call Spawn r H₀ n (n' - n) = H → At (Keeps (Mine L H)) t ((r.s n').view (arch lib Call Spawn) 0) s →
      ∃ k, n' ≤ k ∧ Quiet r 0 (IdleW L) n k ∧ (¬ NoStop (fun st ↦ EndStop lib st ∨ PanicStop lib st) (r.s k) ∨
        ∃ t' s', (r.s k).thr 0 = some t' ∧ t'.tb = tb ∧ t'.mode = .run ∧
        Q s' (Held lib Call Spawn r H₀ n (k - n)) ∧
        At (Keeps (Mine L (Held lib Call Spawn r H₀ n (k - n)))) t' ((r.s k).view (arch lib Call Spawn) 0) s') := by
  induction h with
  | done hQ =>
    intro n' t _ hq _ ht htb hr hH hat
    subst hH
    exact ⟨n', Nat.le_refl _, hq, .inr ⟨t, _, ht, htb, hr, hQ, hat⟩⟩
  | step hs _ ih =>
    intro n' t hn hq hns ht htb hr hH hat
    rcases mine_step hsys hsp hB hs hn hq hns ht htb hr hH hat with ⟨j, hj, hqj, hjs⟩ |
      ⟨m, hm, hqm, hnsm, t', s', ht', htb', hr', hP, hat'⟩
    · exact ⟨j, hj, hqj, .inl hjs⟩
    · obtain ⟨k, hk, rest⟩ := ih s' _ hP (m + 1) t' (by omega) hqm hnsm ht' htb' hr' rfl hat'
      exact ⟨k, by omega, rest⟩

/-- **Between two jobs: thread 0's sequential run on its view is its real run.**

The dispatch ended at the moment `n` of the run `r` with thread 0 holding the blocks `H` (the caller's list of the
job's post), and the stretch's premises hold (`Between`: fairness; up to the next opening the other threads keep
off thread 0's bytes, `DrainEnds`'s last clause; the pool opens only by thread 0's store; the library owns none of
thread 0's bytes nor an idle one, is in order, and holds thread 0's blocks live). Thread 0 stands at `n` where its sequential run
starts (`hat`: its registers and place are
`s`'s, its view agrees with `s`'s memory on its bytes), and that run, from `s` holding `H`, reaches `Q` by steps
that read only thread 0's bytes and write no idle byte (`RunsMine`, the obligation of the sequential proofs).

Then thread 0 really reaches `Q`, or a thread stands at a stop first: at some `k`, with no opening from `n` to `k`
and no idle byte written by it since `n`, a thread stands at a stop at some `j ≤ k` (`Pool.StopBefore r n (k + 1)`:
the stop set of
`DrainEnds`, a late worker's refused start included, at which `Ends`' keep window stops, and after which nothing is
said of any thread), or thread 0 stands where a state `s'` of `Q` stands, holding exactly the blocks `Held r H n (k - n)`, its REAL view
agreeing with `s'`'s memory on thread 0's bytes. Every other byte is whatever the late workers and the library left,
so the next site starts from any such state: its precondition must hold of every memory that agrees with `s'` on
`Mine`, and what it needs of the IDLE bytes (the workers' entries in place, the entry closed, the parkers' values)
comes from the pool's invariant at the same moment (`between_jobs_idle`).

The library's states are taken in `LibIn`, with the blocks thread 0 holds LIVE (`LiveHeld`). The first form took
them only as owning no byte of thread 0's: then a `free` of a held block had no `StepMine` step, since `free`'s
contract asks its block live in the library's state and a state with no live block owns no byte of thread 0's either
(found by the positive example, `Threads/Example/BetweenRun.lean`).

ONE theorem for the WHOLE stretch from the end of one dispatch to the opening of the next, with no cut inside: a
sequential statement at a cut inside the stretch is a statement of the VIEW only, never of the real memory; only the
theorem's end speaks of the real run.

OBLIGATIONS of the end theorem, not of this one: the layout `L` (its statics, its thread-local and stack sizes, the
records, the thread pointers, the `errno` offset) is fixed by a definition from the setup's real layout, never chosen
by the prover, and `L.statics` covers every static a late worker writes (`startStatics`); after the pool's setup the
premise `keep` comes from the setup's theorem (`Between.keep`). -/
theorem between_jobs (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) (hB : Between lib Call Spawn B r L H₀ n)
    {t : Thr MachineState} (ht : (r.s n).thr 0 = some t) (hr : t.mode = .run) {s : MachineState}
    (hat : At (Keeps (Mine L H₀)) t ((r.s n).view (arch lib Call Spawn) 0) s)
    {Q : MachineState → List (BitVec 64 × Nat) → Prop} (h : RunsMine lib Call Spawn B t.tb L Q s H₀) :
    ∃ k, n ≤ k ∧ (∀ j, n ≤ j → j ≤ k → ¬ Opens L (r.s j)) ∧ Quiet r 0 (IdleW L) n k ∧
      (Pool.StopBefore r n (k + 1) ∨ ∃ t' s', (r.s k).thr 0 = some t' ∧ t'.tb = t.tb ∧ t'.mode = .run ∧
        Q s' (Held lib Call Spawn r H₀ n (k - n)) ∧
        At (Keeps (Mine L (Held lib Call Spawn r H₀ n (k - n)))) t' ((r.s k).view (arch lib Call Spawn) 0) s') := by
  obtain ⟨k, hk, hqk, rest⟩ := runs_mine hsys hsp hB h n t (Nat.le_refl _) (fun _ h1 h2 ↦ absurd h2 (by omega))
    (fun _ h1 h2 ↦ absurd h2 (by omega)) ht rfl hr (by rw [Nat.sub_self]; rfl) hat
  exact ⟨k, hk, fun j h1 h2 ↦ hB.closed j h1 (hqk.mono h2), hqk,
    rest.imp_left fun hs ↦ ⟨k, hk, Nat.lt_succ_self k, hs⟩⟩

/-- **What a site after the stretch uses**: `between_jobs` (or a stop first), and at the same moment `k` what the
pool's invariant says of the idle bytes (`Idle`: the workers' entries in place, `Pool::entry` closed, the parkers' values), which holds at
every moment of the stretch before the next opening. -/
theorem between_jobs_idle (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) (hB : Between lib Call Spawn B r L H₀ n)
    {Idle : Sys MachineState DataMem Ent G → Prop}
    (hI : ∀ k, n ≤ k → (∀ j, n ≤ j → j ≤ k → ¬ Opens L (r.s j)) → Idle (r.s k))
    {t : Thr MachineState} (ht : (r.s n).thr 0 = some t) (hr : t.mode = .run) {s : MachineState}
    (hat : At (Keeps (Mine L H₀)) t ((r.s n).view (arch lib Call Spawn) 0) s)
    {Q : MachineState → List (BitVec 64 × Nat) → Prop} (h : RunsMine lib Call Spawn B t.tb L Q s H₀) :
    ∃ k, n ≤ k ∧ Idle (r.s k) ∧ (Pool.StopBefore r n (k + 1) ∨ ∃ t' s', (r.s k).thr 0 = some t' ∧
      t'.mode = .run ∧ Q s' (Held lib Call Spawn r H₀ n (k - n)) ∧
      At (Keeps (Mine L (Held lib Call Spawn r H₀ n (k - n)))) t' ((r.s k).view (arch lib Call Spawn) 0) s') := by
  obtain ⟨k, hk, hno, -, rest⟩ := between_jobs hsys hsp hB ht hr hat h
  exact ⟨k, hk, hI k hk hno, rest.imp_right fun ⟨t', s', ht', _, hr', hQ, hat'⟩ ↦ ⟨t', s', ht', hr', hQ, hat'⟩⟩

end Stretch

/-! ## A step that reads an idle byte is no step of the stretch -/

section Reject
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {B : G → BitVec 64 → Nat → Prop}

open ProverAsm.Threads.Lift (StepAt At EndIn Keeps)

/-- `StepMine` REJECTS a read of an idle byte: the pool loop's load of the generation (directive 63, `movq (%r14),
%r12`), the generation being an idle byte (`IdleBytes`), is no step of thread 0's stretch toward the post that it
loaded the generation `s` shows, whatever the blocks `H` thread 0 holds: a view that agrees with `s` on thread 0's
bytes may hold another generation, and the load then gives that one. -/
theorem not_stepMine_idle_read {k : Nat} (hp : Placed ProverX64V3Clmul.Pool.Closure0Closure1Closure12.code k)
    {tb : BitVec 64} {L : PoolLayout} {H : List (BitVec 64 × Nat)} {s : MachineState}
    (hpc : s.pc = Host.addrOf (k + 63)) (hnl : ¬ lib s.pc) (hb : reg s.data .r14 = L.p)
    (hnw : NoWrap L.p poolBytes) (hmap : Mapped s.data.dmem (L.p + BitVec.ofNat 64 0) 8) :
    ¬ StepMine lib Call Spawn B tb L H s fun s' _ ↦
      reg s'.data .r12 = BitVec.ofNat 64 (wordOf s.data.dmem (L.p + BitVec.ofNat 64 0) 8) := by
  intro hs
  obtain ⟨-, hsa⟩ | ⟨hl, -⟩ := hs.1
  swap
  · exact hnl hl
  have hp0 : L.p + BitVec.ofNat 64 0 = L.p := by simp
  rw [hp0] at hmap
  obtain ⟨b₁, hb₁⟩ : ∃ b, s.data.dmem.get? L.p = some b := by
    have := hmap 0 (by decide)
    rw [hp0] at this
    exact Option.isSome_iff_exists.mp this
  -- another view: the generation's first byte changed, thread 0's bytes as `s` has them
  let b₂ : UInt8 := if b₁ = 0 then 1 else 0
  have hb₂ : b₂ ≠ b₁ := by
    by_cases h : b₁ = 0
    · subst h
      show (if (0 : UInt8) = 0 then (1 : UInt8) else 0) ≠ 0
      decide
    · simp only [b₂, h, ite_false]
      exact fun e ↦ h e.symm
  let d : DataMem := s.data.dmem.insert L.p b₂
  have hd : ∀ q, q ≠ L.p → d.get? q = s.data.dmem.get? q := fun q hq ↦ by
    simp only [d, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, beq_iff_eq, Ne.symm hq,
      ite_false]
  have hdp : d.get? L.p = some b₂ := by simp [d, Std.ExtHashMap.get?_eq_getElem?]
  have hR : Keeps (Mine L H) s.data.dmem d := fun q hq ↦ by
    refine hd q fun e ↦ hq.2.2.1 ?_
    subst e
    exact .inl (by simp [InRange])
  have hmap' : Mapped d (L.p + BitVec.ofNat 64 0) 8 := fun i hi ↦ by
    show (d.get? (L.p + BitVec.ofNat 64 0 + BitVec.ofNat 64 i)).isSome = true
    rw [hp0]
    by_cases e : L.p + BitVec.ofNat 64 i = L.p
    · rw [e, hdp]; rfl
    · rw [hd _ e]; exact hmap i hi
  have hld := ProverAsm.Threads.Pool.gen63 (m := { s.data with dmem := d }) hp (by simpa [reg] using hb) hnw
    hmap'
  rw [← hpc] at hld
  obtain ⟨st, rs, ws, ⟨⟨⟨m₁, hP, -, heq⟩, -⟩, -⟩, hall⟩ := AllS.leaf _ _ _ (hsa d hR)
  obtain ⟨⟨-, -, -, h12, -⟩, -⟩ := hall _ (stepS_of_step1Acc hld)
  -- the load gave the view's generation, not `s`'s
  have hreg : reg m₁ .r12 = reg st.data .r12 := by
    have := congrArg (fun m : MachineData ↦ reg m .r12) heq
    simpa [reg] using this.symm
  have hw : wordOf d (L.p + BitVec.ofNat 64 0) 8 ≠ wordOf s.data.dmem (L.p + BitVec.ofNat 64 0) 8 := by
    rw [hp0]
    have hne : ∀ i, 0 < i → i < 8 → L.p + BitVec.ofNat 64 i ≠ L.p := fun i h0 h8 e ↦ by
      have hx : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat]; omega
      generalize BitVec.ofNat 64 i = x at e hx
      bv_omega
    simp only [wordOf, List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, BitVec.add_zero, hdp, hb₁,
      hd _ (hne 1 (by decide) (by decide)), hd _ (hne 2 (by decide) (by decide)),
      hd _ (hne 3 (by decide) (by decide)), hd _ (hne 4 (by decide) (by decide)),
      hd _ (hne 5 (by decide) (by decide)), hd _ (hne 6 (by decide) (by decide)),
      hd _ (hne 7 (by decide) (by decide))]
    have : b₂.toNat ≠ b₁.toNat := fun e ↦ hb₂ (UInt8.toNat_inj.mp e)
    simp only [Option.getD_some]
    omega
  have hbnd : ∀ d : DataMem, wordOf d (L.p + BitVec.ofNat 64 0) 8 < 2 ^ 64 := fun d ↦ by
    simp only [wordOf, List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil]
    have h := fun i ↦ (((d.get? (L.p + BitVec.ofNat 64 0 + BitVec.ofNat 64 i)).getD 0).toNat_lt)
    have := h 0; have := h 1; have := h 2; have := h 3; have := h 4; have := h 5; have := h 6; have := h 7
    omega
  have e := congrArg BitVec.toNat (hP.symm.trans (hreg.trans h12))
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hbnd _), Nat.mod_eq_of_lt (hbnd _)] at e
  exact hw e.symm

end Reject

end ProverAsm.Threads.X64
