import ProverX64V3Clmul.Runtime.Threads.Pool.SiteForm
import ProverX64V3Clmul.Runtime.Threads.BetweenRun
import ProverX64V3Clmul.Runtime.Threads.Site.StepSums
import ProverX64V3Clmul.KeccakGkr.StepSums.SiteOpen

/-!
# One window theorem for every dispatch site: its statement, and two instances (threads, step 2)

The plan owner's cut, re-cut (`drafts/live/SITE-FORM.md`): a site gives its dispatch theorem AS A FUNCTION OF THE
POOL'S STATE at its opening (`PoolAtOpen → SiteAtOpen → DispatchAt`), the function's own state at its sequential
opening (`SiteAtOpen`) and its claims; one generic theorem supplies the pool's state (`PoolAtOpen`) and derives
`site_feet`'s site-layout and phase premises (`hl`, `hctr`, `hz0`, `hwin`, `h0Q`, `hmem0`, `hW0g`, `hDP`, `hB0`, `hBc`,
`hFw` … `hWw`, `hrunK`, `hQ`, `h0o`, `hroom`, the window-start ones) from `DispatchAt.late`, `QuietOpen`/`QuietWait`
and the site's row of code. `WindowThm` is that theorem's statement, stated and not proved; `repl_window` and
`sums_window` instantiate it at two sites of different shape, with every premise that the site's landed theorems do
not give named as a premise of the instance.

Its premises, by giver:
- once for the program: `WinCode` (placed code), `WinLib` (the library, LibModel2's), `WinSetup` (POOL's layout,
  over the whole run);
- once per window: `WinStart` at the window's start `w`, given by the previous window's `WinEnd` (at the first site,
  by POOL's setup);
- once per site: its row of code `SiteRow` (`SiteRow.Ok`, one `decide`), its dispatch theorem in the site form
  (`PoolAtOpen → SiteAtOpen → DispatchAt`), its `SiteAtOpen` at its sequential opening `o`, the opening's first two
  stores from the tail's start `o₂` to `o` (`TailTo`), its claims (`SiteClaims`);
- the arrival at the opening's tail (`Arrive`): `between_jobs` (thread 0 where `o₂` stands, having written none of
  the pool's words since `w`, `IdleW`) and `IdleView` (`repl_next_opening_or`'s premise), or a stop.

Condition 3's consequence: `between_jobs`' footprint `IdleW` holds all of the pool's words, so its stretch ends at the
opening's tail and `OpenTail` (`site_feet`'s `PS.tail`, with its `exited` clause) follows from it and the tail's
three stores (`openTail_of`).

Its conclusion `WinEnd`: from thread 0's arrival at the opening's tail `s₀` up to its first arrival at `out`, each step is
atomic and off the library (`AtomicAt`, `LibOffAt`: `Atomic`'s and `LibOff`'s clauses at one move); at that arrival,
unless a thread stood at a stop, `DrainEnds`' end clause, the next window's start and `KeepMine` up to the next
opening. Thread 0's code between the sites (from `w` to `s₀`) is `between_jobs`', the other threads kept off its
bytes by the previous window's `KeepMine`; no atomicity is claimed there.

The counter's room (`site_feet`'s `hroom`) is no site premise: the proof takes it from `DispatchAt.room`
(`CounterRoom`), at most one fetch past the tasks per thread and at most `5 T + 1` drains in the window
(`drains_card`'s count).

The site form (`SiteRow`, `PoolAtOpen`, `SiteAtOpen`) and the one adapter for the landed sites (`Open.dispatchAt_of`)
are `Pool/SiteForm.lean`'s.

- `repl_window`: `replicate`'s site (`SourceReplicate`, opening 95); `sums_window`: `step_sums::<1>` in `open`
  (`OpenOpen`, opening 601), a site inside a long function with its own frame and five dispatches.
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverX64V3Clmul.Pool
open ProverAsm.Threads.Site ProverAsm.Threads.DrainWalk ProverAsm.Threads.Start
open ProverAsm.Threads.Lift (IS)

/-! ## The premises -/

section
variable [Host] (lib : Int64 → Prop) {G : Type} (Call : LibCalls G)
  (Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop)

/-- **The code's premises, once**: the workers' loop and `drain` placed, the library off the program. -/
structure WinCode (k kD : Nat) : Prop where
  hp : Placed Closure0Closure1Closure12.code k
  hpD : Placed ParallelDrain.code kD
  hlibP : LibOffProg lib
  hl201 : ¬ lib (Host.addrOf (k + 201))
  hl205 : ¬ lib (Host.addrOf (k + 205))
  hst0 : LabelsAlone ProverX64V3Clmul.DispKit.stopLabels

/-- **The library's premises, once** (LibModel2's bundle): `syscall` and a spawn at the library's places, the memory
calls' contracts, `LibApart`, the library owning no live block, no byte of the image and none of the threads' own. -/
structure WinLib (rt : Runtime) (Bl : G → BitVec 64 → Nat → Prop) (Img Th : BitVec 64 → Prop) : Prop where
  hsys : lib (Kraken.label! "syscall")
  hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc
  hC0 : MemCalls rt.loose Call
  hLA : LibApart
  hlibM : ∀ pc, MemPc pc → lib pc
  hspM : ∀ tb g st g' st' o, Spawn tb g st g' st' o → ¬ MemPc st.pc
  hAC : ∀ g, Call.ok g → (∀ p n, Bl g p n → ∀ i < n, ¬ Call.own g (p + BitVec.ofNat 64 i)) ∧
    ∀ q, Img q → ¬ Call.own g q
  hTh : OwnApart Call Th

/-- **After a worker's refused start, within the horizon `Hz`** (`RefusedOff` with its moments limited: a refused
start is an end of the process, `EndStop`, after which nothing is said, so the window's horizon holds no moment past
it): from a refusal at `n'`, at each moment `m ≥ n'` of the horizon the worker's steps keep `F` and it is not back. -/
def RefusedIn (k : Nat) (r : Run (arch lib Call Spawn)) (i : Nat) (F : BitVec 64 → Prop) (Hz : Nat → Prop) : Prop :=
  ∀ n' t', (r.s n').thr i = some t' → ProverAsm.Runtime.Spawn.StartRefused (view t'.st (Vw r i n')) → ∀ m, n' ≤ m →
    Hz m → (IS r i m → Lift.QuietAt r i F m) ∧ ¬ Back k r i m

variable {lib Call Spawn} in
/-- `RefusedIn` over the moments up to `N` is `RefusedOff` up to `N`. -/
theorem RefusedIn.off {k : Nat} {r : Run (arch lib Call Spawn)} {i : Nat} {F : BitVec 64 → Prop}
    {Hz : Nat → Prop} {N : Nat} (h : RefusedIn lib Call Spawn k r i F Hz) (hz : ∀ m, m ≤ N → Hz m) :
    RefusedOff k r i F N :=
  fun n' t' ht hr m hm hmN ↦ h n' t' ht hr m hm (hz m hmN)

/-- **A worker's start within the horizon `Hz`** (`StartIn` with its moments limited): its refused start
`RefusedIn`, and for each moment `m` of the horizon its rely up to `m` gives `StartOffTo` to `m + 1`. -/
def StartInH (k : Nat) (r : Run (arch lib Call Spawn)) (p sp cura q56 t : BitVec 64) (i : Nat) (F : BitVec 64 → Prop)
    (Rs : Nat → DataMem → DataMem → Prop) (Hz : Nat → Prop) : Prop :=
  ∃ sp0 tb wp : BitVec 64, ∃ x0 num : Nat, sp0 - 376#64 = sp ∧
    cura = Start.blockOf tb (addrOf currentDtpoffLabel) ∧ q56.toNat = 3 * num ∧ x0 + 5 < 2 ^ 63 ∧
    RefusedIn lib Call Spawn k r i F Hz ∧
    ∀ m, Hz m → (∀ k', k' ≤ m → ¬ IS r i k' → Rs k' (Vw r i k') (Vw r i (k' + 1))) →
      StartOffTo r F p i sp0 tb wp t x0 num 0 (m + 1)

/-- **POOL's layout, and what holds of the run within the window's horizon `Hz`** (`site_feet`'s setup premises
that name no site): the topology and the pool not wrapping, the thread count, the threads beyond it absent, the words
mapped, the workers' frames mapped, each worker's refused key and parking at its layout, its `Bo` off the generation,
the layout apart (`PoolApart`), the pool a live block. The facts of a moment are asked only at the moments `Hz` of the
window (`WinHz`: up to thread 0's first arrival at `out`, before any stop): past them a later job or a fatal end may
change them, and the window says nothing there (`drafts/live/WINDOW-HORIZONS.md`). `hnone` and `hT` stay over the
whole run: they follow from `ThreadsAt`, which is over every reachable state. -/
structure WinSetup (r : Run (arch lib Call Spawn)) (L : PoolLayout) (rt : Runtime) (k : Nat) (sp0 : Nat → BitVec 64)
    (num : Nat → Nat) (Bo K : Nat → BitVec 64 → Prop) (Kb : Nat → Nat → BitVec 64 → Prop) (box : Nat → BitVec 64)
    (Bl : G → BitVec 64 → Nat → Prop) (Img Th : BitVec 64 → Prop) (Hz : Nat → Prop) : Prop where
  htn : NoWrap (addrOf topologyLabel) topoBytes
  hnw : NoWrap L.p poolBytes
  hT0 : 0 < L.T
  hT4 : 4 * L.T < 2 ^ 64
  hT32 : L.T < 2 ^ 32
  hnone : ∀ j m, L.T ≤ j → ¬ IS r j m ∧ (r.s m).buf j = []
  hT : ∀ m, Step (arch lib Call Spawn) (r.who m) (r.s m) (r.s (m + 1)) → r.who m < L.T
  hok : ∀ m, Hz m → Call.ok (r.s m).lib
  hmapG : ∀ j m, 1 ≤ j → j < L.T → Hz m → Mapped (Vw r j m) (L.p + BitVec.ofNat 64 0) 8
  hmapE : ∀ j m, 1 ≤ j → j < L.T → Hz m → Mapped (Vw r j m) (L.p + BitVec.ofNat 64 256) 8
  hmapEm : ∀ m, Hz m → Mapped (r.s m).mem (entryAt L.p) 8
  hmapXm : ∀ m, Hz m → Mapped (r.s m).mem (exitedAt L.p) 8
  hmX : ∀ j m, 1 ≤ j → j < L.T → Hz m → Mapped (Vw r j m) (exitedAt L.p) 8
  mapF : ∀ j m, 1 ≤ j → j < L.T → Hz m → Mapped (Vw r j m) (wframe (sp0 j - 376#64)) 80
  refused : ∀ j, 1 ≤ j → j < L.T → RefusedIn lib Call Spawn k r j (OffFs L.p (sp0 j - 376#64) (Bo j)) Hz
  hpk : ∀ j, 1 ≤ j → j < L.T → ∀ n₀ t₀, Hz n₀ → (r.s n₀).thr j = some t₀ →
    ParkAt k (sp0 j - 376#64) L.p (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel))
      (BitVec.ofNat 64 (3 * num j)) t₀.st (Vw r j n₀) →
    t₀.mode = .run ∧ t₀.tb = (L.tls j).1
  hBo : ∀ j, 1 ≤ j → j < L.T → ∀ q, ParkWr ⟨sp0 j - 376#64, L.p,
    Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel), BitVec.ofNat 64 (3 * num j), 0#64⟩ rt (L.record j) L.wp
    (L.tls j).1 L.errnoOff q → Bo j q
  xF : ∀ j, 1 ≤ j → j < L.T →
    ∀ q, XB (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel)) (L.record j + 16#64) q →
      ¬ InRange (wframe (sp0 j - 376#64)) 80 q ∧ ¬ WordByte L.p q
  bog : ∀ j q, 1 ≤ j → j < L.T → Bo j q → ¬ GenByte L.p q
  hPA : PoolApart L L.p (fun j ↦ sp0 j - 376#64) Bo K (fun j ↦ L.record j) box
  hKb : ∀ i m q, Kb i m q → InRange (box i) 24 q
  poolLive : ∀ m q, Hz m → InRange L.p poolBytes q → (∃ a n, Bl (r.s m).lib a n ∧ InRange a n q) ∨ Img q ∨ Th q

/-- **A window's start at the moment `w`** (`site_feet`'s window-start premises, none naming a site), stated on the
run re-based at `w`: buffers well formed, the entry word closed (`gs`, `CW`), the pool's invariant, each worker's
buffer naming only its frame and `Bo`, each worker's parking premises at horizon `0` (where no footprint is asked:
`ParkFeet.up`), each worker at a walked place with its words, on the parking path, or starting (`St`). Given by the
previous window's `WinEnd`, and at the first site by POOL's setup. What a start asks of the moments after `w`
is `WinRely`'s, limited to the window's horizon. -/
structure WinStart (r : Run (arch lib Call Spawn)) (L : PoolLayout) (rt : Runtime) (k : Nat) (sp0 : Nat → BitVec 64)
    (num : Nat → Nat) (Bo K : Nat → BitVec 64 → Prop) (Kb : Nat → Nat → BitVec 64 → Prop) (St : Nat → Prop)
    (w : Nat) : Prop where
  h0 : BufsOk ((r.after w).s 0)
  gs : ¬ Closed (wordsAt ((r.after w).s 0).mem L.p).entry → (wordsAt ((r.after w).s 0).mem L.p).entry = 0
  P0 : PoolAt (r.after w) L.p L.T 0
  cw : CW (r.after w) L.p L.T 0
  hb0e : ∀ j, 1 ≤ j → j < L.T → BufIn (r.after w) j 0 fun q ↦ ¬ OffFs L.p (sp0 j - 376#64) (Bo j) q
  hPF0 : ∀ j, 1 ≤ j → j < L.T → ∀ Wf, ParkFeet Call k (r.after w) L rt j (num j) 0 (sp0 j) Wf
  hPS0 : ∀ j, 1 ≤ j → j < L.T → ¬ St j →
    ¬ (Walked0 k (r.after w) L.p (sp0 j - 376#64) (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel))
      (BitVec.ofNat 64 (3 * num j)) j ∧ XAtL (r.after w) L j 0) → ParkStart0 k (r.after w) L rt j (num j) (sp0 j)
  hSt : ∀ j, St j → 1 ≤ j ∧ j < L.T
  hthr : ∀ j, St j → (((r.after w).s 0).thr j).isSome
  hfK : ∀ j, St j → ∀ q, InRange (wframe (sp0 j - 376#64)) 80 q → K j q

/-- **What the workers still in their start ask of the window's moments** (`site_feet`'s `hS`, `hlib`, `hD`,
`hmap`), on the run re-based at `w`, each at the moments of the window's horizon `Hz` only (`WinHz`; at the
re-based moment `m`, `Hz (w + m)`): the start's statement (`StartInH`), the library owning none of its kept bytes
nor `DTORS`, `DTORS` kept by the others and mapped. A start's box bytes `Kb i n` are indexed by the run's own moment
`n` (`Kb i (w + m)`), so one `Kb` serves every window. Given by the start line (`start_safe` re-based at `w`) and
POOL's setup. -/
structure WinRely (r : Run (arch lib Call Spawn)) (L : PoolLayout) (k : Nat) (sp0 : Nat → BitVec 64)
    (num : Nat → Nat) (Bo K : Nat → BitVec 64 → Prop) (Kb : Nat → Nat → BitVec 64 → Prop) (St : Nat → Prop)
    (w : Nat) (Hz : Nat → Prop) : Prop where
  hS : ∀ j, St j → StartInH lib Call Spawn k (r.after w) L.p (sp0 j - 376#64)
    (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel)) (BitVec.ofNat 64 (3 * num j)) (L.record j) j
    (OffFs L.p (sp0 j - 376#64) (Bo j)) (fun m ↦ StartRl (K j) (L.record j) (Kb j (w + m))) fun m ↦ Hz (w + m)
  hlib : ∀ i m, St i → Hz (w + m) → ∀ q, (StartK (K i) (L.record i) q ∨ Kb i (w + m) q) ∨ DtorsB q →
    ¬ Call.own ((r.after w).s (m + 1)).lib q
  hD : ∀ i m, St i → Hz (w + m) → DtorsOnce (r.after w) i m
  hmap : ∀ i m, St i → Hz (w + m) → DtorsMapped (r.after w) i m

/-- **A site's claims** (by the jobs' checks): the job's invariant from the site's memory at the call (`JobAt`), and
at each `WORKER_ID` cell off the job's bytes, the job's `Shape` and its claims' confined run (`SeqOffLib.Claims`). -/
structure SiteClaims (rt : Runtime) (S T : Nat) (job : Job) (JobAt Inv : DataMem → Prop) (J R : BitVec 64 → Prop)
    (eff : Claim → DataMem → DataMem) (W : Claim → BitVec 64 → Prop) (stop : MachineState → Prop) : Prop where
  inv : ∀ d, JobAt d → Inv d
  run : ∀ cell, (∀ q, InRange cell 8 q → ¬ J q ∧ ¬ R q) →
    Shape T job Inv J R eff W ∧ SeqOffLib.Claims lib rt S T job cell Inv J eff W (fun _ ↦ R) stop

/-- **Thread 0 at the opening's tail at `s₀`**, or a thread at a stop since `w`: `between_jobs`' end (thread 0 where
the sequential state `o₂` at the tail's start stands, its real view agreeing with `o₂`'s memory on its bytes
`Mine L H`; none of the pool's words written by thread 0 since `w`, `IdleW`; the pool not opened) and `IdleView` of
that view for the opening `o` (`repl_next_opening_or`'s premise). -/
def Arrive (r : Run (arch lib Call Spawn)) (L : PoolLayout) (H : List (BitVec 64 × Nat)) (w s₀ : Nat) (rt : Runtime)
    (S : Nat) (tbs : Nat → BitVec 64) (slot priv : BitVec 64 → Prop) (σ σ' : RtState) (o₂ o : MachineState)
    (m : MachineData) : Prop :=
  StopBefore r w s₀ ∨ Lift.Quiet r 0 (IdleW L) w s₀ ∧ (∀ j, w ≤ j → j ≤ s₀ → ¬ Opens L (r.s j)) ∧
    ∃ t, (r.s s₀).thr 0 = some t ∧ t.mode = .run ∧
    view t.st ((r.s s₀).view (arch lib Call Spawn) 0) = view o₂ ((r.s s₀).view (arch lib Call Spawn) 0) ∧
    (∀ q, X64.Mine L H q → ((r.s s₀).view (arch lib Call Spawn) 0).get? q = o₂.data.dmem.get? q) ∧
    IdleView rt S L.T L.wp tbs slot priv L H σ σ' o m ((r.s s₀).view (arch lib Call Spawn) 0)

/-- The memory after the opening's first two stores: `0` to `Pool::counter` and to `Pool::exited`. -/
def tailMem (p : BitVec 64) (d : DataMem) : DataMem :=
  Mem.storeInt (Mem.storeInt d (p + BitVec.ofNat 64 poolCounter) 8 0) (p + BitVec.ofNat 64 poolExited) 8 0

/-- **The opening's first two stores** in the site's sequential run, from `o₂` at the tail's start (`o - 2`,
`OpeningShape`) to the opening `o`: `0` to `Pool::counter` and to `Pool::exited`, the pool `p` in the row's
register. The site's sequential proof passes both. -/
def TailTo (P : SiteRow) (kS : Nat) (p : BitVec 64) (o₂ o : MachineState) : Prop :=
  2 ≤ P.o ∧ o₂.pc = Host.addrOf (kS + (P.o - 2)) ∧ reg o₂.data P.pR = p ∧ o.pc = Host.addrOf (kS + P.o) ∧
    o.data = { o₂.data with dmem := tailMem p o₂.data.dmem }

variable {lib Call Spawn} in
/-- **`OpenTail` from the stretch and the tail's stores** (`site_feet`'s `PS.tail`, its `exited` clause
included): thread 0's steps from the window's start `w` to its arrival at the opening's tail at `s₀` write none of
the pool's words (`between_jobs`' `Quiet r 0 (IdleW L)`, `IdleW` holding the entry word and `exited`); then the
tail: `0` to the counter at `s₀`, to `exited` at `x`, to the entry word at `s - 1`, no other step of thread 0
between. -/
theorem openTail_of {r : Run (arch lib Call Spawn)} {L : PoolLayout} {w s₀ x s : Nat} {eC eX eE : Ent}
    (hws : w ≤ s₀) (hq : Lift.Quiet r 0 (IdleW L) w s₀) (hC : Store0 r s₀ eC) (hzC : IsZ (L.p + 128#64) eC)
    (hsx : s₀ < x) (hno₁ : ∀ m, s₀ < m → m < x → ¬ IS r 0 m) (hx : IS r 0 x) (hX : Store0 r x eX)
    (hzX : IsZ (exitedAt L.p) eX) (hxs : x + 1 < s) (hno₂ : ∀ m, x < m → m + 1 < s → ¬ IS r 0 m)
    (hE : Store0 r (s - 1) eE) (hzE : IsZ (entryAt L.p) eE) : OpenTail r L.p w s := by
  refine ⟨x, eX, eE, by omega, hxs, fun m hwm hmx hIS ↦ ?_, hx, hX, hzX, hno₂, hE, hzE⟩
  rcases Nat.lt_trichotomy m s₀ with h | rfl | h
  · refine .inl (quietAt_mono (hq m hwm h hIS) fun q hw ↦ ?_)
    rcases hw with hw | hw
    · exact .inl (.inr (.inl hw))
    · exact .inr (.inr (.inr hw))
  · exact .inr ⟨eC, hC, hzC⟩
  · exact absurd hIS (hno₁ m h hmx)

/-! ## The conclusion -/

/-- **`Atomic`'s clause at the move `k` of thread `i`** (`atomic_of`: all of them are `Atomic`). -/
def AtomicAt (r : Run (arch lib Call Spawn)) (i k : Nat) : Prop :=
  ∀ t, r.who k = i → Step (arch lib Call Spawn) i (r.s k) (r.s (k + 1)) → (r.s k).thr i = some t →
    ¬ OnePiece lib t.st ((r.s k).view (arch lib Call Spawn) i) →
    ∀ j ≤ k, (∀ j', j ≤ j' → j' < k → ¬ (r.who j' = i ∧ Step (arch lib Call Spawn) i (r.s j') (r.s (j' + 1)))) →
      (∀ q, Reads lib Call t.tb (r.s k).lib t.st ((r.s k).view (arch lib Call Spawn) i) q →
        ((r.s j).view (arch lib Call Spawn) i).get? q = ((r.s k).view (arch lib Call Spawn) i).get? q) ∧
      (lib t.st.pc → ∀ q, Call.wr t.tb (r.s k).lib (view t.st ((r.s k).view (arch lib Call Spawn) i)) q →
        ∀ j', j ≤ j' → j' < k → ∀ t', (r.s j').thr (r.who j') = some t' →
          Step (arch lib Call Spawn) (r.who j') (r.s j') (r.s (j' + 1)) →
          ¬ Reads lib Call t'.tb (r.s j').lib t'.st ((r.s j').view (arch lib Call Spawn) (r.who j')) q)

/-- **`LibOff`'s clause at the move `k` of thread `i`** (`libOff_of`: all of them are `LibOff`). -/
def LibOffAt (r : Run (arch lib Call Spawn)) (i k : Nat) : Prop :=
  ∀ t, r.who k = i → Step (arch lib Call Spawn) i (r.s k) (r.s (k + 1)) → (r.s k).thr i = some t →
    ¬ lib t.st.pc → stepS Host.exe (view t.st ((r.s k).view (arch lib Call Spawn) i)) fun _ rs ws ↦
      ∀ sp ∈ rs ++ ws, ∀ a ∈ addrs sp, ¬ Call.own (r.s k).lib a

theorem atomic_of {r : Run (arch lib Call Spawn)} (h : ∀ i k, AtomicAt lib Call Spawn r i k) :
    Atomic lib Call Spawn r :=
  fun i k t h1 ↦ h i k t h1

theorem libOff_of {r : Run (arch lib Call Spawn)} (h : ∀ i k, LibOffAt lib Call Spawn r i k) :
    LibOff lib Call Spawn r :=
  fun i k t h1 ↦ h i k t h1

/-- Thread 0 is not at `out` from `s₀` before `b`. -/
def NotOut (r : Run (arch lib Call Spawn)) (out : Int64) (s₀ b : Nat) : Prop :=
  ∀ m, s₀ ≤ m → m < b → ∀ t, (r.s m).thr 0 = some t → t.st.pc ≠ out

/-- **The window's horizon**: the moments `m` up to thread 0's first arrival at `out` from `s₀` (that one included)
with no thread at a stop since `w` before `m` (the first state with one included, as in `Ends`). `WinEnd` says
nothing past it, so `WinSetup` and `WinRely` ask nothing past it. -/
def WinHz (r : Run (arch lib Call Spawn)) (out : Int64) (w s₀ m : Nat) : Prop :=
  NotOut lib Call Spawn r out s₀ m ∧ ¬ StopBefore r w m

/-- **What the claims leave**: the job's bytes hold the claims' effects on the call's view, for some tiling of the
tasks. -/
def ClaimsPost (T : Nat) (job : Job) (J : BitVec 64 → Prop) (eff : Claim → DataMem → DataMem) (m : MachineData)
    (d : DataMem) : Prop :=
  ∃ cs, Tiles T 0 job.tasks cs ∧ ∀ q, J q → d.get? q = (runClaims eff cs m.dmem).get? q

/-- **What a window gives**, from its start `w` and thread 0's arrival at the opening at `s₀`: each move from `s₀` up
to thread 0's first arrival at `out` and before any stop is atomic and off the library; at that arrival `b`, unless a
thread stood at a stop since `w` up to `b` included, thread 0 is in `I` with the wait over and `Post` of its view
(`DrainEnds`' end clause), the next window starts at `b` (`WinStart`), and the other threads keep off thread 0's bytes
up to the next opening (`KeepMine`). From `w` to `s₀` thread 0 runs its code between the sites (`between_jobs`', the
others kept off its bytes by the previous window's `KeepMine`): no atomicity is claimed there.

A stop at `b` itself (a worker may reach a stop entry at that very move) is in the stop branch: `Ends` (in
`DrainEnds`) counts an end of the process at the moment thread 0 first reaches `out` as an end (its second case at
that `n`, thread 0 not at `out` before it), and a panic there is excluded as any other, by the jobs' no-panic
obligations. -/
def WinEnd (r : Run (arch lib Call Spawn)) (L : PoolLayout) (rt : Runtime) (k : Nat) (sp0 : Nat → BitVec 64)
    (num : Nat → Nat) (Bo K : Nat → BitVec 64 → Prop) (Kb : Nat → Nat → BitVec 64 → Prop)
    (H : List (BitVec 64 × Nat)) (w s₀ : Nat) (out : Int64) (I : MachineState → Prop) (Post : DataMem → Prop) :
    Prop :=
  (∀ i j, s₀ ≤ j → NotOut lib Call Spawn r out s₀ (j + 1) → ¬ StopBefore r s₀ (j + 1) →
      AtomicAt lib Call Spawn r i j ∧ LibOffAt lib Call Spawn r i j) ∧
    ∀ b, s₀ ≤ b → NotOut lib Call Spawn r out s₀ b → (∃ t, (r.s b).thr 0 = some t ∧ t.st.pc = out) →
      StopBefore r w (b + 1) ∨
        ((∃ t, (r.s b).thr 0 = some t ∧ I (view t.st ((r.s b).view (arch lib Call Spawn) 0)) ∧
            (∃ j < entryClosed, Waited L.p j ((r.s b).view (arch lib Call Spawn) 0)) ∧
            Post ((r.s b).view (arch lib Call Spawn) 0)) ∧
          (∃ St', WinStart lib Call Spawn r L rt k sp0 num Bo K Kb St' b) ∧
          ∀ k', b ≤ k' → (∀ j, b ≤ j → j ≤ k' → ¬ Opens L (r.s j)) → ¬ StopBefore r b (k' + 1) →
            KeepMine lib Call Spawn L H r b k')

/-! ## The statement -/

/-- **The window theorem** (stated, not proved; internal to the pool line). For any site whose row checks
(`SiteRow.Ok`), placed at `kS`, with its dispatch theorem in the site form (`hsite`: for any runtime state, scratch
lines and opening `o`, the pool's half `PoolAtOpen` and the function's half `SiteAtOpen` at `o` and its view `vw σ o`
give `DispatchAt`, its wait the row's, to the row's `out`), its claims (`SiteClaims`) and the function's half at its
sequential opening `o`: from a window's start `w` (`WinStart`) and thread 0's arrival at the opening at `s₀`
(`Arrive`), the window ends as `WinEnd` says, with `Post` the claims' (`ClaimsPost`). The code, the library, POOL's
layout and the workers' `WORKER_ID` cells (`tbs`, `off`, `cell`) are the program's (`WinCode`, `WinLib`,
`WinSetup`). The proof gives `hsite` the pool's half at the real opening. The facts of the run's moments
(`WinSetup`'s and `WinRely`'s) are asked only within the window's horizon (`WinHz`). -/
def WindowThm : Prop :=
  ∀ (r : Run (arch lib Call Spawn)) (L : PoolLayout) (rt : Runtime) (k kD : Nat) (sp0 : Nat → BitVec 64)
    (num : Nat → Nat) (Bo K : Nat → BitVec 64 → Prop) (Kb : Nat → Nat → BitVec 64 → Prop) (box : Nat → BitVec 64)
    (Bl : G → BitVec 64 → Nat → Prop) (Img Th : BitVec 64 → Prop) (tbs : Nat → BitVec 64) (off : Nat)
    (cell : BitVec 64),
    WinCode lib k kD → WinLib lib Call Spawn rt Bl Img Th →
  ∀ (w : Nat) (St : Nat → Prop), WinStart lib Call Spawn r L rt k sp0 num Bo K Kb St w →
  ∀ (P : SiteRow) (kS : Nat), Placed P.code kS → P.Ok = true →
  ∀ (S : Nat) (F : BitVec 64) (job : Job) (J R Z : BitVec 64 → Prop) (JobAt Inv : DataMem → Prop)
    (eff : Claim → DataMem → DataMem) (W : Claim → BitVec 64 → Prop) (vw : RtState → MachineState → MachineData)
    (slot : MachineData → BitVec 64 → Prop) (priv : BitVec 64 → Prop)
    (J₀ : RtState → MachineState → MachineState → Prop) (stop : MachineState → Prop),
    (∀ σ lines o, PoolAtOpen rt S L.T tbs off cell σ lines L.p L.wp job J Z o (vw σ o) →
      SiteAtOpen P kS rt S L.T cell L.p F job JobAt o (vw σ o) →
      DispatchAt rt S L.T tbs off job cell σ lines L.wp o (vw σ o) (slot (vw σ o)) priv (Host.addrOf (kS + P.out))
        (J₀ σ o) (Quiet.Inv ⟨L.p, vw σ o, P.pR, P.offs⟩ (kS + P.ret) P.table) stop) →
    SiteClaims lib rt S L.T job JobAt Inv J R eff W stop →
  ∀ (σ : RtState) (o₂ o : MachineState), SiteAtOpen P kS rt S L.T cell L.p F job JobAt o (vw σ o) →
    TailTo P kS L.p o₂ o →
  ∀ (H : List (BitVec 64 × Nat)) (s₀ : Nat) (σ' : RtState), w ≤ s₀ →
    WinSetup lib Call Spawn r L rt k sp0 num Bo K Kb box Bl Img Th
      (WinHz lib Call Spawn r (Host.addrOf (kS + P.out)) w s₀) →
    WinRely lib Call Spawn r L k sp0 num Bo K Kb St w (WinHz lib Call Spawn r (Host.addrOf (kS + P.out)) w s₀) →
    Arrive lib Call Spawn r L H w s₀ rt S tbs (slot (vw σ o)) priv σ σ' o₂ o (vw σ o) →
    WinEnd lib Call Spawn r L rt k sp0 num Bo K Kb H w s₀ (Host.addrOf (kS + P.out))
      (Quiet.Inv ⟨L.p, vw σ o, P.pR, P.offs⟩ (kS + P.ret) P.table) (ClaimsPost L.T job J eff (vw σ o))

end

/-! ## Two instances -/

/-- `replicate`'s row: opening 95 (`r14`), wait 109 to 127, its opening's certificate. -/
def replRow : SiteRow :=
  ⟨ProverX64V3Clmul.Ntt.SourceReplicate.code, 95, .r14, 109, 18, [], [(.r12, 2 ^ 63)],
    ProverX64V3Clmul.Ntt.ReplicateFn.openCert, [], 60⟩

theorem replRow_ok : replRow.Ok = true := by decide +kernel

/-- `step_sums::<1>`'s row in `open`: opening 601 (`r12`), wait 614 to 631, its opening's certificate. -/
def sumsRow : SiteRow :=
  ⟨ProverX64V3Clmul.KeccakGkr.OpenOpen.code, 601, .r12, 614, 17, [], [(.r15, 2 ^ 63)],
    ProverX64V3Clmul.KeccakGkr.StepSums.SiteOpen.openCert, [], 60⟩

theorem sumsRow_ok : sumsRow.Ok = true := by decide +kernel

/-- `replicate`'s kit checks (`ReplicateFn`'s `open_check`, `open_fixed`, `open_pool`, `open_bit`, `wait_check`). -/
theorem replRow_kit : replRow.KitOk = true := by decide +kernel

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {r : Run (arch lib Call Spawn)} {L : PoolLayout} {rt : Runtime} {k kD : Nat} {sp0 : Nat → BitVec 64}
  {num : Nat → Nat} {Bo K : Nat → BitVec 64 → Prop} {Kb : Nat → Nat → BitVec 64 → Prop} {box : Nat → BitVec 64}
  {Bl : G → BitVec 64 → Nat → Prop} {Img Th : BitVec 64 → Prop} {w : Nat} {St : Nat → Prop}
  {H : List (BitVec 64 × Nat)} {s₀ : Nat} {tbs : Nat → BitVec 64} {off : Nat} {cell : BitVec 64}

open ProverX64V3Clmul.Ntt.ReplicateFn in
open ProverX64V3Clmul.Ntt.Replicate (Capture replStack) in
/-- **The window theorem at `replicate`'s site.** What the site's landed theorems give: the row (`replRow_ok`), its
dispatch theorem in the site form (the one adapter `Open.dispatchAt_of` on the landed kit's checks, `replRow_kit`),
the job's `Shape` at each cell (`repl_shape`). What they do not give, each a premise here and nothing else:
- `hS0`: the function's half at the sequential opening (its proof up to 95: `RX.Pre`, `ReplicateFn.AtOpen`, with
  `Pub.replInv` for the job's invariant);
- `hT`: the opening's first two stores from the tail's start `o₂` (its proof up to 95 passes them);
- `hoff`: the claims' confined run, by the job's checks (`repl_site_feet`'s `hoff`);
- `A`: thread 0's arrival at the tail (`between_jobs`, `IdleView`). -/
theorem repl_window (hW : WindowThm lib Call Spawn) (C : WinCode lib k kD) (Lb : WinLib lib Call Spawn rt Bl Img Th)
    (V : WinStart lib Call Spawn r L rt k sp0 num Bo K Kb St w)
    {kS : Nat} (hp : Placed ProverX64V3Clmul.Ntt.SourceReplicate.code kS) (off : Nat)
    {Smc : Nat} {env : BitVec 64} {cp : Capture} {Bv : Nat → UInt8} {F : BitVec 64}
    (hoff : ∀ cl, (∀ i < 8, ¬ InRange cp.dst cp.winBytes (cl + BitVec.ofNat 64 i)) →
      SeqOffLib.Claims lib rt (replStack Smc) L.T (replJob env cp) cl (ReplInv env cp Bv) (replJ env cp)
        (regionsEff (task cp Bv) (ntask cp)) (regionsW (taskReg cp) (ntask cp)) (fun _ ↦ replR env cp) AtStop)
    {σ σ' : RtState} {o₂ o : MachineState}
    (hS0 : SiteAtOpen replRow kS rt (replStack Smc) L.T cell L.p F (replJob env cp) (ReplInv env cp Bv) o
      (replRow.view kS (replStack Smc) L.T L.p L.wp F σ.thr o.data))
    (hT : TailTo replRow kS L.p o₂ o) (hws : w ≤ s₀)
    (U : WinSetup lib Call Spawn r L rt k sp0 num Bo K Kb box Bl Img Th
      (WinHz lib Call Spawn r (Host.addrOf (kS + replRow.out)) w s₀))
    (Y : WinRely lib Call Spawn r L k sp0 num Bo K Kb St w
      (WinHz lib Call Spawn r (Host.addrOf (kS + replRow.out)) w s₀))
    (A : Arrive lib Call Spawn r L H w s₀ rt (replStack Smc) tbs
      (replRow.waitCtx L.p (replRow.view kS (replStack Smc) L.T L.p L.wp F σ.thr o.data)).Slot (fun _ ↦ False) σ σ'
      o₂ o (replRow.view kS (replStack Smc) L.T L.p L.wp F σ.thr o.data)) :
    WinEnd lib Call Spawn r L rt k sp0 num Bo K Kb H w s₀ (Host.addrOf (kS + replRow.out))
      (Quiet.Inv (replRow.waitCtx L.p (replRow.view kS (replStack Smc) L.T L.p L.wp F σ.thr o.data)) (kS + replRow.ret)
        replRow.table)
      (ClaimsPost L.T (replJob env cp) (replJ env cp) (regionsEff (task cp Bv) (ntask cp))
        (replRow.view kS (replStack Smc) L.T L.p L.wp F σ.thr o.data)) := by
  have hcell : ∀ cl, (∀ q, InRange cl 8 q → ¬ replJ env cp q ∧ ¬ replR env cp q) →
      ∀ i < 8, ¬ InRange cp.dst cp.winBytes (cl + BitVec.ofNat 64 i) :=
    fun cl hcl i hi h ↦ (hcl _ (in_add hi (by decide))).1 (win_J h)
  exact hW r L rt k kD sp0 num Bo K Kb box Bl Img Th tbs off cell C Lb w St V replRow kS hp replRow_ok
    (replStack Smc) F (replJob env cp) (replJ env cp) (replR env cp) (fun _ ↦ False) (ReplInv env cp Bv)
    (ReplInv env cp Bv)
    (regionsEff (task cp Bv) (ntask cp)) (regionsW (taskReg cp) (ntask cp))
    (fun σ o ↦ replRow.view kS (replStack Smc) L.T L.p L.wp F σ.thr o.data) (fun m ↦ (replRow.waitCtx L.p m).Slot)
    (fun _ ↦ False) (fun σ o ↦ replRow.JO kS (replStack Smc) L.T L.p L.wp F σ.thr o.data) AtStop
    (fun _ _ _ hP hS ↦ Open.dispatchAt_of stopsOk_all replRow_kit hp hP hS)
    ⟨fun _ h ↦ h, fun cl hcl ↦ ⟨repl_shape (hcell cl hcl), hoff cl (hcell cl hcl)⟩⟩ σ o₂ o hS0 hT H s₀ σ' hws U Y A

open ProverX64V3Clmul.KeccakGkr.StepSums (Layout Bytes RdG) in
/-- **The window theorem at `step_sums::<1>`'s site in `open`** (opening 601): a site inside a long function with its
own frame `F` and five dispatches. The site's dispatch theorem in the site form is its landed
`SiteOpen.AtOpen.dispatchAt`, its `AtOpen` put together from the two halves field by field (the adapter at one
kit). What the site's landed theorems give: that, the row (`sumsRow_ok`), the job's `Shape` at each cell
(`sums_shape`). What they do not give, each a premise here and nothing else:
- `hS0`: the function's half at the sequential opening (its proof up to 601 in `open`; the job's memory at the call,
  `Inv` and the buffer zero);
- `hT`: the opening's first two stores from the tail's start `o₂` (its proof up to 601 passes them);
- `hoff`: the claims' confined run, by the job's checks (`sums_hyp1`'s `hoff`);
- `A`: thread 0's arrival at the tail (`between_jobs`, `IdleView`). -/
theorem sums_window (hW : WindowThm lib Call Spawn) (C : WinCode lib k kD) (Lb : WinLib lib Call Spawn rt Bl Img Th)
    (V : WinStart lib Call Spawn r L rt k sp0 num Bo K Kb St w)
    {kS : Nat} (hp : Placed ProverX64V3Clmul.KeccakGkr.OpenOpen.code kS) (off : Nat)
    {S : Nat} {F : BitVec 64} {y : Layout}
    (hoff : ∀ cl, (∀ i < 8, ¬ InRange y.buf (24 * y.N) (cl + BitVec.ofNat 64 i)) →
      SeqOffLib.Claims lib rt S L.T (ProverX64V3Clmul.KeccakGkr.StepSums.job y) cl
        (ProverX64V3Clmul.KeccakGkr.StepSums.Inv y) (Bytes y) y.eff (regionsW y.reg y.tasks) (fun _ ↦ RdG y) AtStop)
    {σ σ' : RtState} {o₂ o : MachineState}
    (hS0 : SiteAtOpen sumsRow kS rt S L.T cell L.p F (ProverX64V3Clmul.KeccakGkr.StepSums.job y)
      (fun d ↦ ProverX64V3Clmul.KeccakGkr.StepSums.Inv y d ∧ ∀ q, InRange y.buf (24 * y.N) q → d.get? q = some 0) o
      (ProverX64V3Clmul.KeccakGkr.StepSums.SiteOpen.view kS S L.T L.p L.wp F σ.thr o.data))
    (hT : TailTo sumsRow kS L.p o₂ o) (hws : w ≤ s₀)
    (U : WinSetup lib Call Spawn r L rt k sp0 num Bo K Kb box Bl Img Th
      (WinHz lib Call Spawn r (Host.addrOf (kS + sumsRow.out)) w s₀))
    (Y : WinRely lib Call Spawn r L k sp0 num Bo K Kb St w
      (WinHz lib Call Spawn r (Host.addrOf (kS + sumsRow.out)) w s₀))
    (A : Arrive lib Call Spawn r L H w s₀ rt S tbs
      (ProverX64V3Clmul.KeccakGkr.StepSums.SiteOpen.waitCtx L.p
        (ProverX64V3Clmul.KeccakGkr.StepSums.SiteOpen.view kS S L.T L.p L.wp F σ.thr o.data)).Slot
      (fun _ ↦ False) σ σ' o₂ o
      (ProverX64V3Clmul.KeccakGkr.StepSums.SiteOpen.view kS S L.T L.p L.wp F σ.thr o.data)) :
    WinEnd lib Call Spawn r L rt k sp0 num Bo K Kb H w s₀ (Host.addrOf (kS + sumsRow.out))
      (Quiet.Inv ⟨L.p, ProverX64V3Clmul.KeccakGkr.StepSums.SiteOpen.view kS S L.T L.p L.wp F σ.thr o.data,
        sumsRow.pR, sumsRow.offs⟩ (kS + sumsRow.ret) sumsRow.table)
      (ClaimsPost L.T (ProverX64V3Clmul.KeccakGkr.StepSums.job y) (Bytes y) y.eff
        (ProverX64V3Clmul.KeccakGkr.StepSums.SiteOpen.view kS S L.T L.p L.wp F σ.thr o.data)) := by
  have hcell : ∀ cl, (∀ q, InRange cl 8 q → ¬ Bytes y q ∧ ¬ RdG y q) →
      ∀ i < 8, ¬ InRange y.buf (24 * y.N) (cl + BitVec.ofNat 64 i) :=
    fun cl hcl i hi hb ↦ (hcl _ (in_add hi (by decide))).1 (.inr hb)
  exact hW r L rt k kD sp0 num Bo K Kb box Bl Img Th tbs off cell C Lb w St V sumsRow kS hp sumsRow_ok S F
    (ProverX64V3Clmul.KeccakGkr.StepSums.job y) (Bytes y) (RdG y) (fun q ↦ InRange y.buf (24 * y.N) q)
    (fun d ↦ ProverX64V3Clmul.KeccakGkr.StepSums.Inv y d ∧ ∀ q, InRange y.buf (24 * y.N) q → d.get? q = some 0)
    (ProverX64V3Clmul.KeccakGkr.StepSums.Inv y) y.eff (regionsW y.reg y.tasks)
    (fun σ o ↦ ProverX64V3Clmul.KeccakGkr.StepSums.SiteOpen.view kS S L.T L.p L.wp F σ.thr o.data)
    (fun m ↦ (ProverX64V3Clmul.KeccakGkr.StepSums.SiteOpen.waitCtx L.p m).Slot) (fun _ ↦ False)
    (fun σ o ↦ ProverX64V3Clmul.KeccakGkr.StepSums.SiteOpen.JO kS S L.T L.p L.wp F σ.thr o.data) AtStop
    (fun σ lines o hP hS ↦ ProverX64V3Clmul.KeccakGkr.StepSums.SiteOpen.AtOpen.dispatchAt
      { pc := hS.pc, rsp := hS.rsp, pool := hS.pool, df := hS.df, room := hS.room, budget := hS.budget,
        shut := hP.shut, rtO := hP.rtO, live := hP.live, array := hP.array, poolN := hP.poolN, exited := hP.exited,
        cellEq := hP.cellEq, cells := hP.cells, tasks := hS.tasks, pre := hS.pre, rtAt := hP.rtAt, tls := hP.tls,
        loc := hP.loc, there := hP.there, stk := hS.stk, top := hS.top, bar := hP.bar, inv := hS.jobAt.1,
        bytes := fun sl hsl stk mem ↦ ⟨(hP.bytes sl hsl stk mem).off, (hP.bytes sl hsl stk mem).fixed⟩,
        zero := hS.jobAt.2 } hp)
    ⟨fun _ h ↦ h.1, fun cl hcl ↦ ⟨sums_shape y (hcell cl hcl), hoff cl (hcell cl hcl)⟩⟩ σ o₂ o hS0 hT H s₀ σ' hws U Y A

end

end ProverAsm.Threads.Pool

