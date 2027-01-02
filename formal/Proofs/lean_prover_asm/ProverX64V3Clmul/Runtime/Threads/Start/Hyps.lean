import ProverX64V3Clmul.Runtime.Threads.Start.SiteLib

/-!
# What `start_safe` takes beside `StartSafe`'s premises (threads, a thread's start)

`StartSafe` (`Start/Statement.lean`) is the statement. The theorem `start_safe` proves it from the premises
below, as `drain_safe` takes `Hyp` (Main's decision, with the plan owner).

- `StartLibs`: the library's contracts (`LibContracts`, the trusted contract assumptions that the end theorem takes
  once for all threads, at one `errno` offset: `StartSafe`'s `LibModel`). With them: the library in order in every
  state of `Lg`, the entries the start calls at places of the library, and `pthread_create` (`Spawn`) at none of them.
- `DtorsLive`: once std's `DTORS` holds a nonzero key, that key stays live. An internal premise, discharged at the
  pool's setup.
- `StartNoRead`: no other thread reads the thread's stack, the box or its `errno` word while the thread starts. An
  internal premise, discharged at the pool's setup.
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64

/-- **The library's contracts that the start's calls use**, with the live blocks `B` and keys `K`: the trusted
contract assumptions (`LibContracts`, a thread's `errno` word `off` from its block, `lib` the library's text
`TextOk`, whose `entries` put the start's entries, `syscall` too, at places of the library: `StartLibs.sys` and its
neighbours), the library in order in every state of `Lg` (`ok`), and `pthread_create` at none of the start's entries.
The `Spawn` premises are in the drain's forms (`Site/MemCall.lean`'s `hsp`, `Site/Generic.lean`'s `hspL`): `spawnLib`
is `hspL`, `spawnMem` is `hsp`; `spawnOff` adds the start's own entries. `start_safe` takes it at `L.errnoOff`, from
`StartSafe`'s `LibModel` (condition C1), never at a free `off`. -/
structure StartLibs [Host] (lib : Int64 → Prop) {G : Type} (Call : LibCalls G)
    (Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop) (rt : Runtime)
    (off : BitVec 64) (B : G → BitVec 64 → Nat → Prop) (K : G → Nat → Prop) (Lg : G → Prop) : Prop
    extends LibContracts rt Call lib off B K where
  ok : ∀ g, Lg g → Call.ok g
  spawnLib : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc
  spawnMem : ∀ tb g st g' st' o, Spawn tb g st g' st' o → ¬ MemPc st.pc
  spawnOff : ∀ tb g st g' st' o, Spawn tb g st g' st' o →
    ¬ StartPc st.pc ∧ st.pc ≠ Kraken.label! "__tls_get_addr" ∧ st.pc ≠ Kraken.label! glibcAlloc.free

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {rt : Runtime} {off : BitVec 64} {B : G → BitVec 64 → Nat → Prop} {K : G → Nat → Prop} {Lg : G → Prop}

theorem StartLibs.sys (h : StartLibs lib Call Spawn rt off B K Lg) : lib (Kraken.label! "syscall") :=
  h.text.entries _ (by simp [libEntries])

theorem StartLibs.startLib (h : StartLibs lib Call Spawn rt off B K Lg) : ∀ pc, StartPc pc → lib pc := by
  rintro _ ⟨l, hl, rfl⟩
  exact h.text.entries _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hl)))

theorem StartLibs.memLib (h : StartLibs lib Call Spawn rt off B K Lg) : ∀ pc, MemPc pc → lib pc := by
  rintro _ (rfl | rfl | rfl | rfl) <;> exact h.text.entries _ (by simp [libEntries])

theorem StartLibs.tlsLib (h : StartLibs lib Call Spawn rt off B K Lg) : lib (Kraken.label! "__tls_get_addr") :=
  h.text.entries _ (by simp [libEntries])

theorem StartLibs.freeLib (h : StartLibs lib Call Spawn rt off B K Lg) : lib (Kraken.label! glibcAlloc.free) :=
  h.text.entries _ (by simp [libEntries, glibcAlloc])

theorem StartLibs.tls_ne_sys (h : StartLibs lib Call Spawn rt off B K Lg) :
    Kraken.label! "__tls_get_addr" ≠ Kraken.label! "syscall" := fun e ↦ by
  have hd := h.libApart.1
  simp [e] at hd

theorem StartLibs.start_ne_sys (h : StartLibs lib Call Spawn rt off B K Lg) {l : Label} (hl : l ∈ startLabels) :
    Kraken.label! l ≠ Kraken.label! "syscall" := fun e ↦
  h.startApart.2 (Kraken.label! l) (by
    simp only [startLabels, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [startHeapAddrs]) (by rw [e]; simp)

theorem StartLibs.free_ne_sys (h : StartLibs lib Call Spawn rt off B K Lg) :
    Kraken.label! glibcAlloc.free ≠ Kraken.label! "syscall" := fun e ↦
  h.startApart.2 (Kraken.label! glibcAlloc.free) (by simp [startHeapAddrs]) (by rw [e]; simp)

end

/-- **Once std's `DTORS` holds a nonzero key, that key stays live** (thread `i`'s view, from `n` up to `M`): a nonzero
word `v` in `DTORS` at a moment `k` is a live key (`K`, its low 32 bits: `pthread_key_t`) of the library's state at
every moment from `k` on. An internal premise of `start_safe`, discharged at the pool's setup: the program never
deletes `DTORS`' key, and `lazy_init` deletes only a key it made itself and lost the race to publish, never the one
published (`LazyKey::lazy_init`, the `lock cmpxchg` at 30 and the delete at 33). -/
def DtorsLive [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
    {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
    (r : Run (arch lib Call Spawn)) (i : Nat) (K : G → Nat → Prop) (n M : Nat) : Prop :=
  ∀ k, n ≤ k → k ≤ M → ∀ v, v ≠ 0 →
    WordAt ((r.s k).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 v →
    ∀ k', k ≤ k' → k' ≤ M → K (r.s k').lib (v % 2 ^ 32)

/-- **A key thread `i`'s start made stays live across the others' moves** (from `n` up to `M`): a key `v` that a step
of thread `i` made live at some `j` (not live before it) and that has been live since, is still live after another
thread's move at `k`. An internal premise of `start_safe` beside `DtorsLive`, discharged at the pool's setup: only a
key's maker deletes it, and each live key is distinct. The program's deletes of a pthread key are the two in std's
`LazyKey::lazy_init` (22 and 33), each of a key that `lazy_init` made itself; thread 0 makes and deletes no pthread key
between dispatches (the between-calls scan lists `pthread_key_delete` only in std's thread-local destructor fallback,
dead under `CxaThreadAtexitLinked`). `lazy_init`'s deletes ask the key live where they start. -/
def KeysHeld [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
    {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
    (r : Run (arch lib Call Spawn)) (i : Nat) (K : G → Nat → Prop) (n M : Nat) : Prop :=
  ∀ k, n ≤ k → k < M → ¬ Lift.IS r i k → ∀ v,
    (∃ j, n ≤ j ∧ j < k ∧ Lift.IS r i j ∧ ¬ K (r.s j).lib v ∧ ∀ j', j < j' → j' ≤ k → K (r.s j').lib v) →
    K (r.s (k + 1)).lib v

/-- **A key thread `i` made live at `j` and has held live since, up to `k`** (its start entered at `n`): a step of
thread `i` at `j` (from `n` on) made the key `v` live (`K`: not live before it), and `v` has been live at every moment
after `j` up to `k`. `lazy_init` deletes only such keys (22, 33), so the start's steps keep every other live key. -/
def MadeHeld [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
    {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
    (r : Run (arch lib Call Spawn)) (i : Nat) (K : G → Nat → Prop) (n k v : Nat) : Prop :=
  ∃ j, n ≤ j ∧ j < k ∧ Lift.IS r i j ∧ ¬ K (r.s j).lib v ∧ ∀ j', j < j' → j' ≤ k → K (r.s j').lib v

/-- **`DTORS` holds a live key that thread `i` does not hold as its own, if any** (thread `i`'s view at `k`, its start
entered at `n`): a nonzero word `v` there is a live key (`K`, its low 32 bits: `pthread_key_t`) of the library's state
at `k`, and not a key that thread `i` made live and has held since (`MadeHeld`). The start carries it from its entry up
to `lazy_init`'s install (`DtorsOthers` for the others' moves). -/
def DtorsKey [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
    {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
    (r : Run (arch lib Call Spawn)) (i : Nat) (K : G → Nat → Prop) (n k : Nat) : Prop :=
  ∀ v, v ≠ 0 → WordAt ((r.s k).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 v →
    K (r.s k).lib (v % 2 ^ 32) ∧ ¬ MadeHeld r i K n k (v % 2 ^ 32)

/-- **The others keep `DTORS`' key** (thread `i`'s view, from `n` up to `M`, while thread `i`'s steps kept `F`):
`DtorsKey` holds at `n`, and a move at `k` that is not thread `i`'s step keeps it and keeps a nonzero `DTORS` word.
Thread `i`'s own steps keep both by the start's code and its calls' contracts (`OwnOn`). An internal premise of
`start_safe`, discharged at the pool's setup: only `lazy_init`'s `lock cmpxchg` writes `DTORS`, from `0`, with a key
its thread made; no thread deletes that key, and a thread deletes only keys it made itself and never published
(`LazyKey::lazy_init`, 22 and 33); so no other thread publishes a key that thread `i` holds as its own. -/
def DtorsOthers [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
    {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
    (r : Run (arch lib Call Spawn)) (i : Nat) (F : BitVec 64 → Prop) (K : G → Nat → Prop) (n M : Nat) : Prop :=
  DtorsKey r i K n n ∧ ∀ k, n ≤ k → k < M → Lift.Quiet r i F n k → ¬ Lift.IS r i k → DtorsKey r i K n k →
    DtorsKey r i K n (k + 1) ∧ ∀ v, v ≠ 0 → WordAt ((r.s k).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 v →
      WordAt ((r.s (k + 1)).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 v

/-- **The others keep the box a live block while it is live** (from `n` up to `M`, `B` the live blocks of
`LibContracts`, while thread `i`'s steps kept `F`): where thread `i` stands where its box is live (`BoxLive`) at `n`,
the box's 24 bytes are a block of `B` in the library's state, and a move at `k` that is not thread `i`'s step, thread
`i` standing there, keeps them one. Thread `i`'s own steps before the box's `free` keep it by their calls' contracts
(`OwnOn`). What `free`'s contract asks of the block it takes (the box, at 66). An internal premise of `start_safe`,
discharged at the pool's setup from `AllocCalls`: the `Box<ThreadInit>` is allocated by the spawning thread (thread 0,
in std's `spawn_unchecked_`, and handed to `pthread_create`), and only its holder frees a live block. -/
def BoxOthers [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
    {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
    (r : Run (arch lib Call Spawn)) (i : Nat) (F : BitVec 64 → Prop) (sp box : BitVec 64)
    (B : G → BitVec 64 → Nat → Prop) (n M : Nat) : Prop :=
  ((∃ t, (r.s n).thr i = some t ∧ BoxLive sp t.st) → B (r.s n).lib box 24) ∧
    ∀ k, n ≤ k → k < M → Lift.Quiet r i F n k → ¬ Lift.IS r i k → (∃ t, (r.s k).thr i = some t ∧ BoxLive sp t.st) →
      B (r.s k).lib box 24 → B (r.s (k + 1)).lib box 24

/-- **The start's stack holds no byte of the runtime's GOT slots** (`runtimeSyms`): `pthread_key_create`'s out word,
in `lazy_init`'s frame, is `GotApart` as its contract asks. An internal premise of `start_safe`, discharged at the
pool's setup: the thread's stack is its own mapping (`L.stack i`, `StartStackIn`), apart from the image, which holds
the GOT. No fact of the start's premises gives it: `StartStackApart` keeps apart the GOT slots of `StartImage` only.
The row checks it (`+ StackGotApart`). -/
def StackGotApart [Kraken.Labels] (rt : Runtime) (sp : BitVec 64) : Prop :=
  GotApart (sp - BitVec.ofNat 64 (startDepth rt)) (startDepth rt + 8)

/-- **The box is a live block of the library's, of 24 bytes, while it is live** (thread `i`'s start, from `n` up to
`M`, `B` the live blocks of `LibContracts`): at each moment thread `i` stands where its box is live (`BoxLive`), the
box's 24 bytes at `box` are a block of `B` in the library's state, in the form of `between_jobs`' `LiveHeld` for the
one block `(box, 24)`. What `free`'s contract asks of the block it takes (the box, at 66). An internal premise of
`start_safe`, discharged at the pool's setup from `AllocCalls`: the `Box<ThreadInit>` is allocated by the spawning
thread (thread 0, in std's `spawn_unchecked_`, and handed to `pthread_create`), and stays live in `B` until
`thread_start`'s `free` at 66. -/
def BoxBlock [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
    {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
    (r : Run (arch lib Call Spawn)) (i : Nat) (sp box : BitVec 64) (B : G → BitVec 64 → Nat → Prop) (n M : Nat) :
    Prop :=
  ∀ k, n ≤ k → k ≤ M → (∃ t, (r.s k).thr i = some t ∧ BoxLive sp t.st) →
    ∀ p m, (p, m) ∈ [(box, 24)] → B (r.s k).lib p m

/-- **No other thread reads the thread's stack, the box or its `errno` word while it starts** (from `n` up to `M`,
while thread `i`'s steps kept `F`): what `Atomic`'s clause (b) asks of the start's library calls, whose writes are the
call's stack (in `L.stack i`), for `free` the box's block, and for the TLS call, `pthread_setspecific` and
`__cxa_thread_atexit_impl` the thread's `errno` word (`L.errnoOff` from its block). An internal premise of
`start_safe`, discharged at the pool's setup: no other thread holds a pointer into this worker's stack during its
start, the box is this thread's alone after the spawn, and a thread's `errno` word is its own. glibc's thread
descriptor (`struct pthread`, at the top of the thread's stack mapping), which other threads' library code reads
(`pthread_join`, the thread list), is the library's own (`LibCalls.own`), so `OwnApart (ThreadsOwn L)` keeps it out of
`L.stack i`, and no other thread's read of it is a read of `L.stack i`. -/
def StartNoRead [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
    {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
    (r : Run (arch lib Call Spawn)) (i : Nat) (F : BitVec 64 → Prop) (L : PoolLayout) (box : BitVec 64)
    (n M : Nat) : Prop :=
  Lift.NoReadOn r i F (fun q ↦ StkOf L i q ∨ InRange box 24 q ∨ InRange ((L.tb i) + L.errnoOff) 4 q) n n M

/-- **No state of `Lg` owns a byte the rely keeps**: `R` ignores the library's bytes (`StartHyp.lib`) and keeps `K`
(`StartHyp.keep`), so a byte of both could be changed and kept at once. So the kept bytes of the view after a library
call, the library's state then in `Lg`, are those before it (`can_step_buf`'s `Keeps`). -/
theorem StartHyp.not_own [Kraken.Labels] {G : Type} {Call : LibCalls G} {Lg : G → Prop}
    {R : DataMem → DataMem → Prop} {tp : BitVec 64} {K W : BitVec 64 → Prop} (hy : StartHyp Call Lg R tp K W)
    {g : G} (hg : Lg g) {q : BitVec 64} (hq : K q) : ¬ Call.own g q := fun ho ↦ by
  have h := hy.lib g ∅ ∅ ((∅ : DataMem).insert q 0) hg (hy.refl _) fun q' hq' ↦ by
    have hne : q ≠ q' := fun e ↦ hq' (e ▸ ho)
    simp [Std.ExtHashMap.get?_eq_getElem?, hne]
  have := hy.keep _ _ h q hq
  simp at this

/-- **No state of `Lg` owns a byte of `DTORS` or of the count**: `R` ignores the library's bytes (`StartHyp.lib`) and
keeps those bytes mapped (`StartHyp.mapped`), so a byte of both could be unmapped and kept mapped at once. -/
theorem StartHyp.not_own_mapped [Kraken.Labels] {G : Type} {Call : LibCalls G} {Lg : G → Prop}
    {R : DataMem → DataMem → Prop} {tp : BitVec 64} {K W : BitVec 64 → Prop} (hy : StartHyp Call Lg R tp K W)
    {g : G} (hg : Lg g) {q : BitVec 64} (hq : InRange (addrOf dtorsKeyLabel) 8 q ∨ InRange tp 8 q) :
    ¬ Call.own g q := fun ho ↦ by
  have h := hy.lib g ((∅ : DataMem).insert q 0) ((∅ : DataMem).insert q 0) ∅ hg (hy.refl _) fun q' hq' ↦ by
    have hne : q ≠ q' := fun e ↦ hq' (e ▸ ho)
    simp [Std.ExtHashMap.get?_eq_getElem?, hne]
  have := hy.mapped _ _ h q hq (by simp [Std.ExtHashMap.get?_eq_getElem?])
  simp at this

/-- **`StartHyp` for fewer library states** (a call that asks more of the library's state, as a live key). -/
theorem StartHyp.mono_lg [Kraken.Labels] {G : Type} {Call : LibCalls G} {Lg Lg' : G → Prop}
    {R : DataMem → DataMem → Prop} {tp : BitVec 64} {K W : BitVec 64 → Prop} (hy : StartHyp Call Lg R tp K W)
    (h : ∀ g, Lg' g → Lg g) : StartHyp Call Lg' R tp K W :=
  { hy with lib := fun g d₁ d₂ d₃ hg ↦ hy.lib g d₁ d₂ d₃ (h g hg) }

/-- `pthread_setspecific`'s entry is neither `pthread_key_create`'s nor `pthread_setname_np`'s
(`StartApart`: the start's entries are pairwise apart). -/
theorem StartLibs.spec_ne [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
    {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop} {rt : Runtime}
    {off : BitVec 64} {B : G → BitVec 64 → Nat → Prop} {K : G → Nat → Prop} {Lg : G → Prop}
    (h : StartLibs lib Call Spawn rt off B K Lg) :
    Kraken.label! "pthread_setspecific" ≠ Kraken.label! "pthread_key_create" ∧
      Kraken.label! "pthread_setspecific" ≠ Kraken.label! "pthread_setname_np" := by
  have hnd := h.startApart.1
  refine ⟨fun e ↦ ?_, fun e ↦ ?_⟩ <;> simp [startHeapAddrs, e] at hnd

/-- `pthread_setspecific`'s entry is not `free`'s (`StartApart`). -/
theorem StartLibs.spec_ne_free [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
    {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop} {rt : Runtime}
    {off : BitVec 64} {B : G → BitVec 64 → Nat → Prop} {K : G → Nat → Prop} {Lg : G → Prop}
    (h : StartLibs lib Call Spawn rt off B K Lg) :
    Kraken.label! "pthread_setspecific" ≠ Kraken.label! glibcAlloc.free := fun e ↦ by
  have hnd := h.startApart.1
  simp [startHeapAddrs, e] at hnd

/-- The thread's stack is none of the library's, from `OwnApart (ThreadsOwn L)` and `i < L.T` (`ThreadsAt`). -/
theorem stk_not_own {G : Type} {Call : LibCalls G} {L : PoolLayout} {i : Nat}
    (hO : OwnApart Call (ThreadsOwn L)) (hi : i < L.T) : ∀ g q, StkOf L i q → ¬ Call.own g q :=
  fun g q hq ↦ hO g q ⟨i, hi, .inl hq⟩

/-- **The rely while the box is live**: `R`, and the box's 24 bytes at `box` kept (`BoxOn`). -/
def boxRel (box : BitVec 64) (R : DataMem → DataMem → Prop) (d d' : DataMem) : Prop :=
  R d d' ∧ ∀ q, InRange box 24 q → d'.get? q = d.get? q

/-- A byte kept while the box is live is kept, or the box's. -/
theorem StartKeptB.cases [Kraken.Labels] {L : PoolLayout} {i : Nat} {box tp dp p wp np : BitVec 64} {nl num : Nat}
    {q : BitVec 64} (h : StartKeptB L i box tp dp p wp np nl num q) :
    StartKept L i box tp dp p wp np nl num q ∨ InRange box 24 q := by
  rcases h with h | h | h | h
  · exact .inl (.inl h)
  · exact .inl (.inr (.inl h))
  · exact .inr h
  · exact .inl (.inr (.inr h))

/-- **`StartHyp` while the box is live** (`boxRel`): the rely that also keeps the box meets `StartHyp` with the bytes
kept while the box is live (`StartKeptB`), for the library's states that own no byte of the box (`BoxNotLib`). The
box is among the thread's writes (`StartWr`). -/
theorem StartHyp.box [Kraken.Labels] {G : Type} {Call : LibCalls G} {Lg : G → Prop}
    {R : DataMem → DataMem → Prop} {L : PoolLayout} {i : Nat} {box tp dp p wp np : BitVec 64} {nl num : Nat}
    {W : BitVec 64 → Prop} (hy : StartHyp Call Lg R tp (StartKept L i box tp dp p wp np nl num) W) :
    StartHyp Call (fun g ↦ Lg g ∧ ∀ q, InRange box 24 q → ¬ Call.own g q) (boxRel box R) tp
      (StartKeptB L i box tp dp p wp np nl num) W where
  refl d := ⟨hy.refl d, fun _ _ ↦ rfl⟩
  trans _ _ _ h₁ h₂ := ⟨hy.trans _ _ _ h₁.1 h₂.1, fun q hq ↦ (h₂.2 q hq).trans (h₁.2 q hq)⟩
  keep d d' h q hq := hq.cases.elim (hy.keep d d' h.1 q) (h.2 q)
  dtors d d' h := hy.dtors d d' h.1
  wr X hX hD d₁ d₂ e₁ e₂ h h₁ h₂ hag := ⟨hy.wr X hX hD d₁ d₂ e₁ e₂ h.1 h₁ h₂ hag, fun q hq ↦ by
    by_cases hx : X q
    · exact hag q hx
    · rw [h₁ q hx, h₂ q hx]; exact h.2 q hq⟩
  lib g d₁ d₂ d₃ hg h h₃ := ⟨hy.lib g d₁ d₂ d₃ hg.1 h.1 h₃, fun q hq ↦ (h₃ q (hg.2 q hq)).trans (h.2 q hq)⟩
  mapped d d' h := hy.mapped d d' h.1

end ProverAsm.Threads.Start
