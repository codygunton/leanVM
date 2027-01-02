import ProverX64V3Clmul.Runtime.Threads.Start.Witness

/-!
# `DrainEnds`' premises together: the host-free part (threads)

`DrainEnds`' premises are on its start state `S0` only: `ThreadsAt`, `LibModel`, `OwnApart (ThreadsOwn L)` and
`SpawnOk`. The closed example at the recorded host is `ProverAsm/P03/DrainEndsEx.lean`; this file gives what it needs
on any host:

- `threadsAt_noSpawn`: with a `pthread_create` that never answers (`noSpawn`, whose `SpawnOk` is empty), `ThreadsAt`
  holds of every state whose threads are `L`'s, each in its stack: no step but a spawn adds a thread or changes one's
  block. A succeeding spawn waits for the `Spawn` slot change (`Spawn` giving the thread's number);
- `WLib.empty`: the witness library's state with no live block, key or owned byte.
-/

namespace ProverAsm.Threads.Examples

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64

/-- A flush changes no thread. -/
theorem pop_thr {L M B G : Type} (A : Arch L M B G) (S : Sys L M B G) (i : Nat) : (S.pop A i).thr = S.thr := by
  unfold Sys.pop
  split <;> rfl

/-- A `pthread_create` that never answers. -/
def noSpawn {G : Type} : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop :=
  fun _ _ _ _ _ _ ↦ False

/-- The threads of a state are `L`'s, with `L`'s blocks. -/
def ThreadsOf {G : Type} (L : PoolLayout) (S : Sys MachineState DataMem Ent G) : Prop :=
  ∀ i t, S.thr i = some t → i < L.T ∧ t.tb = (L.tb i)

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G} {L : PoolLayout}

omit [Host] in
theorem threadsOf_set {S : Sys MachineState DataMem Ent G} (h : ThreadsOf L S) {i : Nat} {t t' : Thr MachineState}
    (ht : S.thr i = some t) (htb : t'.tb = t.tb) (m : DataMem) (b : List (List Ent)) (g : G) :
    ThreadsOf L (S.set i t' m b g) := fun k u hk ↦ by
  simp only [Sys.set] at hk
  split at hk
  · next e =>
    subst e
    cases hk
    rw [htb]
    exact h _ _ ht
  · exact h k u hk

/-- **A step keeps `L`'s threads** when `pthread_create` never answers: every step but a spawn sets one existing
thread, with its block, or wakes existing ones. -/
theorem threadsOf_step {S S' : Sys MachineState DataMem Ent G} {i : Nat} (h : ThreadsOf L S)
    (hs : Step (arch lib Call noSpawn) i S S') : ThreadsOf L S' := by
  cases hs with
  | exec ht => exact threadsOf_set h ht (by rfl) _ _ _
  | execD ht => exact threadsOf_set h ht (by rfl) _ _ _
  | sleep ht => exact threadsOf_set h ht (by rfl) _ _ _
  | wake W R ht =>
    intro k u hk
    simp only at hk
    split at hk
    · next e =>
      subst e; cases hk
      obtain ⟨h1, h2⟩ := h _ _ ht
      exact ⟨h1, h2⟩
    · split at hk
      · rcases e : S.thr k with _ | u0 <;> rw [e] at hk <;> cases hk
        obtain ⟨h1, h2⟩ := h _ _ e
        exact ⟨h1, h2⟩
      · split at hk
        · rcases e : S.thr k with _ | u0 <;> rw [e] at hk <;> cases hk
          obtain ⟨h1, h2⟩ := h _ _ e
          exact ⟨h1, h2⟩
        · exact h _ _ hk
  | spurious ht => exact threadsOf_set h ht (by rfl) _ _ _
  | resume ht => exact threadsOf_set h ht (by rfl) _ _ _
  | spawn j ht hr hb hj hsp => exact hsp.1.elim

/-- **`ThreadsAt` with no spawn**: `S0`'s threads `L`'s, each with RSP and the return address in its stack, `L`'s
regions apart and its blocks holding the program's thread-locals. -/
theorem threadsAt_noSpawn {S0 : Sys MachineState DataMem Ent G} (h0 : ThreadsOf L S0)
    (hst : ∀ i t, S0.thr i = some t → InRange (L.stack i).1 (L.stack i).2 (rspOf t.st.data) ∧
      InRange (L.stack i).1 (L.stack i).2 (rspOf t.st.data + 7#64)) (hA : LayoutApart L) (hT : TlsIn L) :
    ThreadsAt lib Call noSpawn L S0 := by
  refine ⟨fun S hR ↦ ?_, hst, hA, hT⟩
  induction hR with
  | refl => exact h0
  | tail _ _ hs ih => exact threadsOf_step ih hs
  | flush _ _ hf ih =>
    cases hf with
    | head _ => intro k u hk; rw [pop_thr] at hk; exact ih k u hk
    | pass => exact ih

omit [Host] in
/-- **`SpawnOk` of a `pthread_create` that never answers** (empty). -/
theorem noSpawn_ok (rt : Runtime) : SpawnOk Call noSpawn rt L := fun _ _ _ _ _ _ h ↦ h.elim

end

/-- The witness library's state with nothing live and nothing owned. -/
def WLib.empty (Th : BitVec 64 → Prop) : Start.WLib Th where
  B _ _ := False
  K _ := False
  O _ := False
  uniq _ _ _ h := h.elim
  bhole _ _ h := h.elim
  ohole _ h := h.elim
  disj _ _ _ _ h := h.elim
  bo _ _ h := h.elim
  bcan _ _ h := h.elim
  ocan _ h := h.elim

/-- **The example's layout**: two threads, each with its block of the program's thread-local storage of 160 bytes
(the recorded file's `PT_TLS` size) ending at its block pointer `0x70000800 + 0x1000 i`, its `errno` word 264 and its
`rseq` area 352 below that pointer (the recorded processes' offsets, `drafts/live/TLS-LAYOUT.md`), a 64 KiB
stack and its thread record at `0x50000000 + 0x100 i`; the pool's words at `0x40000000`. -/
def exL : PoolLayout where
  p := 0x40000000#64
  wp := 0x41000000#64
  T := 2
  tls i := (0x70000760#64 + BitVec.ofNat 64 (i * 0x1000), 160)
  stack i := (0x60000000#64 + BitVec.ofNat 64 (i * 0x10000), 0x10000)
  record i := 0x50000000#64 + BitVec.ofNat 64 (i * 0x100)
  errnoOff := 0#64 - 264#64
  rseqOff := 0#64 - 352#64
  statics _ := False

/-- Every thread-local of the program is within `n` bytes below the block pointer: each `@DTPOFF` label's offset is
`-n` or more (at the recorded host, `n = 160`: the file's `PT_TLS` size). -/
def DtpoffIn [Kraken.Labels] (n : Nat) : Prop :=
  ∀ (l : Label) (a : Int64), l.endsWith "@DTPOFF" = true → Kraken.Labels.label? l = some a →
    (0#64 - a.toBitVec).toNat ≤ n

/-- **`exL`'s blocks hold the program's thread-locals** on a host whose thread-locals are within 160 bytes below
the block pointer. -/
theorem exL_tlsIn [Host] (h : DtpoffIn 160) : TlsIn exL := by
  intro i _ l a hl ha q hq
  have hn := h l a hl ha
  simp only [InRange, PoolLayout.tb, exL] at hq ⊢
  bv_omega

/-- **`exL`'s regions are apart.** -/
theorem exL_apart : LayoutApart exL := by
  refine ⟨fun i hi r hr ↦ ?_, fun i hi j hj a b hab r r' ha hb q hq hq' ↦ ?_⟩
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by simp only [exL] at hi; omega
    all_goals
      simp only [PoolLayout.regions, PoolLayout.tb, exL, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp only [NoWrap, threadBytes] <;> decide
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by simp only [exL] at hi; omega
    all_goals obtain rfl | rfl : j = 0 ∨ j = 1 := by simp only [exL] at hj; omega
    all_goals
      rcases a with _ | _ | _ | _ | _ | a <;> rcases b with _ | _ | _ | _ | _ | b <;>
      simp only [PoolLayout.regions, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
        reduceCtorEq, Option.some.injEq] at ha hb <;> subst ha hb <;>
      simp_all [PoolLayout.tb, exL, InRange, threadBytes] <;> bv_omega

/-- Thread `i` of the example: at `pc`, in `mode`, RSP in the middle of its stack, its block `exL`'s. -/
def exThr (i : Nat) (pc : Int64) (mode : Mode) : Thr MachineState :=
  ⟨⟨{ regs := ({} : Reg64s).set64 .rsp ((exL.stack i).1 + 0x8000#64), fsBase := 0 }, pc⟩, exL.tb i, mode⟩

/-- **The example's start state**: thread 0 running at `pc0` (the site's opening), the worker asleep at `pcW` on the
word at `a` (parked), no memory yet, every buffer empty, the library's state `g`. -/
def exS {G : Type} (pc0 pcW : Int64) (a : BitVec 64) (g : G) : Sys MachineState DataMem Ent G :=
  ⟨∅, fun i ↦ if i = 0 then some (exThr 0 pc0 .run) else if i = 1 then some (exThr 1 pcW (.asleep a)) else none,
    fun _ ↦ [], g⟩

theorem exS_threads {G : Type} (pc0 pcW : Int64) (a : BitVec 64) (g : G) : ThreadsOf exL (exS pc0 pcW a g) := by
  intro i t h
  rcases i with _ | _ | i <;> simp [exS] at h <;> subst h <;> exact ⟨by decide, rfl⟩

theorem exS_stacks {G : Type} (pc0 pcW : Int64) (a : BitVec 64) (g : G) :
    ∀ i t, (exS pc0 pcW a g).thr i = some t → InRange (exL.stack i).1 (exL.stack i).2 (rspOf t.st.data) ∧
      InRange (exL.stack i).1 (exL.stack i).2 (rspOf t.st.data + 7#64) := by
  intro i t h
  rcases i with _ | _ | i <;> simp [exS] at h <;> subst h <;>
    simp only [exThr, rspOf, NativeRustcX64.Sym.get64_set64_self, InRange, exL] <;> decide

/-- **`DrainEnds`' premises hold together** (`ThreadsAt`, `LibModel`, `OwnApart (ThreadsOwn L)`, `SpawnOk`), at a
state with two threads, thread 0 running at `pc0` and the worker parked (asleep on `a`), on any host whose library
entries are apart and whose text is `lib` (`LibApart`, `StartApart glibcAlloc`, `OtherApart`, `TextOk lib`: the
recorded host's `lib_apart`, `start_apart`, `other_apart`, `text_ok`), with the witness library
(`Start.libModel_exists`) and a `pthread_create` that never answers (`noSpawn`; a succeeding one after the `Spawn`
slot change). -/
theorem drainEnds_premises_of [Host] (hA : LibApart) (hS : StartApart glibcAlloc) (hO : OtherApart)
    (lib : Int64 → Prop) (hT : TextOk lib) (hD : DtpoffIn 160) (rt : Runtime) (pc0 pcW : Int64) (a : BitVec 64) :
    ∃ (G : Type) (C : LibCalls G) (S0 : Sys MachineState DataMem Ent G),
      exL.T = 2 ∧ (∃ t, S0.thr 0 = some t ∧ t.st.pc = pc0 ∧ t.mode = .run) ∧
      (∃ t, S0.thr 1 = some t ∧ t.mode = .asleep a) ∧
      ThreadsAt lib C noSpawn exL S0 ∧ LibModel rt C lib exL.errnoOff ∧ OwnApart C (ThreadsOwn exL) ∧
      SpawnOk C noSpawn rt exL := by
  obtain ⟨C, hLM, -, hOA, -, -⟩ := Start.libModel_exists hA hS hO rt lib hT exL.errnoOff (ThreadsOwn exL)
  exact ⟨_, C, exS pc0 pcW a (WLib.empty _), rfl, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl⟩,
    threadsAt_noSpawn (exS_threads pc0 pcW a _) (exS_stacks pc0 pcW a _) exL_apart (exL_tlsIn hD), hLM, hOA, noSpawn_ok rt⟩

end ProverAsm.Threads.Examples
