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
  ∀ i t, S.thr i = some t → i < L.T ∧ t.tb = (L.tls i).1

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

/-- **`ThreadsAt` with no spawn**: `S0`'s threads `L`'s, each with RSP and the return address in its stack. -/
theorem threadsAt_noSpawn {S0 : Sys MachineState DataMem Ent G} (h0 : ThreadsOf L S0)
    (hst : ∀ i t, S0.thr i = some t → InRange (L.stack i).1 (L.stack i).2 (rspOf t.st.data) ∧
      InRange (L.stack i).1 (L.stack i).2 (rspOf t.st.data + 7#64)) :
    ThreadsAt lib Call noSpawn L S0 := by
  refine ⟨fun S hR ↦ ?_, hst⟩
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

/-- **The example's layout**: two threads, each with a 4 KiB block of thread-local storage (its `errno` word `0x200`
past it, outside it) and a 64 KiB stack; the pool's words at `0x40000000`. -/
def exL : PoolLayout where
  p := 0x40000000#64
  wp := 0x41000000#64
  T := 2
  tls i := (0x70000000#64 + BitVec.ofNat 64 (i * 0x1000), 0x100)
  stack i := (0x60000000#64 + BitVec.ofNat 64 (i * 0x10000), 0x10000)
  record i := 0x50000000#64 + BitVec.ofNat 64 (i * 0x100)
  tp i := 0x71000000#64 + BitVec.ofNat 64 (i * 0x1000)
  errnoOff := 0x200#64
  statics _ := False

/-- Thread `i` of the example: at `pc`, in `mode`, RSP in the middle of its stack, its block `exL`'s. -/
def exThr (i : Nat) (pc : Int64) (mode : Mode) : Thr MachineState :=
<<<<<<< HEAD
  ⟨⟨{ regs := ({} : Reg64s).set64 .rsp ((exL.stack i).1 + 0x8000#64), fsBase := 0 }, pc⟩, (exL.tls i).1, mode⟩
||||||| 5dc10a5e47
  ⟨⟨{ regs := ({} : MachineData).regs.set64 .rsp ((exL.stack i).1 + 0x8000#64) }, pc⟩, (exL.tls i).1, mode⟩
=======
  ⟨⟨{ regs := ({ dmem := {}, fsBase := 0 } : MachineData).regs.set64 .rsp ((exL.stack i).1 + 0x8000#64), fsBase := 0 }, pc⟩, (exL.tls i).1, mode⟩
>>>>>>> cody/prover-fv/worker/a/rebuild2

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
    (lib : Int64 → Prop) (hT : TextOk lib) (rt : Runtime) (pc0 pcW : Int64) (a : BitVec 64) :
    ∃ (G : Type) (C : LibCalls G) (S0 : Sys MachineState DataMem Ent G),
      exL.T = 2 ∧ (∃ t, S0.thr 0 = some t ∧ t.st.pc = pc0 ∧ t.mode = .run) ∧
      (∃ t, S0.thr 1 = some t ∧ t.mode = .asleep a) ∧
      ThreadsAt lib C noSpawn exL S0 ∧ LibModel rt C lib exL.errnoOff ∧ OwnApart C (ThreadsOwn exL) ∧
      SpawnOk C noSpawn rt exL := by
  obtain ⟨C, hLM, -, hOA, -, -⟩ := Start.libModel_exists hA hS hO rt lib hT exL.errnoOff (ThreadsOwn exL)
  exact ⟨_, C, exS pc0 pcW a (WLib.empty _), rfl, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl⟩,
    threadsAt_noSpawn (exS_threads pc0 pcW a _) (exS_stacks pc0 pcW a _), hLM, hOA, noSpawn_ok rt⟩

end ProverAsm.Threads.Examples
