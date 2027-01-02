import ProverX64V3Clmul.Runtime.Threads.Pool.Self

/-!
# The library's state along a run: `ok`, and the pool's block live (threads, step 2)

`WordsOff` (`wordsOff_of_live`) asks, in every state of a run, that the library is in order (`Call.ok`) and that the
pool's words are bytes of a live block (or of the image). The library's state changes only at a library call, at a
spawn (`pthread_create`'s contract), and nowhere else: an instruction, a flush, a sleep or a wake-up for no reason
leave it (`moves_keep`, `step_lib`, `flush_lib`). So a fact of the library's state holds along a run when every call
and every spawn keep it (`lib_run`):

- `ok_run`: `ok`, kept by every call (`LibCalls.ok_keep`); a spawn's is a premise (`Spawn`'s contract says nothing of
  `ok`);
- `alloc_keeps`: a call of the allocator keeps every live block but the one it frees or reallocates (`AllocCalls`);
- `block_run`: a block live at the start stays live in every state of a run where no `free` or `realloc` is called
  with it, the other library calls and the spawns keep live blocks;
- `wordsOff_of_block`: `WordsOff` from the pool's words inside such a block.

What the pool's block rests on, then (internal premises, none in an end statement): it is live at the run's start
(the pool's `OnceLock` allocates it before the first opening and leaks it: `Box::leak`, never dropped); no thread
calls `free` or `realloc` on it (the pointer is held only by `POOL` and the workers' closures, and the program frees
no block it did not allocate itself as a `Box`, `Vec` or `Arc` that owns it); the library's other calls and
`pthread_create` keep live blocks (`MemCalls` and `TlsCalls` leave the library's state as it was; `StartCalls`' and
`Spawn`'s contracts do not say).
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- **A move keeps a fact of the library's state** that its call, if it is at a library call, keeps: an instruction
leaves the state. -/
theorem moves_keep {Q : G → Prop} {tb : BitVec 64} {g g' : G} {s : MachineState × DataMem}
    {s' : MachineState × List Ent} (h : Moves (arch lib Call Spawn) tb g s g' s') (hQ : Q g)
    (hc : lib s.1.pc → Call.call tb g (view s.1 s.2) (fun _ _ ↦ True) →
      Call.call tb g (view s.1 s.2) (fun g' _ ↦ Q g')) : Q g' := by
  refine h.2 (fun g' _ ↦ Q g') ?_
  rcases h.1 with ⟨hl, hk⟩ | ⟨hl, hk⟩
  · exact .inl ⟨hl, Call.mono _ _ _ _ _ (fun _ _ h _ _ _ ↦ h) (hc hl (Call.mono _ _ _ _ _ (fun _ _ _ ↦ trivial) hk))⟩
  · exact .inr ⟨hl, stepS.mono (fun _ _ _ _ _ _ ↦ hQ) hk⟩

/-- **A step keeps a fact of the library's state** that the stepping thread's library calls and spawns keep. -/
theorem step_lib {Q : G → Prop} {S S' : Sys MachineState DataMem Ent G} {i : Nat}
    (h : Step (arch lib Call Spawn) i S S') (hQ : Q S.lib)
    (hc : ∀ t, S.thr i = some t → ∀ d, lib t.st.pc → Call.call t.tb S.lib (view t.st d) (fun _ _ ↦ True) →
      Call.call t.tb S.lib (view t.st d) (fun g' _ ↦ Q g'))
    (hsp : ∀ t, S.thr i = some t → ∀ d g' l o, Spawn t.tb S.lib (view t.st d) g' l o → Q g') : Q S'.lib := by
  cases h with
  | exec ht _ _ _ _ _ hm _ => exact moves_keep hm hQ (hc _ ht _)
  | execD ht _ _ _ _ _ hm _ => exact moves_keep hm hQ (hc _ ht _)
  | sleep => exact hQ
  | wake _ _ ht _ _ _ hm _ _ _ => exact moves_keep hm hQ (hc _ ht _)
  | spurious => exact hQ
  | resume ht _ _ hm _ => exact moves_keep hm hQ (hc _ ht _)
  | spawn _ ht _ _ _ hs => exact hsp _ ht _ _ _ _ hs.1

omit [Host] in
/-- A flush leaves the library's state. -/
theorem flush_lib {A : Arch MachineState DataMem Ent G} {S S' : Sys MachineState DataMem Ent G} {i : Nat}
    (h : Flush A i S S') : S'.lib = S.lib := by
  cases h with
  | head _ => unfold Sys.pop; split <;> rfl
  | pass _ _ _ _ _ => rfl

/-- **A fact of the library's state along a run**, from the start, kept by every library call and every spawn. -/
theorem lib_run {Q : G → Prop} (r : Run (arch lib Call Spawn)) (h0 : Q (r.s 0).lib)
    (hc : ∀ m t, (r.s m).thr (r.who m) = some t → ∀ d, lib t.st.pc → Q (r.s m).lib →
      Call.call t.tb (r.s m).lib (view t.st d) (fun _ _ ↦ True) →
      Call.call t.tb (r.s m).lib (view t.st d) (fun g' _ ↦ Q g'))
    (hsp : ∀ m t, (r.s m).thr (r.who m) = some t → Q (r.s m).lib → ∀ d g' l o,
      Spawn t.tb (r.s m).lib (view t.st d) g' l o → Q g') : ∀ m, Q (r.s m).lib
  | 0 => h0
  | m + 1 => by
    have ih := lib_run r h0 hc hsp m
    rcases r.next m with hs | hf | ⟨-, -, he⟩
    · exact step_lib hs ih (fun t ht d hl ↦ hc m t ht d hl ih) fun t ht ↦ hsp m t ht ih
    · rw [flush_lib hf]; exact ih
    · rw [he]; exact ih

/-- **The library is in order along a run**: every call keeps `ok` (`LibCalls.ok_keep`), and every spawn (`hsp`). -/
theorem ok_run (r : Run (arch lib Call Spawn)) (h0 : Call.ok (r.s 0).lib)
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → Call.ok g → Call.ok g') : ∀ m, Call.ok (r.s m).lib :=
  lib_run r h0 (fun _ _ _ _ _ hq hcall ↦ Call.mono _ _ _ _ _ (fun _ _ h ↦ h.2 hq) (Call.ok_keep _ _ _ _ hcall))
    fun _ _ _ hq _ _ _ _ hs ↦ hsp _ _ _ _ _ _ hs hq

/-- The end of a library call at `l` meets any `Q` that its contract's post gives, the premise `Pre` known. -/
private theorem libCallAt_post {rt : Runtime} {C : LibCalls G} {l : Label} {R W Rel : MachineData → BitVec 64 → Prop}
    {Pre : MachineData → Prop} {Post : G → MachineData → MachineData → Prop} {g : G} {st : MachineState}
    {P Q : G → MachineState → Prop} (h : LibCallAt rt C l R W Rel Pre Post g st P)
    (hQ : Pre st.data → ∀ g' st', Post g' st.data st'.data → Q g' st') : LibCallAt rt C l R W Rel Pre Post g st Q := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, fun g' st' hr ↦ hQ h7 g' st' hr.2.2.2.2.2.2⟩

/-- **A call of the allocator keeps a live block** that it is not asked to free or to reallocate (`AllocCalls`:
every call keeps every live block but its argument's at `free` and `realloc`). -/
theorem alloc_keeps {rt : Runtime} {A : AllocEntries} {B : G → BitVec 64 → Nat → Prop} {K : G → Nat → Prop}
    {Img : BitVec 64 → Prop} {off : BitVec 64} (hAC : AllocCalls rt A Call off B K Img) {tb : BitVec 64} {g : G}
    {st : MachineState}
    (hpc : HeapPc A st.pc) (hc : Call.call tb g st (fun _ _ ↦ True)) {pb : BitVec 64} {n : Nat} (hB : B g pb n)
    (hnf : reg st.data .rdi = pb → st.pc ≠ Kraken.label! A.free ∧ st.pc ≠ Kraken.label! A.realloc) :
    Call.call tb g st (fun g' _ ↦ B g' pb n) := by
  obtain ⟨-, -, hx⟩ := hAC
  obtain ⟨-, -, hiff, -⟩ := hx tb g st hpc
  rw [hiff] at hc ⊢
  dsimp only [AllocCallIn] at hc ⊢
  rcases hc with h | h | h | h | h
  · exact .inl (libCallAt_post h fun _ _ _ hp ↦ hp.1.1 pb n hB fun e ↦ (hnf e.symm).1 h.1)
  · exact .inr (.inl (libCallAt_post h fun _ _ _ hp ↦ hp.1.1 pb n hB id))
  · exact .inr (.inr (.inl (libCallAt_post h fun _ _ _ hp ↦ hp.1.1 pb n hB id)))
  · refine .inr (.inr (.inr (.inl (libCallAt_post h fun hpre _ st' hp ↦ ?_))))
    obtain ⟨n0, hn0, -⟩ := hpre.2
    by_cases hr : reg st'.data .rax = 0
    · exact ((hp n0 hn0).1 hr).1.1 pb n hB id
    · exact ((hp n0 hn0).2 hr).1.1 pb n hB fun e ↦ (hnf e.symm).2 h.1
  · exact .inr (.inr (.inr (.inr (libCallAt_post h fun _ _ _ hp ↦ hp.1.1 pb n hB id))))

/-- **A block live at the start stays live along a run** in which no thread calls `free` or `realloc` with it
(`hnf`), the library's calls off the allocator keep live blocks (`hnh`), and so does every spawn (`hsp`). -/
theorem block_run {rt : Runtime} {A : AllocEntries} {B : G → BitVec 64 → Nat → Prop} {K : G → Nat → Prop}
    {Img : BitVec 64 → Prop} {off : BitVec 64} (hAC : AllocCalls rt A Call off B K Img)
    (r : Run (arch lib Call Spawn))
    {pb : BitVec 64} {n : Nat} (h0 : B (r.s 0).lib pb n)
    (hnh : ∀ tb g st, lib st.pc → ¬ HeapPc A st.pc → B g pb n → Call.call tb g st (fun _ _ ↦ True) →
      Call.call tb g st (fun g' _ ↦ B g' pb n))
    (hnf : ∀ m t, (r.s m).thr (r.who m) = some t → lib t.st.pc → reg t.st.data .rdi = pb →
      t.st.pc ≠ Kraken.label! A.free ∧ t.st.pc ≠ Kraken.label! A.realloc)
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → B g pb n → B g' pb n) : ∀ m, B (r.s m).lib pb n :=
  lib_run r h0 (fun m t ht d hl hq hcall ↦ by
      by_cases hh : HeapPc A t.st.pc
      · exact alloc_keeps (st := view t.st d) hAC hh hcall hq (hnf m t ht hl)
      · exact hnh _ _ (view t.st d) hl hh hq hcall)
    fun _ _ _ hq _ _ _ _ hs ↦ hsp _ _ _ _ _ _ hs hq

/-- **`WordsOff` from the pool's block**: the pool's words inside a block live in every state of a run where the
library is in order. `WorkerHyp.lw`, from `ok_run` and `block_run`. -/
theorem wordsOff_of_block {rt : Runtime} {A : AllocEntries} {B : G → BitVec 64 → Nat → Prop} {K : G → Nat → Prop}
    {Img : BitVec 64 → Prop} {off : BitVec 64} (hAC : AllocCalls rt A Call off B K Img)
    {r : Run (arch lib Call Spawn)}
    (hok : ∀ m, Call.ok (r.s m).lib) {pb : BitVec 64} {n : Nat} (hB : ∀ m, B (r.s m).lib pb n) {p : BitVec 64}
    (hin : ∀ q, WordByte p q → InRange pb n q) (i N : Nat) : WordsOff r p i N :=
  wordsOff_of_live (Img := Img) (fun g h ↦ ⟨(hAC.2.1 g h).1, (hAC.2.1 g h).2.1⟩) hok
    (fun m q hq ↦ .inl ⟨pb, n, hB m, hin q hq⟩) N

end

end ProverAsm.Threads.Pool
