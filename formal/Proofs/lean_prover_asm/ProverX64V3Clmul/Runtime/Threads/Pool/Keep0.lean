import ProverX64V3Clmul.Runtime.Threads.Pool.Pos0
import ProverX64V3Clmul.Runtime.Threads.Pool.Bump

/-!
# Thread 0's steps keep the pool's invariant (threads, step 2)

`site_feet`'s `hsite` and `GenSite.entry0`: each step of thread 0 in a site's window keeps `PoolAt` and changes the
entry word only to a closed one (`Keep0At`). The opening's stores of `0`, the bump and the close are
`Pool/Store.lean`'s and `Pool/Bump.lean`'s; here are the other steps, generic over the sites:

- `Entry0At`, `Keep0At`: what a step of thread 0 is asked of;
- `step_buf_self`: a thread's step leaves its buffer as it was or adds one group;
- `poolInv_own0`: a move that leaves both words, the workers' buffers as they were or empty, and thread 0's buffer
  as it was or grown by one group off the words, keeps the invariant;
- `keep0_grp`, `keep0_quiet`, `keep0_foot`: a step of thread 0 that keeps the words on its view (`QuietAt`), the words
  none of the library's after it, keeps the invariant and the entry word when its buffer grows by a group off the
  words, or when its buffer held no entry on the words (so whatever group it adds is off them); so does a step within
  a footprint apart from the words;
- `keep0_open`: a step of the opening (`QuietOpen`'s `J`, not at `drain`'s entry nor at the library's places): its
  writes are `priv`, its return slot, the generation or a started worker's parker word (premises: apart from the
  pool's words);
- `keep0_wait`: a step of the wait (`QuietWait`'s `I`, not at `out`): no write, or a locked access to the entry word
  that leaves it or closes it with its joins (`poolInv_close0`).
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverX64V3Clmul.Pool
open ProverAsm.Threads.DrainWalk (wordOf_tr in_lt)
open ProverAsm.Threads.Lift (At IS)

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- **A thread's step leaves its buffer as it was or adds one group.** -/
theorem step_buf_self {S S' : Sys MachineState DataMem Ent G} {i : Nat} (h : Step (arch lib Call Spawn) i S S') :
    S'.buf i = S.buf i ∨ ∃ g, S'.buf i = S.buf i ++ [g] := by
  cases h with
  | exec =>
    simp only [Sys.set, ite_true]
    split
    · exact .inl rfl
    · exact .inr ⟨_, rfl⟩
  | execD _ _ _ _ hb => exact .inl (by simp [Sys.set, hb])
  | sleep _ _ hb => exact .inl (by simp [Sys.set, hb])
  | wake => exact .inl rfl
  | spurious => exact .inl (by simp [Sys.set])
  | resume _ _ hb => exact .inl (by simp [Sys.set, hb])
  | spawn j ht _ _ hj =>
    have hij : i ≠ j := fun e ↦ by rw [e, hj] at ht; cases ht
    exact .inl (by simp [hij])

/-- `QuietAt` of fewer bytes. -/
theorem quietAt_mono {r : Run (arch lib Call Spawn)} {i m : Nat} {F F' : BitVec 64 → Prop}
    (h : Lift.QuietAt r i F m) (hF : ∀ q, F' q → F q) : Lift.QuietAt r i F' m :=
  ⟨fun q hq ↦ h.1 q ⟨hF q hq.1, hq.2⟩, fun e he ↦ (h.2 e he).imp id fun h' y hy hF' ↦ h' y hy (hF _ hF')⟩

omit [Host] in
open Classical in
/-- **A move that leaves both words, the workers' buffers as they were or empty, and thread 0's buffer as it was or
grown by one group off the words**, keeps the invariant. -/
theorem poolInv_own0 {J J' : Nat → Prop} {T : Nat} {p : BitVec 64} {S S' : Sys MachineState DataMem Ent G}
    (h : PoolInv J T p S) (hj : ∀ j, 1 ≤ j → (J' j ↔ J j))
    (he : (wordsAt S'.mem p).entry = (wordsAt S.mem p).entry)
    (hx : (wordsAt S'.mem p).exited = (wordsAt S.mem p).exited)
    (hoth : ∀ j, j ≠ 0 → S'.buf j = S.buf j ∨ S'.buf j = [])
    (hb0 : S'.buf 0 = S.buf 0 ∨ ∃ es, S'.buf 0 = S.buf 0 ++ [es] ∧ ∀ e ∈ es, ¬ OnWords p e) :
    PoolInv J' T p S' := by
  have hw : wordEnts p (S'.buf 0) = wordEnts p (S.buf 0) ∧
      ∀ g ∈ S'.buf 0, g ∈ S.buf 0 ∨ ∀ e ∈ g, ¬ OnWords p e := by
    rcases hb0 with hb | ⟨es, hb, hes⟩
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
  obtain ⟨hc, hs⟩ := h
  refine ⟨⟨fun j hj0 g hg e he' ↦ ?_, fun g hg ↦ ?_, ?_, ?_⟩, settled_same hs hj he hx⟩
  · rcases hoth j hj0 with hb | hb <;> rw [hb] at hg
    · exact hc.workers j hj0 g hg e he'
    · cases hg
  · rcases hw.2 g hg with hg | hg
    · exact hc.one g hg
    · rw [List.filter_eq_nil_iff.2 fun e he' ↦ by simpa using hg e he']; exact Nat.zero_le _
  · rw [hw.1, hx]; exact hc.shape
  · rw [hw.1, he, joinedAny_same hj]; exact hc.quiet

/-- **The move at `m` changes the entry word only to a closed one** (`GenSite.entry0` at a step of thread 0). -/
def Entry0At (r : Run (arch lib Call Spawn)) (p : BitVec 64) (m : Nat) : Prop :=
  (wordsAt (r.s (m + 1)).mem p).entry ≠ (wordsAt (r.s m).mem p).entry → Closed (wordsAt (r.s (m + 1)).mem p).entry

/-- **Thread 0's step at `m` as a site asks it**: it keeps the pool's invariant (`hsite`) and changes the entry word
only to a closed one (`Entry0At`, which needs no invariant: `GenSite` is asked before the invariant is known). -/
def Keep0At (r : Run (arch lib Call Spawn)) (p : BitVec 64) (T m : Nat) : Prop :=
  (PoolAt r p T m → PoolAt r p T (m + 1)) ∧ Entry0At r p m

variable {r : Run (arch lib Call Spawn)} {p : BitVec 64} {T m : Nat}

/-- **A step of thread 0 that keeps the words on its view**, none of them the library's after it, its buffer as it
was or grown by one group off the words, keeps the invariant and the entry word. -/
theorem keep0_grp (hIS : IS r 0 m) (hq : Lift.QuietAt r 0 (WordByte p) m)
    (hlw : ∀ q, WordByte p q → ¬ Call.own (r.s (m + 1)).lib q)
    (hb0 : (r.s (m + 1)).buf 0 = (r.s m).buf 0 ∨
      ∃ es, (r.s (m + 1)).buf 0 = (r.s m).buf 0 ++ [es] ∧ ∀ e ∈ es, ¬ OnWords p e) :
    Keep0At r p T m := by
  obtain ⟨he, hx⟩ := wordsSame_of_quietAt hIS.2 hq hlw
  exact ⟨fun hinv ↦ poolInv_own0 hinv (fun _ _ ↦ joinedH_same he hx) he hx (fun j hj ↦ (step_bufs hIS.2).1 j hj) hb0,
    fun hne ↦ absurd he hne⟩

/-- **A step of thread 0 that keeps the words on its view**, none of them the library's after it, from a buffer with
no entry on the words, keeps the invariant and the entry word: the entries it adds are off the words. -/
theorem keep0_quiet (hIS : IS r 0 m) (hq : Lift.QuietAt r 0 (WordByte p) m)
    (hlw : ∀ q, WordByte p q → ¬ Call.own (r.s (m + 1)).lib q) (h0 : wordEnts p ((r.s m).buf 0) = []) :
    Keep0At r p T m := by
  refine keep0_grp hIS hq hlw ?_
  rcases step_buf_self hIS.2 with hb | ⟨g, hb⟩
  · exact .inl hb
  refine .inr ⟨g, hb, fun e he ⟨x, hx, hxw⟩ ↦ ?_⟩
  have hmem : e ∈ ((r.s (m + 1)).buf 0).flatten := by rw [hb]; simp [he]
  rcases hq.2 e hmem with ho | hoff
  · obtain ⟨g', hg', heg⟩ := List.mem_flatten.1 ho
    have := mem_wordEnts hg' heg ⟨x, hx, hxw⟩
    rw [h0] at this; cases this
  · exact hoff x hx hxw

/-- **A step of thread 0 within a footprint apart from the words** (so its buffer has no entry on them), none of them
the library's after it, keeps the invariant and the entry word. -/
theorem keep0_foot {Wr Rd : BitVec 64 → Prop} (hIS : IS r 0 m) (hf : FootAt r 0 m Wr Rd)
    (hW : ∀ q, Wr q → ¬ WordByte p q) (hlw : ∀ q, WordByte p q → ¬ Call.own (r.s (m + 1)).lib q) :
    Keep0At r p T m :=
  keep0_quiet hIS (quietAt_mono (hf.wr hIS) fun q hw hwr ↦ hW q hwr hw) hlw (wordEnts_nil hf.buf hW)

variable (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)

include hsys hsp in
/-- **A step of the opening keeps the invariant and the entry word**: thread 0 in `OpenPos`, at neither `drain`'s
entry nor a place of the library, writes `priv`, its return slot (`hWa`), the generation (`hWa`) or a started
worker's parker word (`hWk`), none of them the pool's words (premises of the site's layout), and adds one group on
those to its buffer. -/
theorem keep0_open {rt : Runtime} {S Tq : Nat} {wp : BitVec 64} {σ : RtState} {slot priv : BitVec 64 → Prop}
    {o : MachineState} {mc : MachineData} {J : MachineState → Prop} {μ : MachineState → Nat}
    (hQ : QuietOpen Host.exe rt S Tq wp σ slot priv o mc J μ) {a : Nat} (h : OpenPos r Tq wp priv mc J a m)
    (hpc : ∀ t, (r.s m).thr 0 = some t → t.st.pc ≠ Kraken.label! drainLabel ∧ ¬ lib t.st.pc) (hIS : IS r 0 m)
    (hlw : ∀ q, WordByte p q → ¬ Call.own (r.s (m + 1)).lib q)
    (hWa : ∀ q, priv q ∨ InRange (rspOf mc) 8 q ∨ InRange (reg mc .rdi) 8 q → ¬ WordByte p q)
    (hWk : ∀ i, 0 < i → i < Tq → WordAt ((r.s m).view (arch lib Call Spawn) 0) (onceAddr wp i) 4 0 →
      ∀ q, InRange (parkerOf ((r.s m).view (arch lib Call Spawn) 0) wp i) 4 q → ¬ WordByte p q) :
    Keep0At r p T m := by
  obtain ⟨t, ht, hr', hJ, -⟩ := h
  obtain ⟨hd, hl⟩ := hpc t ht
  -- a step of the walk, its writes apart from the words
  have hstep : ∀ {Rd Wr : BitVec 64 → Prop} {P : MachineState → Prop},
      step1In Host.exe Rd Wr (view t.st ((r.s m).view (arch lib Call Spawn) 0)) P →
      (∀ q, Wr q → ¬ WordByte p q) → Keep0At r p T m := fun hs hW ↦ by
    obtain ⟨hq, -⟩ := own_step hsys hsp ht hr' hl hs hIS
    refine keep0_grp hIS (quietAt_mono hq fun q hw hwr ↦ hW q hwr hw) hlw ?_
    exact (own_grp hsys hsp ht hr' hl hs hIS).imp id fun ⟨es, hb, hes⟩ ↦
      ⟨es, hb, fun e he ⟨x, hx, hxw⟩ ↦ hW _ (hes e he x hx) hxw⟩
  rcases hQ.quiet _ hJ with ⟨hpc', -⟩ | ⟨a', -, hs⟩ | ⟨a', ha', -, hs⟩ | ⟨_, -, -, -, hpc', -⟩
  · exact absurd hpc' hd
  · exact hstep hs fun q hq ↦ hWa q (hq.elim .inl fun h ↦ .inr (.inl h))
  · refine hstep hs fun q hq ↦ ?_
    rcases ha' with rfl | ⟨i, h0, hi, hw, rfl⟩
    · exact hWa q (.inr (.inr hq))
    · exact hWk i h0 hi hw q hq
  · exact absurd (hpc' ▸ hsys) hl

include hsys hsp in
/-- **A step of the wait keeps the invariant and changes the entry word only to a closed one**: thread 0 in
`WaitPos` (its buffer naming only `E`, apart from the words), not at its `out` and at no place of the library, at the
pool `p`, either writes nothing, or takes a locked access to the entry word (`QuietWait.quiet`) that leaves it or
closes it, with its joins; `exited` is kept, being apart from the entry word and none of the library's. -/
theorem keep0_wait {slot : BitVec 64 → Prop} {mc : MachineData} {J : MachineState → Prop} {out : Int64}
    {I : MachineState → Prop} (hQ : QuietWait Host.exe p slot mc J out I) {E : BitVec 64 → Prop}
    (h : WaitPos r I E m) (hE : ∀ q, E q → ¬ WordByte p q)
    (hpc : ∀ t, (r.s m).thr 0 = some t → t.st.pc ≠ out ∧ ¬ lib t.st.pc) (hIS : IS r 0 m)
    (hlw : ∀ q, WordByte p q → ¬ Call.own (r.s (m + 1)).lib q) (hmapE : Mapped (r.s m).mem (entryAt p) 8) :
    Keep0At r p T m := by
  have h0 := wait_words h hE
  obtain ⟨t, ht, hr, hI, -⟩ := h
  obtain ⟨hout, hl⟩ := hpc t ht
  -- a step that writes no byte
  have hnw : ∀ {Rd : BitVec 64 → Prop} {P : MachineState → Prop},
      step1In Host.exe Rd (fun _ ↦ False) (view t.st ((r.s m).view (arch lib Call Spawn) 0)) P →
      Keep0At r p T m := fun hs ↦
    keep0_quiet hIS (quietAt_mono (own_step hsys hsp ht hr hl hs hIS).1 fun _ _ h ↦ h) hlw h0
  rcases hQ.quiet _ hI with ⟨hpc', -⟩ | hs | ⟨⟨k, i, sz, hk, hsz, hpc', a, -, hf⟩, hs⟩
  · exact absurd hpc' hout
  · exact hnw hs
  by_cases hld : IsLoad i
  · exact hnw (load_in hk hsz hpc' hld hs)
  -- a locked access: on an empty buffer, memory is the view before and after
  have hfl : FlushAt Host.exe t.st := ⟨k, i, sz, hk, hsz, hpc', .inl ⟨a.1, a.2, locked_of_form hf hld⟩⟩
  have hns : t.st.pc ≠ Kraken.label! "syscall" := fun e ↦ hl (e ▸ hsys)
  obtain ⟨hb0, -, -⟩ := direct_step hsp ht hr hl hns hfl hIS.2
  have hbuf := direct_bufs hsp ht hr hl hns hfl hIS.2
  have hb1 : (r.s (m + 1)).buf 0 = [] := by rw [hbuf 0, hb0]
  have hv0 : (r.s m).view (arch lib Call Spawn) 0 = (r.s m).mem := by simp [Sys.view, Arch.view, hb0]
  have hv1 : (r.s (m + 1)).view (arch lib Call Spawn) 0 = (r.s (m + 1)).mem := by
    simp [Sys.view, Arch.view, hb1]
  obtain ⟨hq, l, -, hP⟩ := own_step hsys hsp ht hr hl hs hIS
  have hx' : (wordsAt (r.s (m + 1)).mem p).exited = (wordsAt (r.s m).mem p).exited := by
    show wordOf (r.s (m + 1)).mem (exitedAt p) 8 = wordOf (r.s m).mem (exitedAt p) 8
    rw [← hv0, ← hv1]
    exact wordOf_tr fun n hn ↦ hq.1 _ ⟨exited_not_entry (in_lt hn (by decide)), hlw _ (.inr (in_lt hn (by decide)))⟩
  have hEv : WordAt (view t.st ((r.s m).view (arch lib Call Spawn) 0)).data.dmem
      (p + BitVec.ofNat 64 poolEntry) 8 (wordsAt (r.s m).mem p).entry := by
    show WordAt ((r.s m).view (arch lib Call Spawn) 0) (entryAt p) 8 _
    rw [hv0]; exact ⟨hmapE, rfl⟩
  have hwE : ∀ v, WordAt (view l ((r.s (m + 1)).view (arch lib Call Spawn) 0)).data.dmem
      (p + BitVec.ofNat 64 poolEntry) 8 v → (wordsAt (r.s (m + 1)).mem p).entry = v := fun v hv ↦ by
    rw [← hv1]; exact hv.2
  -- the entry word left, or closed with its joins
  have he' : (wordsAt (r.s (m + 1)).mem p).entry = (wordsAt (r.s m).mem p).entry ∨
      joins (wordsAt (r.s (m + 1)).mem p).entry = joins (wordsAt (r.s m).mem p).entry ∧
        Closed (wordsAt (r.s (m + 1)).mem p).entry := by
    rcases hP.2 _ hEv with hs' | ⟨hlt, hs'⟩
    · exact .inl (hwE _ hs')
    · rw [hwE _ hs']
      exact .inr ⟨by simp only [joins, closedBit, entryClosed, Nat.add_mod_left],
        by simp only [Closed, closedBit, entryClosed]; omega⟩
  exact ⟨poolInv_close0 hIS.1 hbuf hb0 hx' he', fun hne ↦ (he'.resolve_left hne).2⟩

end

end ProverAsm.Threads.Pool
