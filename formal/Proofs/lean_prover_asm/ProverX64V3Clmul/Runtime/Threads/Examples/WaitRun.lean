import ProverX64V3Clmul.Runtime.Threads.Pool.Pos0

/-!
# A run in which thread 0 waits for ever (threads, the examples)

Example (a1) of the start (C12.09) asks a run over which thread 0 waits at a dispatch site while a worker stands at
its start. Here is such a run, for any site's wait (`QuietWait`) whose states are at no place of the library: thread
0 stands in the wait's invariant `I` with `Pool::entry` holding `1` (one worker joined, the entry open) and
`Pool::exited` `0`. The joined worker never leaves, so the wait never ends: thread 0 closes the entry once (`1` to
`entryClosed + 1`) and spins on `exited`. Only thread 0 moves; every other thread and buffer stays as it was, the
library's state too, and memory changes only at the entry word.

- `view_nobytes`, `pop_nobytes`: a buffer whose entries have no bytes changes no view, and its flush no memory;
- `sys_step`: a `step1In` step of a running thread with an empty buffer, at no place of the library, is a step of the
  thread model (`Lift.can_step_buf`), and what it gives;
- `WInv`, `winv_next`, `wait_run`: the invariant, a move that keeps it, and the run.
-/

namespace ProverAsm.Threads.Examples

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverAsm.Threads.Pool
open ProverAsm.Threads.Lift (At IS)

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- **A buffer whose entries have no bytes changes no view.** -/
theorem view_nobytes {S : Sys MachineState DataMem Ent G} {i : Nat}
    (h : ∀ e ∈ (S.buf i).flatten, e.bytes = []) : S.view (arch lib Call Spawn) i = S.mem := by
  suffices ∀ (es : List Ent) (m : DataMem), (∀ e ∈ es, e.bytes = []) → es.foldl (arch lib Call Spawn).apply m = m from
    this _ _ h
  intro es
  induction es with
  | nil => intro m _; rfl
  | cons e es ih =>
    intro m h
    have he : (arch lib Call Spawn).apply m e = m := by
      simp only [arch, Ent.apply, h e List.mem_cons_self, List.foldl_nil]
    rw [List.foldl_cons, he]
    exact ih m fun e' he' ↦ h e' (List.mem_cons_of_mem _ he')

/-- **A flush of a buffer whose entries have no bytes changes no memory**, no thread and no library state, and
leaves only entries the buffer held. -/
theorem pop_nobytes {S : Sys MachineState DataMem Ent G} {i : Nat} (h : ∀ e ∈ (S.buf i).flatten, e.bytes = []) :
    (S.pop (arch lib Call Spawn) i).mem = S.mem ∧ (S.pop (arch lib Call Spawn) i).thr = S.thr ∧
      (S.pop (arch lib Call Spawn) i).lib = S.lib ∧
      (∀ j, j ≠ i → (S.pop (arch lib Call Spawn) i).buf j = S.buf j) ∧
      ∀ e ∈ ((S.pop (arch lib Call Spawn) i).buf i).flatten, e ∈ (S.buf i).flatten := by
  unfold Sys.pop
  cases hbi : S.buf i with
  | nil => simp [hbi]
  | cons g rest =>
    rw [hbi] at h
    cases g with
    | nil =>
      refine ⟨rfl, rfl, rfl, fun j hj ↦ by simp [hj], fun x hx ↦ ?_⟩
      simp at hx ⊢
      exact hx
    | cons e g' =>
      have he : e.bytes = [] := h e (by simp)
      cases g' with
      | nil =>
        refine ⟨by simp [arch, Ent.apply, he], rfl, rfl, fun j hj ↦ by simp [hj], fun x hx ↦ ?_⟩
        simp at hx ⊢
        tauto
      | cons e₂ g'' =>
        refine ⟨by simp [arch, Ent.apply, he], rfl, rfl, fun j hj ↦ by simp [hj], fun x hx ↦ ?_⟩
        simp at hx ⊢
        tauto

omit [Host] in
/-- A step within the identity rely ends where its post says. -/
theorem endIn_id {P : MachineState → Prop} {st : MachineState} (h : Lift.EndIn (fun d₁ d₂ ↦ d₂ = d₁) P st) :
    P st := by
  obtain ⟨m₁, hP, hag, heq⟩ := h
  obtain ⟨d, pc⟩ := st
  have e : d = m₁ := by
    simp only at hag heq
    rw [heq, hag]
  subst e
  exact hP

omit [Host] in
/-- Memories equal at every byte hold the same words. -/
theorem wordAt_eq {d d' : DataMem} (he : ∀ q, d'.get? q = d.get? q) {a : BitVec 64} {n v : Nat}
    (h : WordAt d a n v) : WordAt d' a n v :=
  DrainWalk.wordAt_tr h fun _ _ ↦ he _

variable (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)

include hsys hsp in
/-- A step of thread `i` off the library keeps every other thread and buffer. -/
theorem step_keeps_others {S S' : Sys MachineState DataMem Ent G} {i : Nat} {t : Thr MachineState}
    (h : Step (arch lib Call Spawn) i S S') (ht : S.thr i = some t) (hl : ¬ lib t.st.pc) :
    ∀ j, j ≠ i → S'.thr j = S.thr j ∧ S'.buf j = S.buf j := by
  intro j hj
  cases h with
  | exec => simp [Sys.set, hj]
  | execD => simp [Sys.set, hj]
  | sleep => simp [Sys.set, hj]
  | spurious => simp [Sys.set, hj]
  | resume => simp [Sys.set, hj]
  | wake _ _ ht' _ _ hk =>
    rw [ht] at ht'; cases ht'
    simp only [arch] at hk
    split at hk
    · rename_i hc; exact absurd (hc.1 ▸ hsys) hl
    · cases hk
  | spawn _ ht' _ _ _ hsp' => rw [ht] at ht'; cases ht'; exact absurd (hsp _ _ _ _ _ _ hsp'.1) hl

include hsys hsp in
/-- **A step of the sequential proofs is a step of a state of the thread model**: thread `i` running, its buffer
empty, at no place of the library, whose own state on memory steps within `Rd` and `Wr` (`step1In`), can step; after
the step it stands, on its view, in a state of the post, the library's state as it was, its view as memory was off
`Wr` and the library's bytes, its buffer naming only `Wr`, every other thread and buffer as it was. -/
theorem sys_step {S : Sys MachineState DataMem Ent G} {i : Nat} {t : Thr MachineState} {Rd Wr : BitVec 64 → Prop}
    {P : MachineState → Prop} (ht : S.thr i = some t) (hr : t.mode = .run) (hb : S.buf i = [])
    (hl : ¬ lib t.st.pc) (hs : step1In Host.exe Rd Wr (view t.st S.mem) P) :
    ∃ S', Step (arch lib Call Spawn) i S S' ∧ ∃ l, S'.thr i = some { t with st := l } ∧
      P (view l (S'.view (arch lib Call Spawn) i)) ∧ S'.lib = S.lib ∧
      Lift.Keeps (fun q ↦ ¬ Wr q ∧ ¬ Call.own S'.lib q) S.mem (S'.view (arch lib Call Spawn) i) ∧
      (∀ e ∈ (S'.buf i).flatten, ∀ y ∈ e.bytes, Wr y.1) ∧
      ∀ j, j ≠ i → S'.thr j = S.thr j ∧ S'.buf j = S.buf j := by
  have hV : S.view (arch lib Call Spawn) i = S.mem := by simp [Sys.view, Arch.view, hb]
  have hA : Lift.StepAt lib Call Spawn t.tb (fun q ↦ ¬ Wr q) (fun d₁ d₂ ↦ d₂ = d₁) (fun _ ↦ True)
      (view t.st S.mem) P :=
    Lift.stepAt_any hl fun d hd ↦ by
      subst hd
      refine stepS.mono ?_ (stepS_of_step1Acc (step1Acc_frame (NativeRustcX64.Sym.step1Acc_iff.mpr hs)))
      rintro st _ ws ⟨⟨hP, hso⟩, hsp'⟩
      exact ⟨⟨hP, rfl, fun q hq ↦ hso q hq, fun sp hs' a ha hF ↦ hF (hsp' sp hs' a (mem_addrs ha).1 (mem_addrs ha).2)⟩,
        changed_of _ fun a _ _ ↦ Site.mem_allAddrs a⟩
  have hat : At (fun d₁ d₂ ↦ d₂ = d₁) t (S.view (arch lib Call Spawn) i) (view t.st S.mem) :=
    ⟨by rw [hV]; rfl, hV⟩
  have H := Lift.can_step_buf (R := fun d₁ d₂ ↦ d₂ = d₁) (Lg := fun _ ↦ True) hsys hsp ht rfl hr hat trivial hA
  obtain ⟨t', ht', -, S', hst⟩ := H.1 (.inl hb)
  rw [ht] at ht'
  cases ht'
  obtain ⟨l, hl', -, hE, hk, hbuf⟩ := H.2 S' hst trivial
  refine ⟨S', hst, l, hl', endIn_id hE, Lift.step_lib_nolib hsys hsp hst ht hl, hV ▸ hk, fun e he y hy ↦ ?_,
    step_keeps_others hsys hsp hst ht hl⟩
  rcases hbuf e he with h | h
  · simp [hb] at h
  · exact Classical.not_not.mp (h y hy)

end

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- The bytes of `Pool::entry` of the pool at `p`. -/
abbrev EntryB (p q : BitVec 64) : Prop := InRange (p + BitVec.ofNat 64 poolEntry) 8 q

/-- **Thread 0 waiting for ever**, from the start `S0`: every other thread and buffer as at `S0`, the library's state
too; thread 0's buffer with entries of no bytes; memory as at `S0` off `Pool::entry`, which holds `1` (open, one
worker joined) or `entryClosed + 1` (closed); thread 0 running with its block `tb0`, in the wait's `I` on memory. -/
structure WInv (p : BitVec 64) (I : MachineState → Prop) (tb0 : BitVec 64)
    (S0 S : Sys MachineState DataMem Ent G) : Prop where
  others : ∀ j, j ≠ 0 → S.thr j = S0.thr j ∧ S.buf j = []
  glib : S.lib = S0.lib
  buf : ∀ e ∈ (S.buf 0).flatten, e.bytes = []
  mem : ∀ q, ¬ EntryB p q → S.mem.get? q = S0.mem.get? q
  entry : WordAt S.mem (p + BitVec.ofNat 64 poolEntry) 8 1 ∨
    WordAt S.mem (p + BitVec.ofNat 64 poolEntry) 8 (entryClosed + 1)
  pos : ∃ t, S.thr 0 = some t ∧ t.mode = .run ∧ t.tb = tb0 ∧ I (view t.st S.mem)

variable {p : BitVec 64} {I : MachineState → Prop} {tb0 : BitVec 64} {S0 : Sys MachineState DataMem Ent G}

omit [Host] in
/-- The wait is never over: `exited` stays `0` and the entry word is never `entryClosed`. -/
theorem WInv.not_waited {S : Sys MachineState DataMem Ent G} (W : WInv p I tb0 S0 S)
    (hex : WordAt S0.mem (p + BitVec.ofNat 64 poolExited) 8 0)
    (hap : ∀ q, InRange (p + BitVec.ofNat 64 poolExited) 8 q → ¬ EntryB p q) (j : Nat) :
    ¬ Waited p j S.mem := by
  rintro ⟨hen, hx⟩
  have hx0 : WordAt S.mem (p + BitVec.ofNat 64 poolExited) 8 0 :=
    DrainWalk.wordAt_tr hex fun i hi ↦ W.mem _ (hap _ (DrainWalk.in_lt hi (by decide)))
  have hj : j = 0 := hx.2.symm.trans hx0.2
  subst hj
  rcases W.entry with h | h
  · have := hen.2.symm.trans h.2
    simp [entryClosed] at this
  · have := hen.2.symm.trans h.2
    simp at this

variable (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
  {slot : BitVec 64 → Prop} {mc : MachineData} {J : MachineState → Prop} {out : Int64}
  (hQ : QuietWait Host.exe p slot mc J out I) (hIl : ∀ st, I st → ¬ lib st.pc)
  (hown : ∀ q, ¬ Call.own S0.lib q) (hex : WordAt S0.mem (p + BitVec.ofNat 64 poolExited) 8 0)
  (hap : ∀ q, InRange (p + BitVec.ofNat 64 poolExited) 8 q → ¬ EntryB p q)

include hown in
/-- After a step of thread 0 that leaves its buffer with entries of no bytes and memory as it was off `Wr ⊆ EntryB`,
the invariant holds if the entry word does. -/
theorem winv_of_step {S S' : Sys MachineState DataMem Ent G} (W : WInv p I tb0 S0 S)
    {t : Thr MachineState} (hr : t.mode = .run) (htb : t.tb = tb0) {l : MachineState}
    (hl' : S'.thr 0 = some { t with st := l }) (hlib : S'.lib = S.lib) {Wr : BitVec 64 → Prop}
    (hWr : ∀ q, Wr q → EntryB p q)
    (hk : Lift.Keeps (fun q ↦ ¬ Wr q ∧ ¬ Call.own S'.lib q) S.mem (S'.view (arch lib Call Spawn) 0))
    (hbuf : ∀ e ∈ (S'.buf 0).flatten, e.bytes = [])
    (ho : ∀ j, j ≠ 0 → S'.thr j = S.thr j ∧ S'.buf j = S.buf j)
    (hI : I (view l S'.mem))
    (hen : WordAt S'.mem (p + BitVec.ofNat 64 poolEntry) 8 1 ∨
      WordAt S'.mem (p + BitVec.ofNat 64 poolEntry) 8 (entryClosed + 1)) :
    WInv p I tb0 S0 S' := by
  have hV : S'.view (arch lib Call Spawn) 0 = S'.mem := view_nobytes hbuf
  have hglib : S'.lib = S0.lib := hlib.trans W.glib
  refine ⟨fun j hj ↦ ⟨(ho j hj).1.trans (W.others j hj).1, (ho j hj).2.trans (W.others j hj).2⟩, hglib, hbuf,
    fun q hq ↦ ?_, hen, ⟨_, hl', hr, htb, hI⟩⟩
  rw [← hV, hk q ⟨fun h ↦ hq (hWr q h), by rw [hglib]; exact hown q⟩]
  exact W.mem q hq

include hsys hsp hQ hIl hown hex hap in
/-- **Thread 0 can always move, keeping the invariant**: a flush if its buffer holds entries, else its step in the
wait, which is never over. -/
theorem winv_next {S : Sys MachineState DataMem Ent G} (W : WInv p I tb0 S0 S) :
    ∃ S', (Step (arch lib Call Spawn) 0 S S' ∨ Flush (arch lib Call Spawn) 0 S S') ∧
      WInv p I tb0 S0 S' := by
  by_cases hb : S.buf 0 = []
  · obtain ⟨t, ht, hr, htb, hI⟩ := W.pos
    have hl : ¬ lib t.st.pc := hIl (view t.st S.mem) hI
    -- a step within `Wr ⊆ EntryB` to a state of `I`, keeping or closing the entry word
    have hgo : ∀ {Rd Wr : BitVec 64 → Prop} {P : MachineState → Prop}, (∀ q, Wr q → EntryB p q) →
        step1In Host.exe Rd Wr (view t.st S.mem) P →
        (∀ st, P st → I st ∧ ((WordAt st.data.dmem (p + BitVec.ofNat 64 poolEntry) 8 1 ∨
          WordAt st.data.dmem (p + BitVec.ofNat 64 poolEntry) 8 (entryClosed + 1)))) →
        (∀ S', Step (arch lib Call Spawn) 0 S S' → ∀ e ∈ (S'.buf 0).flatten, ∀ y ∈ e.bytes, Wr y.1 → e.bytes = []) →
        ∃ S', (Step (arch lib Call Spawn) 0 S S' ∨ Flush (arch lib Call Spawn) 0 S S') ∧
          WInv p I tb0 S0 S' := fun hWr hs hP hnb ↦ by
      obtain ⟨S', hst, l, hl', hPl, hlib, hk, hbuf, ho⟩ := sys_step hsys hsp ht hr hb hl hs
      have hbuf' : ∀ e ∈ (S'.buf 0).flatten, e.bytes = [] := fun e he ↦
        List.eq_nil_iff_forall_not_mem.mpr fun y hy ↦ by
          have := hnb S' hst e he y hy (hbuf e he y hy)
          rw [this] at hy
          exact absurd hy List.not_mem_nil
      have hV : S'.view (arch lib Call Spawn) 0 = S'.mem := view_nobytes hbuf'
      rw [hV] at hPl
      exact ⟨S', .inl hst, winv_of_step hown W hr htb hl' hlib hWr hk hbuf' ho (hP _ hPl).1
        (hP _ hPl).2⟩
    rcases hQ.quiet _ hI with ⟨-, j, hW⟩ | hs | ⟨⟨k, i, sz, hk, hsz, hpc', a, -, hf⟩, hs⟩
    · exact absurd hW (W.not_waited hex hap j)
    · -- a plain step: it writes nothing
      obtain ⟨S', hst, l, hl', hPl, hlib, hk', hbuf, ho⟩ := sys_step hsys hsp ht hr hb hl hs
      have hbuf' : ∀ e ∈ (S'.buf 0).flatten, e.bytes = [] := fun e he ↦
        List.eq_nil_iff_forall_not_mem.mpr fun y hy ↦ hbuf e he y hy
      have hV : S'.view (arch lib Call Spawn) 0 = S'.mem := view_nobytes hbuf'
      have hsame : ∀ q, S'.mem.get? q = S.mem.get? q := fun q ↦ by
        rw [← hV]; exact hk' q ⟨id, by rw [hlib, W.glib]; exact hown q⟩
      rw [hV] at hPl
      exact ⟨S', .inl hst, winv_of_step hown W hr htb hl' hlib (Wr := fun _ ↦ False) (fun _ h ↦ h.elim)
        hk' hbuf' ho hPl (W.entry.imp (wordAt_eq hsame) (wordAt_eq hsame))⟩
    · by_cases hld : IsLoad i
      · -- a load of the counts: it writes nothing
        have hs' := load_in hk hsz hpc' hld hs
        obtain ⟨S', hst, l, hl', hPl, hlib, hk', hbuf, ho⟩ := sys_step hsys hsp ht hr hb hl hs'
        have hbuf' : ∀ e ∈ (S'.buf 0).flatten, e.bytes = [] := fun e he ↦
          List.eq_nil_iff_forall_not_mem.mpr fun y hy ↦ hbuf e he y hy
        have hV : S'.view (arch lib Call Spawn) 0 = S'.mem := view_nobytes hbuf'
        have hsame : ∀ q, S'.mem.get? q = S.mem.get? q := fun q ↦ by
          rw [← hV]; exact hk' q ⟨id, by rw [hlib, W.glib]; exact hown q⟩
        rw [hV] at hPl
        exact ⟨S', .inl hst, winv_of_step hown W hr htb hl' hlib (Wr := fun _ ↦ False)
          (fun _ h ↦ h.elim) hk' hbuf' ho hPl.1 (W.entry.imp (wordAt_eq hsame) (wordAt_eq hsame))⟩
      · -- the locked close of the entry word: it drains the buffer
        have hfl : FlushAt Host.exe t.st := ⟨k, i, sz, hk, hsz, hpc', .inl ⟨a.1, a.2, locked_of_form hf hld⟩⟩
        refine hgo (fun _ h ↦ h) hs (fun st ⟨hI', hv⟩ ↦ ⟨hI', ?_⟩) fun S' hst e he ↦ ?_
        · rcases W.entry with h | h
          · rcases hv 1 h with h' | ⟨-, h'⟩
            · exact .inl h'
            · exact .inr h'
          · rcases hv _ h with h' | ⟨h', -⟩
            · exact .inr h'
            · simp [entryClosed] at h'
        · have he' : S'.buf 0 = [] :=
            direct_empty (Call := Call) hsp ht hr hl (fun h ↦ hl (h ▸ hsys)) hfl hst
          simp [he'] at he
  · obtain ⟨hm, hth, hlb, hbo, hsub⟩ := pop_nobytes (lib := lib) (Call := Call) (Spawn := Spawn) W.buf
    refine ⟨_, .inr (.head hb), ⟨fun j hj ↦ ?_, hlb.trans W.glib, fun e he ↦ W.buf e (hsub e he),
      fun q hq ↦ by rw [hm]; exact W.mem q hq, by rw [hm]; exact W.entry, ?_⟩⟩
    · rw [hth, hbo j hj]; exact W.others j hj
    · rw [hth, hm]; exact W.pos

include hsys hsp hQ hIl hown hex hap in
/-- **The wait's run**: from a state of the invariant, thread 0 alone moves for ever, each state in the invariant. -/
theorem wait_run (I0 : WInv p I tb0 S0 S0) :
    ∃ r : Run (arch lib Call Spawn), r.s 0 = S0 ∧ (∀ n, r.who n = 0) ∧
      ∀ n, WInv p I tb0 S0 (r.s n) := by
  let nxt : {S // WInv p I tb0 S0 S} → {S // WInv p I tb0 S0 S} := fun q ↦
    ⟨Classical.choose (winv_next hsys hsp hQ hIl hown hex hap q.2),
      (Classical.choose_spec (winv_next hsys hsp hQ hIl hown hex hap q.2)).2⟩
  let seq : Nat → {S // WInv p I tb0 S0 S} := fun n ↦ Nat.rec ⟨S0, I0⟩ (fun _ q ↦ nxt q) n
  exact ⟨⟨fun n ↦ (seq n).1, fun _ ↦ 0, fun n ↦
      (Classical.choose_spec (winv_next hsys hsp hQ hIl hown hex hap (seq n).2)).1.elim .inl
        fun h ↦ .inr (.inl h)⟩, rfl, fun _ ↦ rfl, fun n ↦ (seq n).2⟩

end

end ProverAsm.Threads.Examples
