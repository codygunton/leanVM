import ProverX64V3Clmul.Runtime.Threads.ReadFrame
import Elf.X64.Sym.AccFrame
import ProverX64V3Clmul.Runtime.Threads.Spans
import ProverX64V3Clmul.Runtime.Threads.WalkLib

/-!
# A thread's confined run, inside the relation with store buffers (threads, step 1b)

A thread reads memory through its store buffer (`Sys.view`). A run of one thread whose every step does its work from
any view `d` that its own memory relates to by a rely `R` (`StepAt`: an instruction, or a call of the C library by its
contract `LibCalls`, neither the futex nor `pthread_create`), keeping the bytes of a set `F`, is a run of that thread
in the relation, whatever the other threads and the flushes do within `R` while the thread's steps have kept `F`
(`Quiet`). `F` is what the thread writes only after its run, before the others may break `R` (a worker's completion
signal), so the rely is asked for only in that window. The rely is agreement on a set `K` of kept bytes (`Ag K K`), or
that and more: `drain`'s adds that the counter, which the others write, only grows.

- `stepAt_of_acc`: by the read and write frames (`step1Acc_agree`, `step1Acc_frame`), a step confined to `Rd` and `Wr`
  is such a step, when `R` gives agreement on `Rd` and `Wr` and survives equal writes there (`ag_resp` for `Ag K K`),
  and `Wr`'s bytes are listed (`wl`: the bytes the step changes outside its write spans are among them, so its
  entries exist, `changed_of`); `eventually_stepAt`: so is each step of a confined run, the library's places holding
  none of the program's code;
- `stepAt_any`: so is a step proved from every view that `R` reaches, as a step that reads a word the others write
  (`drain`'s counter) is, with the word's value left free;
- `can_step`: a thread at such a step can step (a draining step once its buffer is empty), and each of its steps is
  that step, its view after it the step's end memory (a library call's group of entries exists, `libEntries_of`; the
  entries of it that land at once, on the library's bytes, change nothing the thread sees, `view_split`);
- `run_lift`: in a fair run in which, from `n₀` on and while the thread's steps have kept `F`, every move but the
  thread's own steps keeps `R` on its view (the other threads' steps and flushes, and its own flushes), the thread
  reaches the end of its run: `drains` empties its buffer before a draining step, and weak fairness gives it its steps;
- `step_lib_nolib`, `step_lib_post`: the library's state across a thread's step, kept by an instruction, and meeting
  the contract of a library call.
-/

namespace ProverAsm.Threads.Lift

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64

theorem _root_.NativeRustcX64.Ag.trans {Rd Wr : BitVec 64 → Prop} {d₁ d₂ d₃ : DataMem} (h₁ : Ag Rd Wr d₁ d₂)
    (h₂ : Ag Rd Wr d₂ d₃) : Ag Rd Wr d₁ d₃ :=
  fun q hq => (h₁ q hq).trans (h₂ q hq)

/-! ## Moves of the other threads, and flushes -/

section
variable {L M B G : Type} {A : Arch L M B G}

/-- The size of a buffer: its groups and its entries. -/
def size (b : List (List B)) : Nat := b.length + (b.map List.length).sum

theorem size_eq_zero {b : List (List B)} (h : size b = 0) : b = [] := by
  cases b with
  | nil => rfl
  | cons g b => simp [size] at h

theorem sum_set {b : List (List B)} {k : Nat} {g g' : List B} (hk : b[k]? = some g) :
    ((b.set k g').map List.length).sum + g.length = (b.map List.length).sum + g'.length := by
  induction b generalizing k with
  | nil => simp at hk
  | cons x b ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      simp only [List.set_cons_zero, List.map_cons, List.sum_cons]
      omega
    | succ k =>
      simp only [List.getElem?_cons_succ] at hk
      have := ih hk
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
      omega

/-- **Another thread's step leaves a running thread as it is**, and its buffer. -/
theorem others_keep {S S' : Sys L M B G} {i j : Nat} {t : Thr L} (hs : Step A j S S') (hji : j ≠ i)
    (ht : S.thr i = some t) (hr : t.mode = .run) : S'.thr i = some t ∧ S'.buf i = S.buf i := by
  have hij : i ≠ j := fun h => hji h.symm
  cases hs with
  | exec => simp [Sys.set, hij, ht]
  | execD => simp [Sys.set, hij, ht]
  | sleep => simp [Sys.set, hij, ht]
  | spurious => simp [Sys.set, hij, ht]
  | resume => simp [Sys.set, hij, ht]
  | wake W R _ _ _ _ _ _ hW hR _ =>
    by_cases hw : W i
    · obtain ⟨t', ht', hm⟩ := hW i hw
      rw [ht] at ht'; cases ht'; rw [hr] at hm; cases hm
    · by_cases hrr : R i
      · obtain ⟨⟨t', ht', hm⟩, -⟩ := hR i hrr
        rw [ht] at ht'; cases ht'; rw [hr] at hm; cases hm
      · simp [hij, hw, hrr, ht]
  | spawn jj _ _ _ hj _ =>
    have hi : i ≠ jj := by intro e; subst e; rw [ht] at hj; cases hj
    simp [hij, hi, ht]

/-- A step of another thread does not grow a buffer. -/
theorem others_size {S S' : Sys L M B G} {i j : Nat} (hs : Step A j S S') (hji : j ≠ i) :
    size (S'.buf i) ≤ size (S.buf i) := by
  have hij : i ≠ j := fun h => hji h.symm
  cases hs with
  | wake => exact Nat.le_refl _
  | spawn jj =>
    by_cases hi : i = jj
    · subst hi; simp [size]
    · simp [hi]
  | _ => simp [Sys.set, hij]

/-- A flush leaves the threads as they were. -/
theorem flush_thr {S S' : Sys L M B G} {j : Nat} (h : Flush A j S S') : S'.thr = S.thr := by
  cases h with
  | head => unfold Sys.pop; split <;> rfl
  | pass => rfl

/-- **The oldest entry reaching memory shrinks the buffer.** -/
theorem pop_size {S : Sys L M B G} {i : Nat} (h : S.buf i ≠ []) : size ((S.pop A i).buf i) < size (S.buf i) := by
  unfold Sys.pop
  split <;> (rename_i hb) <;> simp_all [size] <;> omega

/-- A flush does not grow a buffer. -/
theorem flush_size {S S' : Sys L M B G} {i j : Nat} (h : Flush A j S S') : size (S'.buf i) ≤ size (S.buf i) := by
  cases h with
  | head hne =>
    by_cases hi : i = j
    · subst hi; exact Nat.le_of_lt (pop_size hne)
    · unfold Sys.pop; split <;> simp [hi]
  | @pass g e k jj hk hj _ =>
    by_cases hi : i = j
    · subst hi
      simp only [ite_true, size, List.length_set]
      have := sum_set (g' := g.eraseIdx jj) hk
      have hl : jj < g.length := (List.getElem?_eq_some_iff.mp hj).1
      rw [List.length_eraseIdx_of_lt hl] at this
      omega
    · simp [hi]

end

/-! ## A thread at a step that keeps to `R` -/

section
variable [Host] (lib : Int64 → Prop) {G : Type} (Call : LibCalls G)
  (Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop)
  {R : DataMem → DataMem → Prop} {Lg : G → Prop}

/-- The memory `d'` holds the bytes of `F` as `d` does. -/
def Keeps (F : BitVec 64 → Prop) (d d' : DataMem) : Prop := ∀ q, F q → d'.get? q = d.get? q

/-- **An end of a step within `R`**: `st` is an end `m₁` of the step but for memory, with `m₁`'s memory related to
`st`'s by `R`. -/
def EndIn (R : DataMem → DataMem → Prop) (P : MachineState → Prop) (st : MachineState) : Prop :=
  ∃ m₁, P ⟨m₁, st.pc⟩ ∧ R m₁.dmem st.data.dmem ∧ st.data = { m₁ with dmem := st.data.dmem }

omit [Host] in
/-- **A return moved to the caller's FS base** (the funnel of `FS-KEPT`): a return `st` of a call entered at `m` is
one with `m`'s FS base, when its post does not read the FS base (`hQ`; `id` for every post of the thread model's
contracts: `RetOf`, `MemCallIn`'s and `TlsCall`'s posts read registers, memory and the direction flag only). So a
place that shows an outcome of a call shows one with the caller's FS base in one line. -/
theorem retOf_fs {Q : MachineData → MachineData → Prop} {m : MachineData} {st : MachineState} (h : RetOf Q m st)
    (hQ : Q m st.data → Q m { st.data with fsBase := m.fsBase }) :
    RetOf Q m ⟨{ st.data with fsBase := m.fsBase }, st.pc⟩ :=
  ⟨h.1, h.2.1, hQ h.2.2⟩

/-- **A step within the rely `R`** of the thread whose block is at `tb`, the library's state in `Lg`, which writes
no byte of `F`: from every view `d` that its own memory relates to by `R`, it steps to ends within `R` (`EndIn`)
whose memory holds `F` as `d` does, and none of its writes (an instruction's write spans, a library call's
footprint) is a byte of `F`, so none of the entries that join its buffer is (`can_step`). The step is
- an instruction, at no place of the C library, with its entries (`Changed`);
- or a call of the C library by its contract (`Call`), from any state `g` of the library in `Lg`, neither the
  `syscall` nor a `pthread_create`, whose footprint holds no byte the library owns. It has an end, with the caller's
  FS base (`arch`'s library step asks it, `FS-KEPT`), at which every
  guarantee of it holds and which takes no byte from the library (the library owns after it every byte it owned
  before: `free` gives bytes to the library, an allocation's failure takes none), so the thread can always step
  there, whatever the other buffers hold (`Step.exec`'s guard). Its other ends may take bytes, but none of `F`; they
  keep `F` outside the library's bytes before and after it, which may change (its frame): a user that needs `F`
  kept in full takes it from the library owning no byte of `F` in the run's states. Its entries on the bytes the
  library owns after it land at once, so the thread's view agrees with the call's end outside those bytes; `R` does
  not look at them (a library state in `Lg` after it). The bytes it may write are listed, and every post that its
  ends within `R` meet, it guarantees. -/
def StepAt (tb : BitVec 64) (F : BitVec 64 → Prop) (R : DataMem → DataMem → Prop) (Lg : G → Prop)
    (s : MachineState) (P : MachineState → Prop) : Prop :=
  (¬ lib s.pc ∧ ∀ d : DataMem, R s.data.dmem d → stepS Host.exe (view s d) fun st _ ws ↦
    (EndIn R P st ∧ Keeps F d st.data.dmem ∧ ∀ sp ∈ ws, ∀ a ∈ addrs sp, ¬ F a) ∧
      ∃ cs, Changed (ntAt s.pc) d st.data.dmem ws cs) ∨
  (lib s.pc ∧ s.pc ≠ Kraken.label! "syscall" ∧ ∀ (g : G) (d : DataMem), Lg g → R s.data.dmem d →
    (∀ g' st' o, ¬ Spawn tb g (view s d) g' st' o) ∧ (∀ q, Call.wr tb g (view s d) q → ¬ F q) ∧
      (∀ q, Call.wr tb g (view s d) q → ¬ Call.own g q) ∧
      (∃ g' st', st'.data.fsBase = (view s d).data.fsBase ∧ (∀ q, Call.own g q → Call.own g' q) ∧
        ∀ Q, Call.call tb g (view s d) Q → Q g' st') ∧
    (∃ wl : List (BitVec 64), ∀ q, Call.wr tb g (view s d) q → q ∈ wl) ∧
    (∀ g' d₁ d₂ d₃, Lg g' → R d₁ d₂ → (∀ q, ¬ Call.own g' q → d₃.get? q = d₂.get? q) → R d₁ d₃) ∧
    ∀ Q : G → MachineState → Prop, (∀ g' st, (∀ q, F q → Call.own g q → Call.own g' q) → EndIn R P st →
      Keeps (fun q ↦ F q ∧ ¬ Call.own g q ∧ ¬ Call.own g' q) d st.data.dmem → Q g' st) → Call.call tb g (view s d) Q)

omit [Host] in
/-- An end of a step within `R` stays one when its memory changes to a memory `R` relates to as well. -/
theorem EndIn.mem {R : DataMem → DataMem → Prop} {P : MachineState → Prop} {st : MachineState} {d : DataMem}
    (h : EndIn R P st) (hR : ∀ d₁, R d₁ st.data.dmem → R d₁ d) : EndIn R P ⟨{ st.data with dmem := d }, st.pc⟩ := by
  obtain ⟨m₁, hP, hR₁, heq⟩ := h
  refine ⟨m₁, hP, hR _ hR₁, ?_⟩
  have := congrArg (fun m : MachineData ↦ ({ m with dmem := d } : MachineData)) heq
  exact this

omit [Host] in
/-- An end of a step within `R` is one within any larger rely. -/
theorem EndIn.rel {R R' : DataMem → DataMem → Prop} {P : MachineState → Prop} {st : MachineState}
    (h : EndIn R P st) (hRR : ∀ d d', R d d' → R' d d') : EndIn R' P st :=
  let ⟨m₁, hP, hR₁, heq⟩ := h
  ⟨m₁, hP, hRR _ _ hR₁, heq⟩

/-- The thread `t` stands, at its view `d`, where the run's state `s` stands, `s`'s memory related to `d` by `R`. -/
def At (R : DataMem → DataMem → Prop) (t : Thr MachineState) (d : DataMem) (s : MachineState) : Prop :=
  view t.st d = view s d ∧ R s.data.dmem d

/-- **A step within `R` reads atomically, and its library call writes within `W`**: from every state `g` of the
library in `Lg` and every view `d` that its own memory relates to by `R`, it reads in one piece (`OnePiece`), or
reads only bytes on which any two memories related by `R` agree, so the others, keeping `R`, change none of them
while it runs; and a library call writes, outside the bytes the library owns, only bytes of `W`, which the others
must not read while it runs. These are `Atomic`'s two clauses for the step, as far as the thread's own code gives
them. And the step reads only bytes of `Rd` (`Reads`), which tells the other threads which of their bytes it may
read. -/
def AtomAt (tb : BitVec 64) (W Rd : BitVec 64 → Prop) (R : DataMem → DataMem → Prop) (Lg : G → Prop)
    (s : MachineState) : Prop :=
  ∀ (g : G) (d : DataMem), Lg g → R s.data.dmem d →
    (OnePiece lib s d ∨ ∀ q, Reads lib Call tb g s d q → ∀ d₁ d₂, R d₁ d₂ → d₁.get? q = d₂.get? q) ∧
      (lib s.pc → ∀ q, Call.wr tb g (view s d) q → ¬ Call.own g q → W q) ∧ ∀ q, Reads lib Call tb g s d q → Rd q

/-- **A step within `R` that reads atomically, only bytes of `Rd`** (`StepAt` and `AtomAt`). -/
def StepA (tb : BitVec 64) (F W Rd : BitVec 64 → Prop) (R : DataMem → DataMem → Prop) (Lg : G → Prop)
    (s : MachineState) (P : MachineState → Prop) : Prop :=
  StepAt lib Call Spawn tb F R Lg s P ∧ AtomAt lib Call tb W Rd R Lg s

variable {lib Call Spawn}


omit [Host] in
/-- The thread stands at the same place when its view changes within a transitive `R`. -/
theorem At.move (htr : ∀ a b c, R a b → R b c → R a c) {t : Thr MachineState} {d d' : DataMem}
    {s : MachineState} (h : At R t d s) (hd : R d d') : At R t d' s := by
  obtain ⟨hv, hag⟩ := h
  simp only [view, Kraken.MachineState.mk.injEq] at hv
  refine ⟨?_, htr _ _ _ hag hd⟩
  simp only [view, Kraken.MachineState.mk.injEq]
  refine ⟨?_, hv.2⟩
  have := congrArg (fun m : MachineData ↦ ({ m with dmem := d' } : MachineData)) hv.1
  exact this

omit [Host] in
open Classical in
/-- A first number with a property. -/
theorem exists_min {P : Nat → Prop} : ∀ N k, k ≤ N → P k → ∃ m, P m ∧ ∀ j < m, ¬ P j
  | 0, k, hk, hp => ⟨k, hp, fun j hj => absurd hj (by omega)⟩
  | N + 1, k, hk, hp => by
    by_cases h : ∃ j < k, P j
    · obtain ⟨j, hj, hpj⟩ := h
      exact exists_min N j (by omega) hpj
    · exact ⟨k, hp, fun j hj hpj => h ⟨j, hj, hpj⟩⟩


/-- **A confined step is a step within `R`** when `R` gives agreement on its footprint (`hA`) and holds again after
equal writes there (`hW`), the bytes it may write are listed (`hwl`) and are not bytes of `F` (`hF`). -/
theorem stepAt_of_acc {Rd Wr F : BitVec 64 → Prop} {wl : List (BitVec 64)} {tb : BitVec 64}
    (hA : ∀ d₁ d₂, R d₁ d₂ → Ag Rd Wr d₁ d₂)
    (hW : ∀ d₁ d₂ e₁ e₂, R d₁ d₂ → SameOutside d₁ e₁ Wr → SameOutside d₂ e₂ Wr → Ag Rd Wr e₁ e₂ → R e₁ e₂)
    (hwl : ∀ q, Wr q → q ∈ wl) (hF : ∀ q, F q → ¬ Wr q) {s : MachineState} {P : MachineState → Prop}
    (hl : ¬ lib s.pc) (h : Sym.step1Acc Rd Wr Host.exe s P) : StepAt lib Call Spawn tb F R Lg s P := by
  refine .inl ⟨hl, fun d hd => ?_⟩
  obtain ⟨m, pc⟩ := s
  have h3 := step1Acc_frame (step1Acc_agree (d₂ := d) (hA _ _ hd) (step1Acc_frame h))
  refine stepS.mono ?_ (stepS_of_step1Acc h3)
  rintro st _ ws ⟨⟨⟨m₁, ⟨hP, hso₁⟩, hag, heq⟩, hso₂⟩, hsp⟩
  refine ⟨⟨⟨m₁, hP, hW _ _ _ _ hd hso₁ hso₂ hag, heq⟩, fun q hq ↦ hso₂ q (hF q hq),
    fun sp hs a ha hFa ↦ hF a hFa (hsp sp hs a (mem_addrs ha).1 (mem_addrs ha).2)⟩, changed_of _ fun a _ hne ↦ hwl a ?_⟩
  exact Classical.byContradiction fun hw ↦ hne (hso₂ a hw).symm

omit [Host] in
/-- **Agreement on `K` survives equal writes**: two memories that agree on `K` and are each written within `Wr`,
to memories that agree on `Rd` and `Wr`. -/
theorem ag_resp {K Rd Wr : BitVec 64 → Prop} {d₁ d₂ e₁ e₂ : DataMem}
    (hd : Ag K K d₁ d₂) (h₁ : SameOutside d₁ e₁ Wr) (h₂ : SameOutside d₂ e₂ Wr) (hag : Ag Rd Wr e₁ e₂) :
    Ag K K e₁ e₂ := fun q hq => by
  by_cases hq' : Rd q ∨ Wr q
  · exact hag q hq'
  · have hw : ¬ Wr q := fun h => hq' (.inr h)
    exact (h₁ q hw).trans ((hd q hq).trans (h₂ q hw).symm)

/-- **Each step of a confined run off the library's places is a step within `R`.** -/
theorem eventually_stepAt
    {Rd Wr F : BitVec 64 → Prop} {wl : List (BitVec 64)} {tb : BitVec 64} (hA : ∀ d₁ d₂, R d₁ d₂ → Ag Rd Wr d₁ d₂)
    (hW : ∀ d₁ d₂ e₁ e₂, R d₁ d₂ → SameOutside d₁ e₁ Wr → SameOutside d₂ e₂ Wr → Ag Rd Wr e₁ e₂ → R e₁ e₂)
    (hwl : ∀ q, Wr q → q ∈ wl) (hF : ∀ q, F q → ¬ Wr q) {Q : MachineState → Prop} {s : MachineState}
    (h : Eventually (fun s P ↦ Sym.step1Acc Rd Wr Host.exe s P ∧ ¬ lib s.pc) Q s) :
    Eventually (StepAt lib Call Spawn tb F R Lg) Q s :=
  Eventually.of_imp (fun _ _ hs ↦ stepAt_of_acc hA hW hwl hF hs.2 hs.1) h

/-- **A step proved from every view that `R` reaches is a step within `R`**, its end being its own. -/
theorem stepAt_any {tb : BitVec 64} {F : BitVec 64 → Prop} {s : MachineState} {P : MachineState → Prop}
    (hl : ¬ lib s.pc)
    (h : ∀ d : DataMem, R s.data.dmem d → stepS Host.exe (view s d) fun st _ ws ↦
      (P st ∧ R st.data.dmem st.data.dmem ∧ Keeps F d st.data.dmem ∧ ∀ sp ∈ ws, ∀ a ∈ addrs sp, ¬ F a) ∧
        ∃ cs, Changed (ntAt s.pc) d st.data.dmem ws cs) :
    StepAt lib Call Spawn tb F R Lg s P :=
  .inl ⟨hl, fun d hd => stepS.mono (fun st _ _ ⟨⟨hP, hR, hk, hw⟩, hc⟩ ↦ ⟨⟨⟨st.data, hP, hR, rfl⟩, hk, hw⟩, hc⟩)
    (h d hd)⟩

omit [Host] in
/-- A step's group joining the buffer: the buffer's entries, then the group's. -/
theorem flatten_push {B : Type} (b : List (List B)) (es : List B) :
    (if es.isEmpty then b else b ++ [es]).flatten = b.flatten ++ es := by
  split
  · rename_i h; rw [List.isEmpty_iff.mp h]; simp
  · simp

omit [Host] in
/-- A step's group joining the buffer: the view is the old one with the group applied. -/
theorem view_push {L M B G : Type} {A : Arch L M B G} (m : M) (b : List (List B)) (es : List B) :
    A.view m (if es.isEmpty then b else b ++ [es]).flatten = A.view (A.view m b.flatten) es := by
  unfold Arch.view
  rw [flatten_push, List.foldl_append]

omit [Host] in
theorem get_foldl_put_nmem (q : BitVec 64) :
    ∀ (bs : List (BitVec 64 × Option UInt8)) (m : DataMem), q ∉ bs.map Prod.fst → (bs.foldl put m).get? q = m.get? q
  | [], _, _ => rfl
  | x :: bs, m, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [List.foldl_cons, get_foldl_put_nmem q bs _ h.2, get_put]
    simp [Ne.symm h.1]

omit [Host] in
theorem get_foldl_put_congr (q : BitVec 64) :
    ∀ (bs : List (BitVec 64 × Option UInt8)) (m m' : DataMem), m.get? q = m'.get? q →
      (bs.foldl put m).get? q = (bs.foldl put m').get? q
  | [], _, _, h => h
  | x :: bs, m, m', h => by
    rw [List.foldl_cons, List.foldl_cons]
    refine get_foldl_put_congr q bs _ _ ?_
    rw [get_put, get_put, h]

omit [Host] in
theorem get_foldl_put_mem (q : BitVec 64) :
    ∀ (bs : List (BitVec 64 × Option UInt8)) (m m' : DataMem), q ∈ bs.map Prod.fst →
      (bs.foldl put m).get? q = (bs.foldl put m').get? q
  | [], _, _, h => by simp at h
  | x :: bs, m, m', h => by
    rw [List.foldl_cons, List.foldl_cons]
    by_cases hq : q ∈ bs.map Prod.fst
    · exact get_foldl_put_mem q bs _ _ hq
    · have hx : q = x.1 := by simpa [hq] using h
      exact get_foldl_put_congr q bs _ _ (by rw [get_put, get_put]; simp [hx])

omit [Host] in
/-- Bytes at distinct addresses land each its own value. -/
theorem vals_of_nodup :
    ∀ (bs : List (BitVec 64 × Option UInt8)) (m : DataMem), (bs.map Prod.fst).Nodup →
      ∀ x ∈ bs, x.2 = (bs.foldl put m).get? x.1
  | [], _, _, _, h => by simp at h
  | y :: bs, m, hn, x, hx => by
    simp only [List.map_cons, List.nodup_cons] at hn
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [get_foldl_put_nmem _ bs _ hn.1, get_put]; simp
    · exact vals_of_nodup bs _ hn.2 x hx

omit [Host] in
theorem get_apply_nmem (q : BitVec 64) (bs : List Ent) (m : DataMem) (h : q ∉ (bs.flatMap Ent.bytes).map Prod.fst) :
    (bs.foldl Ent.apply m).get? q = m.get? q := by
  rw [foldl_apply]; exact get_foldl_put_nmem q _ m h

omit [Host] in
theorem get_apply_congr (q : BitVec 64) (bs : List Ent) (m m' : DataMem) (h : m.get? q = m'.get? q) :
    (bs.foldl Ent.apply m).get? q = (bs.foldl Ent.apply m').get? q := by
  rw [foldl_apply, foldl_apply]; exact get_foldl_put_congr q _ m m' h

omit [Host] in
theorem get_apply_mem (q : BitVec 64) (bs : List Ent) (m m' : DataMem) (h : q ∈ (bs.flatMap Ent.bytes).map Prod.fst) :
    (bs.foldl Ent.apply m).get? q = (bs.foldl Ent.apply m').get? q := by
  rw [foldl_apply, foldl_apply]; exact get_foldl_put_mem q _ m m' h

omit [Host] in
/-- **A call's entries split into those that land at once and those that join the buffer**: when either none lands
at once, or the entries name distinct bytes and those that land leave the view's bytes as they were, the memory
with the landed ones applied, seen through the buffer and the held ones, is the call's end. -/
theorem view_split (p : Ent → Bool) {mem d m' : DataMem} {bs es : List Ent} (hd : bs.foldl Ent.apply mem = d)
    (hes : es.foldl Ent.apply d = m')
    (hL : (∀ e ∈ es, p e = false) ∨ ((es.flatMap Ent.bytes).map Prod.fst).Nodup ∧
      ∀ e ∈ es, p e = true → ∀ y ∈ e.bytes, d.get? y.1 = m'.get? y.1) :
    (bs ++ es.filter fun e ↦ !p e).foldl Ent.apply ((es.filter p).foldl Ent.apply mem) = m' := by
  rcases hL with h0 | ⟨hnd, hL⟩
  · rw [List.filter_eq_nil_iff.mpr fun e he ↦ by simp [h0 e he],
      List.filter_eq_self.mpr fun e he ↦ by simp [h0 e he], List.foldl_nil, List.foldl_append, hd, hes]
  subst hd hes
  have hval : ∀ x ∈ es.flatMap Ent.bytes, x.2 = (es.foldl Ent.apply (bs.foldl Ent.apply mem)).get? x.1 := by
    rw [foldl_apply]; exact vals_of_nodup _ _ hnd
  apply Std.ExtHashMap.ext_getElem?
  intro q
  rw [← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
  have hsub : ∀ (f : Ent → Bool), ∀ x ∈ (es.filter f).flatMap Ent.bytes, x ∈ es.flatMap Ent.bytes := by
    intro f x hx
    simp only [List.mem_flatMap, List.mem_filter] at hx ⊢
    obtain ⟨e, ⟨he, -⟩, hx⟩ := hx
    exact ⟨e, he, hx⟩
  rw [List.foldl_append, foldl_apply _ (es.filter fun e ↦ !p e),
    get_foldl_put q _ _ fun x hx ↦ hval x (hsub _ x hx)]
  split
  · rfl
  rename_i hH
  by_cases hLq : q ∈ ((es.filter p).flatMap Ent.bytes).map Prod.fst
  · have hdq : (bs.foldl Ent.apply mem).get? q = (es.foldl Ent.apply (bs.foldl Ent.apply mem)).get? q := by
      simp only [List.mem_map, List.mem_flatMap, List.mem_filter] at hLq
      obtain ⟨y, ⟨e, ⟨he, hp⟩, hy⟩, rfl⟩ := hLq
      exact hL e he hp y hy
    by_cases hBq : q ∈ (bs.flatMap Ent.bytes).map Prod.fst
    · rw [get_apply_mem q bs _ mem hBq, hdq]
    · rw [get_apply_nmem q bs _ hBq, foldl_apply mem (es.filter p),
        get_foldl_put q _ _ fun x hx ↦ hval x (hsub _ x hx)]
      simp only [hLq, ↓reduceIte]
  · have hEq : q ∉ (es.flatMap Ent.bytes).map Prod.fst := by
      intro h
      simp only [List.mem_map, List.mem_flatMap] at h
      obtain ⟨y, ⟨e, he, hy⟩, rfl⟩ := h
      cases hp : p e
      · exact hH (List.mem_map.mpr ⟨y, List.mem_flatMap.mpr ⟨e, List.mem_filter.mpr ⟨he, by simp [hp]⟩, hy⟩, rfl⟩)
      · exact hLq (List.mem_map.mpr ⟨y, List.mem_flatMap.mpr ⟨e, List.mem_filter.mpr ⟨he, hp⟩, hy⟩, rfl⟩)
    rw [get_apply_nmem q es _ hEq]
    exact get_apply_congr q bs _ _ (get_apply_nmem q _ _ hLq)

omit [Host] in
/-- **A call's entries split, byte by byte**: the entries naming distinct bytes, the memory with the landed ones
applied, seen through the buffer and the held ones, holds at each byte the call's end, or, at a byte a landed entry
names, what the view held before. -/
theorem split_get (p : Ent → Bool) {mem m' : DataMem} {bs es : List Ent}
    (hes : es.foldl Ent.apply (bs.foldl Ent.apply mem) = m') (hnd : ((es.flatMap Ent.bytes).map Prod.fst).Nodup)
    (q : BitVec 64) :
    ((bs ++ es.filter fun e ↦ !p e).foldl Ent.apply ((es.filter p).foldl Ent.apply mem)).get? q = m'.get? q ∨
      (((bs ++ es.filter fun e ↦ !p e).foldl Ent.apply ((es.filter p).foldl Ent.apply mem)).get? q =
        (bs.foldl Ent.apply mem).get? q ∧ q ∈ ((es.filter p).flatMap Ent.bytes).map Prod.fst) := by
  subst hes
  have hval : ∀ x ∈ es.flatMap Ent.bytes, x.2 = (es.foldl Ent.apply (bs.foldl Ent.apply mem)).get? x.1 := by
    rw [foldl_apply]; exact vals_of_nodup _ _ hnd
  have hsub : ∀ (f : Ent → Bool), ∀ x ∈ (es.filter f).flatMap Ent.bytes, x ∈ es.flatMap Ent.bytes := by
    intro f x hx
    simp only [List.mem_flatMap, List.mem_filter] at hx ⊢
    obtain ⟨e, ⟨he, -⟩, hx⟩ := hx
    exact ⟨e, he, hx⟩
  rw [List.foldl_append, foldl_apply _ (es.filter fun e ↦ !p e),
    get_foldl_put q _ _ fun x hx ↦ hval x (hsub _ x hx)]
  split
  · exact .inl rfl
  rename_i hH
  by_cases hLq : q ∈ ((es.filter p).flatMap Ent.bytes).map Prod.fst
  · by_cases hBq : q ∈ (bs.flatMap Ent.bytes).map Prod.fst
    · exact .inr ⟨get_apply_mem q bs _ mem hBq, hLq⟩
    · left
      rw [get_apply_nmem q bs _ hBq, foldl_apply mem (es.filter p),
        get_foldl_put q _ _ fun x hx ↦ hval x (hsub _ x hx)]
      simp only [hLq, ↓reduceIte]
  · left
    have hEq : q ∉ (es.flatMap Ent.bytes).map Prod.fst := by
      intro h
      simp only [List.mem_map, List.mem_flatMap] at h
      obtain ⟨y, ⟨e, he, hy⟩, rfl⟩ := h
      cases hp : p e
      · exact hH (List.mem_map.mpr ⟨y, List.mem_flatMap.mpr ⟨e, List.mem_filter.mpr ⟨he, by simp [hp]⟩, hy⟩, rfl⟩)
      · exact hLq (List.mem_map.mpr ⟨y, List.mem_flatMap.mpr ⟨e, List.mem_filter.mpr ⟨he, hp⟩, hy⟩, rfl⟩)
    rw [get_apply_nmem q es _ hEq]
    exact get_apply_congr q bs _ _ (get_apply_nmem q _ _ hLq)

omit [Host] in
/-- **An instruction's entries name no byte of `F`** when its write spans do not, and the bytes it changed outside
them are not bytes of `F` (it kept `F`). -/
theorem entries_off {F : BitVec 64 → Prop} {nt f : Bool} {m m' : DataMem} {ws : List (Std.Rco Kraken.AddressBound)}
    {cs : List Ent} (hc : Changed nt m m' ws cs) (hk : Keeps F m m') (hw : ∀ sp ∈ ws, ∀ a ∈ addrs sp, ¬ F a) :
    ∀ e ∈ (if f then [fenceEnt] else []) ++ entriesOf nt ws m' ++ cs, ∀ y ∈ e.bytes, ¬ F y.1 := by
  intro e he y hy hF
  simp only [List.mem_append] at he
  rcases he with (he | he) | he
  · cases f <;> simp [fenceEnt] at he
    subst he; simp at hy
  · have hm : y.1 ∈ ((entriesOf nt ws m').flatMap Ent.bytes).map Prod.fst :=
      List.mem_map.mpr ⟨y, List.mem_flatMap.mpr ⟨e, he, hy⟩, rfl⟩
    rw [entries_bytes_fst] at hm
    obtain ⟨sp, hsp, ha⟩ := List.mem_flatMap.mp hm
    exact hw sp hsp _ ha hF
  · obtain ⟨a, rfl, -, hne⟩ := hc.2 e he
    simp only [List.mem_singleton] at hy
    subst hy
    exact hne (hk a hF).symm

open Classical in
/-- **A thread at a step within `R` can step, and each step of it is that step**: it is enabled when its buffer is
empty or the step does not drain, and every step of it, the library's state after it in `Lg`, is an end of the step
within `R` with its view as memory (the end's memory itself at an instruction; at a library call the view agrees
with it outside the bytes the library owns after it), the view holding the bytes of `F` as the view before it did;
its buffer is as it was or grown by one group whose entries name no byte of `F`. -/
theorem can_step_grp (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) {S : Sys MachineState DataMem Ent G} {i : Nat}
    {t : Thr MachineState} {s : MachineState} {tb : BitVec 64}
    {F : BitVec 64 → Prop} {mid : MachineState → Prop} (ht : S.thr i = some t) (htb : t.tb = tb)
    (hr : t.mode = .run) (hat : At R t (S.view (arch lib Call Spawn) i) s) (hg : Lg S.lib)
    (hs : StepAt lib Call Spawn tb F R Lg s mid) {R' : DataMem → DataMem → Prop} (hRR : ∀ d d', R d d' → R' d d')
    {Lg₂ : G → Prop}
    (hRo₂ : lib s.pc → ∀ g', Lg₂ g' → ∀ d₁ d₂ d₃, R' d₁ d₂ → (∀ q, ¬ Call.own g' q → d₃.get? q = d₂.get? q) →
      R' d₁ d₃) :
    ((S.buf i = [] ∨ ¬ FlushAt Host.exe s) → Enabled (arch lib Call Spawn) i S) ∧
      ∀ S', Step (arch lib Call Spawn) i S S' → Lg₂ S'.lib → ∃ l, S'.thr i = some { t with st := l } ∧
        (¬ lib s.pc → S'.view (arch lib Call Spawn) i = l.data.dmem) ∧
        EndIn R' mid ⟨{ l.data with dmem := S'.view (arch lib Call Spawn) i }, l.pc⟩ ∧
        Keeps (fun q ↦ F q ∧ ¬ Call.own S'.lib q) (S.view (arch lib Call Spawn) i) (S'.view (arch lib Call Spawn) i) ∧
        (S'.buf i = S.buf i ∨ ∃ es, S'.buf i = S.buf i ++ [es] ∧ ∀ e ∈ es, ∀ y ∈ e.bytes, ¬ F y.1) := by
  subst htb
  obtain ⟨hv, hag⟩ := hat
  have hpc : t.st.pc = s.pc := congrArg (·.pc) hv
  have hregs : t.st.data.regs = s.data.regs := by
    have := congrArg (fun x : MachineState ↦ x.data.regs) hv
    exact this
  have hfs : t.st.data.fsBase = s.data.fsBase := by
    have := congrArg (fun x : MachineState ↦ x.data.fsBase) hv
    exact this
  have hns : t.st.pc ≠ Kraken.label! "syscall" := by
    rw [hpc]
    rcases hs with ⟨hl, -⟩ | ⟨-, hn, -⟩
    · exact fun e => hl (e ▸ hsys)
    · exact hn
  have hwk : (arch lib Call Spawn).wake t.st = none := by simp [arch, hns]
  have hwt : (arch lib Call Spawn).wait t.st = none := by simp [arch, hns]
  have hfl : FlushAt Host.exe t.st ↔ FlushAt Host.exe s := by simp only [FlushAt, InstrAt, hpc, hregs, hfs]
  have hdir : (arch lib Call Spawn).direct t.st ↔ FlushAt Host.exe s := by
    show FlushAt Host.exe t.st ∨ (t.st.pc = Kraken.label! "syscall" ∧ _) ↔ _
    exact ⟨fun h ↦ h.elim hfl.1 fun h ↦ absurd h.1 hns, fun h ↦ .inl (hfl.2 h)⟩
  -- What a successor from a view `d` at which the thread stands, the library's state going from `g` to `g'`,
  -- gives: `R` does not look at the bytes the library owns after a library call, and the entries of a call name
  -- distinct bytes.
  let Goal : DataMem → G → G → MachineState × List Ent → Prop := fun d g g' x ↦
    (arch lib Call Spawn).view d x.2 = x.1.data.dmem ∧ EndIn R mid x.1 ∧
      Keeps (fun q ↦ F q ∧ ¬ Call.own g q ∧ ¬ Call.own g' q) d x.1.data.dmem ∧
      (∀ q, F q → Call.own g q → Call.own g' q) ∧
      (∀ e ∈ x.2, (arch lib Call Spawn).now t.st g' e = false → ∀ y ∈ e.bytes, ¬ F y.1) ∧
      (lib t.st.pc → Lg g' → ∀ d₁ d₂ d₃, R d₁ d₂ → (∀ q, ¬ Call.own g' q → d₃.get? q = d₂.get? q) → R d₁ d₃) ∧
      ((∀ e ∈ x.2, (arch lib Call Spawn).now t.st g' e = false) ∨ ((x.2.flatMap Ent.bytes).map Prod.fst).Nodup)
  have key : ∀ g d, Lg g → view t.st d = view s d → R s.data.dmem d → ∀ Q : G → MachineState × List Ent → Prop,
      (∀ g' x, Goal d g g' x → Q g' x) → (arch lib Call Spawn).step t.tb g (t.st, d) Q := by
    intro g d hLg hv' hR Q hQ
    rcases hs with ⟨hl, hs⟩ | ⟨hl, -, hs⟩
    · refine .inr ⟨fun h ↦ hl (hpc ▸ h), ?_⟩
      have hnow : ∀ (g' : G) (e : Ent), (arch lib Call Spawn).now t.st g' e = false := fun _ e ↦
        decide_eq_false fun h ↦ hl (hpc ▸ h.1)
      show stepS Host.exe (view t.st d) fun st _ ws ↦ ∀ cs, Changed (ntAt t.st.pc) d st.data.dmem ws cs →
        Q g (st, (if sfAt t.st.pc then [fenceEnt] else []) ++ entriesOf (ntAt t.st.pc) ws st.data.dmem ++ cs)
      rw [hv', hpc]
      exact stepS.mono (fun st _ ws ⟨⟨he, hk, hw⟩, _⟩ cs hcs ↦ hQ _ _ ⟨view_entries hcs _, he,
        fun q hq ↦ hk q hq.1, fun _ _ h ↦ h, fun e he' _ ↦ entries_off hcs hk hw e he', fun h ↦ absurd (hpc ▸ h) hl,
        .inl fun e _ ↦ hnow _ e⟩) (hs d hR)
    · have hl' : lib t.st.pc := hpc ▸ hl
      refine .inl ⟨hl', ?_⟩
      show Call.call t.tb g (view t.st d) fun g' st ↦ st.data.fsBase = t.st.data.fsBase →
        ∀ es, LibEntries d st.data.dmem (fun q ↦ Call.wr t.tb g (view t.st d) q ∨ Call.own g q ∨ Call.own g' q)
          (Call.fenced t.tb g (view t.st d)) es → Q g' (st, es)
      rw [hv']
      obtain ⟨-, hwF, hwM, -, -, hRo, hcall⟩ := hs g d hLg hR
      refine hcall _ fun g' st hmono he hk _ es hes ↦ hQ _ _ ⟨hes.1, he, hk, hmono,
        fun e he' hn y hy hF ↦ ?_, fun _ hg' d₁ d₂ d₃ ↦ hRo g' d₁ d₂ d₃ hg',
        .inr (by rw [List.map_flatMap]; exact hes.2.1)⟩
      obtain ⟨a, v, f, rfl, hw⟩ := hes.2.2 e he'
      simp only [List.mem_singleton] at hy; subst hy
      have hno : ¬ Call.own g' a := fun ho ↦ by
        have : (arch lib Call Spawn).now t.st g' ⟨[(a, v)], f, f && Call.fenced t.tb g (view s d)⟩ = true :=
          decide_eq_true ⟨hl', by simp, fun x hx ↦ by simp only [List.mem_singleton] at hx; subst hx; exact ho⟩
        rw [hn] at this; cases this
      rcases hw with (hw | hw | hw) | hne
      · exact hwF a hw hF
      · exact hno (hmono a hF hw)
      · exact hno hw
      · exact hne (hk a ⟨hF, fun ho ↦ hno (hmono a hF ho), hno⟩).symm
  -- Every successor is an end of the step.
  have succ : ∀ g d, Lg g → view t.st d = view s d → R s.data.dmem d → ∀ g' x,
      Moves (arch lib Call Spawn) t.tb g (t.st, d) g' x → Goal d g g' x :=
    fun g d hLg hv' hR g' x hm ↦ hm.2 _ (key g d hLg hv' hR _ fun _ _ h ↦ h)
  -- A successor exists that takes no byte from the library.
  have moves : ∀ g d, Lg g → view t.st d = view s d → R s.data.dmem d →
      ∃ g' x, Moves (arch lib Call Spawn) t.tb g (t.st, d) g' x ∧ ∀ q, Call.own g q → Call.own g' q := by
    intro g d hLg hv' hR
    rcases hs with ⟨hl, hs⟩ | ⟨hl, -, hs⟩
    · obtain ⟨st0, rs0, ws0, ⟨-, cs0, hcs0⟩, hall⟩ := AllS.leaf _ _ _ (hs d hR)
      refine ⟨g, (st0, (if sfAt s.pc then [fenceEnt] else []) ++ entriesOf (ntAt s.pc) ws0 st0.data.dmem ++ cs0),
        ⟨key g d hLg hv' hR _ fun _ _ _ ↦ trivial, fun P hP ↦ ?_⟩, fun _ h ↦ h⟩
      rcases hP with ⟨hl', -⟩ | ⟨-, hP⟩
      · exact absurd (show lib s.pc from hpc ▸ hl') hl
      · have hP' : stepS Host.exe (view t.st d) fun st _ ws ↦ ∀ cs, Changed (ntAt t.st.pc) d st.data.dmem ws cs →
            P g (st, (if sfAt t.st.pc then [fenceEnt] else []) ++ entriesOf (ntAt t.st.pc) ws st.data.dmem ++ cs) :=
          hP
        rw [hv', hpc] at hP'
        exact hall _ hP' cs0 hcs0
    · obtain ⟨-, -, -, ⟨g0, st0, hfs0, hown, hleaf⟩, -, -, -⟩ := hs g d hLg hR
      -- every address is listed, the bytes the call changes among them
      obtain ⟨es, hes⟩ := libEntries_of (W := fun q ↦ Call.wr t.tb g (view s d) q ∨ Call.own g q ∨ Call.own g0 q)
        (fd := Call.fenced t.tb g (view s d)) (m := d) (m' := st0.data.dmem)
        (wl := (List.range (2 ^ 64)).map (BitVec.ofNat 64)) fun a _ ↦
        List.mem_map.mpr ⟨a.toNat, List.mem_range.mpr a.isLt, by simp⟩
      refine ⟨g0, (st0, es), ⟨key g d hLg hv' hR _ fun _ _ _ ↦ trivial, fun P hP ↦ ?_⟩, hown⟩
      rcases hP with ⟨-, hP⟩ | ⟨hl', -⟩
      · rw [hv'] at hP
        exact hleaf _ hP (hfs0.trans hfs.symm) es hes
      · exact absurd (show lib t.st.pc from hpc ▸ hl) hl'
  have hmem : S.buf i = [] → S.view (arch lib Call Spawn) i = S.mem := fun hb ↦ by
    simp [Sys.view, Arch.view, hb]
  refine ⟨fun hcase ↦ ?_, fun S' h' ↦ ?_⟩
  · by_cases hFl : FlushAt Host.exe s
    · have hb : S.buf i = [] := hcase.resolve_right (not_not_intro hFl)
      rw [hmem hb] at hv hag
      obtain ⟨g', ⟨l, es⟩, hm, -⟩ := moves S.lib _ hg hv hag
      exact ⟨t, ht, fun a e => (by rw [hr] at e; cases e), _,
        .execD ht hr hwk (fun a v e => (by rw [hwt] at e; cases e)) hb (hdir.2 hFl) hm rfl⟩
    · obtain ⟨g', ⟨l, es⟩, hm, hmono⟩ := moves S.lib _ hg hv hag
      exact ⟨t, ht, fun a e => (by rw [hr] at e; cases e), _,
        .exec ht hr hwk hwt trivial (fun h ↦ hFl (hdir.1 h)) hm fun _ _ _ _ ⟨x, _, ho, hno⟩ ↦
          hno (hmono x.1 ho)⟩
  · intro hLg'
    cases h' with
    | @exec _ g' l es ht' _ _ _ _ _ hm _ =>
      rw [ht] at ht'; cases ht'
      obtain ⟨h1, h2, h3, htk, h4, -, h6⟩ := succ _ _ hg hv hag _ _ hm
      -- the view after the step, byte by byte: the end's memory, or at a byte the library owns after the call
      -- (where an entry landed at once) what the view held before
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
        rw [flatten_push]
        rcases h6 with h0 | hnd
        · exact .inl (congrArg (fun m : DataMem ↦ m.get? q) (view_split _ rfl h1 (.inl h0)))
        rcases split_get _ h1 hnd q with h | ⟨h, hq⟩
        · exact .inl h
        · refine .inr ⟨h, ?_⟩
          simp only [List.mem_map, List.mem_flatMap, List.mem_filter] at hq
          obtain ⟨y, ⟨e, ⟨-, hn⟩, hy⟩, rfl⟩ := hq
          exact (of_decide_eq_true hn).2.2 y hy
      -- at an instruction nothing lands at once, and the view is the end's memory
      have hnl : ¬ lib s.pc → (S.set i { t with st := l } ((arch lib Call Spawn).view S.mem
            ((arch lib Call Spawn).landed t.st g' es))
          (if ((arch lib Call Spawn).held t.st g' es).isEmpty then S.buf i
            else S.buf i ++ [(arch lib Call Spawn).held t.st g' es]) g').view (arch lib Call Spawn) i =
          l.data.dmem := fun hl ↦ by
        simp only [Sys.view, Sys.set, ite_true]
        unfold Arch.view Arch.landed Arch.held
        rw [flatten_push]
        exact view_split _ rfl h1 (.inl fun e _ ↦ decide_eq_false fun h ↦ hl (hpc ▸ h.1))
      refine ⟨_, by simp [Sys.set], hnl, ?_, fun q hF ↦ ?_, ?_⟩
      · by_cases hl : lib s.pc
        · exact (h2.rel hRR).mem fun d₁ hR ↦ hRo₂ hl _ hLg' d₁ _ _ hR fun q hq ↦
            (hpt q).resolve_right fun h ↦ hq h.2
        · rw [hnl hl]
          exact h2.rel hRR
      · rcases hpt q with h | h
        · rw [h]; exact h3 q ⟨hF.1, fun ho ↦ hF.2 (htk q hF.1 ho), hF.2⟩
        · exact h.1
      · simp only [Sys.set, ite_true]
        split
        · exact .inl rfl
        · refine .inr ⟨_, rfl, fun e he ↦ ?_⟩
          obtain ⟨he, hn⟩ := List.mem_filter.mp he
          exact h4 e he (by simpa using hn)
    | @execD _ g l es m ht' _ _ _ hb _ hm hvw =>
      rw [ht] at ht'; cases ht'
      have hm' := hmem hb
      rw [hm'] at hv hag
      obtain ⟨h1, h2, h3, htk, -⟩ := succ _ _ hg hv hag _ _ hm
      have hE : (S.set i { t with st := l } m [] g).view (arch lib Call Spawn) i = l.data.dmem := by
        simp only [Sys.view, Sys.set, ite_true, List.flatten_nil]
        rw [← hvw, ← h1]
        rfl
      refine ⟨_, by simp [Sys.set], fun _ ↦ hE, by rw [hE]; exact h2.rel hRR, fun q hF ↦ ?_,
        .inl (by simp [Sys.set, hb])⟩
      rw [hE, hm']
      exact h3 q ⟨hF.1, fun ho ↦ hF.2 (htk q hF.1 ho), hF.2⟩
    | sleep ht' _ _ hw =>
      rw [ht] at ht'; cases ht'; rw [hwt] at hw; cases hw
    | wake _ _ ht' _ _ hk =>
      rw [ht] at ht'; cases ht'; rw [hwk] at hk; cases hk
    | spurious ht' hm =>
      rw [ht] at ht'; cases ht'; rw [hr] at hm; cases hm
    | resume ht' hm =>
      rw [ht] at ht'; cases ht'; rw [hr] at hm; cases hm
    | spawn _ ht' _ hb _ hsp' =>
      rw [ht] at ht'; cases ht'
      rcases hs with ⟨hl, -⟩ | ⟨-, -, hs⟩
      · have h := hsp _ _ _ _ _ _ hsp'.1
        exact absurd (show lib s.pc from hpc ▸ (show lib t.st.pc from h)) hl
      · have hm' := hmem hb
        rw [hm'] at hv hag
        exact ((hs _ _ hg hag).1 _ _ _ (hv ▸ hsp'.1)).elim

/-- **`can_step_grp` with the buffer's entries one by one**: each entry after the step was there before or names no
byte of `F`. -/
theorem can_step_buf2 (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) {S : Sys MachineState DataMem Ent G} {i : Nat}
    {t : Thr MachineState} {s : MachineState} {tb : BitVec 64}
    {F : BitVec 64 → Prop} {mid : MachineState → Prop} (ht : S.thr i = some t) (htb : t.tb = tb)
    (hr : t.mode = .run) (hat : At R t (S.view (arch lib Call Spawn) i) s) (hg : Lg S.lib)
    (hs : StepAt lib Call Spawn tb F R Lg s mid) {R' : DataMem → DataMem → Prop} (hRR : ∀ d d', R d d' → R' d d')
    {Lg₂ : G → Prop}
    (hRo₂ : lib s.pc → ∀ g', Lg₂ g' → ∀ d₁ d₂ d₃, R' d₁ d₂ → (∀ q, ¬ Call.own g' q → d₃.get? q = d₂.get? q) →
      R' d₁ d₃) :
    ((S.buf i = [] ∨ ¬ FlushAt Host.exe s) → Enabled (arch lib Call Spawn) i S) ∧
      ∀ S', Step (arch lib Call Spawn) i S S' → Lg₂ S'.lib → ∃ l, S'.thr i = some { t with st := l } ∧
        (¬ lib s.pc → S'.view (arch lib Call Spawn) i = l.data.dmem) ∧
        EndIn R' mid ⟨{ l.data with dmem := S'.view (arch lib Call Spawn) i }, l.pc⟩ ∧
        Keeps (fun q ↦ F q ∧ ¬ Call.own S'.lib q) (S.view (arch lib Call Spawn) i) (S'.view (arch lib Call Spawn) i) ∧
        ∀ e ∈ (S'.buf i).flatten, e ∈ (S.buf i).flatten ∨ ∀ y ∈ e.bytes, ¬ F y.1 := by
  have H := can_step_grp hsys hsp ht htb hr hat hg hs hRR hRo₂
  refine ⟨H.1, fun S' h' hLg' ↦ ?_⟩
  obtain ⟨l, hl, hv, hE, hK, hb⟩ := H.2 S' h' hLg'
  refine ⟨l, hl, hv, hE, hK, fun e he ↦ ?_⟩
  rcases hb with hb | ⟨es, hb, hF⟩ <;> rw [hb] at he
  · exact .inl he
  · rw [List.flatten_append, List.mem_append] at he
    rcases he with he | he
    · exact .inl he
    · exact .inr (hF e (by simpa using he))

/-- **`can_step_buf2` with the library's states after the step in `Lg` too**: `R` ignores their bytes by the step's
own clause (`StepAt`). -/
theorem can_step_buf (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) {S : Sys MachineState DataMem Ent G} {i : Nat}
    {t : Thr MachineState} {s : MachineState} {tb : BitVec 64}
    {F : BitVec 64 → Prop} {mid : MachineState → Prop} (ht : S.thr i = some t) (htb : t.tb = tb)
    (hr : t.mode = .run) (hat : At R t (S.view (arch lib Call Spawn) i) s) (hg : Lg S.lib)
    (hs : StepAt lib Call Spawn tb F R Lg s mid) :
    ((S.buf i = [] ∨ ¬ FlushAt Host.exe s) → Enabled (arch lib Call Spawn) i S) ∧
      ∀ S', Step (arch lib Call Spawn) i S S' → Lg S'.lib → ∃ l, S'.thr i = some { t with st := l } ∧
        (¬ lib s.pc → S'.view (arch lib Call Spawn) i = l.data.dmem) ∧
        EndIn R mid ⟨{ l.data with dmem := S'.view (arch lib Call Spawn) i }, l.pc⟩ ∧
        Keeps (fun q ↦ F q ∧ ¬ Call.own S'.lib q) (S.view (arch lib Call Spawn) i) (S'.view (arch lib Call Spawn) i) ∧
        ∀ e ∈ (S'.buf i).flatten, e ∈ (S.buf i).flatten ∨ ∀ y ∈ e.bytes, ¬ F y.1 :=
  can_step_buf2 hsys hsp ht htb hr hat hg hs (fun _ _ h ↦ h) fun hl g' hg' d₁ d₂ d₃ ↦
    ((hs.resolve_left fun h ↦ h.1 hl).2.2 S.lib _ hg hat.2).2.2.2.2.2.1 g' d₁ d₂ d₃ hg'

/-- **A thread at a step within `R` can step, and each step of it is that step** (`can_step_buf` without the
buffer). -/
theorem can_step (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) {S : Sys MachineState DataMem Ent G} {i : Nat}
    {t : Thr MachineState} {s : MachineState} {tb : BitVec 64}
    {F : BitVec 64 → Prop} {mid : MachineState → Prop} (ht : S.thr i = some t) (htb : t.tb = tb)
    (hr : t.mode = .run) (hat : At R t (S.view (arch lib Call Spawn) i) s) (hg : Lg S.lib)
    (hs : StepAt lib Call Spawn tb F R Lg s mid) :
    ((S.buf i = [] ∨ ¬ FlushAt Host.exe s) → Enabled (arch lib Call Spawn) i S) ∧
      ∀ S', Step (arch lib Call Spawn) i S S' → Lg S'.lib → ∃ l, S'.thr i = some { t with st := l } ∧
        (¬ lib s.pc → S'.view (arch lib Call Spawn) i = l.data.dmem) ∧
        EndIn R mid ⟨{ l.data with dmem := S'.view (arch lib Call Spawn) i }, l.pc⟩ ∧
        Keeps (fun q ↦ F q ∧ ¬ Call.own S'.lib q) (S.view (arch lib Call Spawn) i) (S'.view (arch lib Call Spawn) i) :=
  let h := can_step_buf hsys hsp ht htb hr hat hg hs
  ⟨h.1, fun S' hS hL ↦ let ⟨l, h1, h2, h3, h4, _⟩ := h.2 S' hS hL; ⟨l, h1, h2, h3, h4⟩⟩

open Classical in
/-- A step at no place of the library lands nothing at once. -/
theorem landed_nolib {l : MachineState} (hl : ¬ lib l.pc) (g : G) (es : List Ent) :
    (arch lib Call Spawn).landed l g es = [] :=
  List.filter_eq_nil_iff.mpr fun e _ ↦ by simp [arch, hl]

open Classical in
/-- A step at no place of the library buffers all its entries. -/
theorem held_nolib {l : MachineState} (hl : ¬ lib l.pc) (g : G) (es : List Ent) :
    (arch lib Call Spawn).held l g es = es :=
  List.filter_eq_self.mpr fun e _ ↦ by simp [arch, hl]

/-- **A step from a place that is none of the C library's leaves the library's state as it was**: an instruction
(`arch`'s step passes its own library state on), or a move that does not step (a sleep, a wake-up for no reason);
a futex call and a `pthread_create` stand at places of the library. -/
theorem step_lib_nolib (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) {S S' : Sys MachineState DataMem Ent G}
    {i : Nat} {t : Thr MachineState} (h : Step (arch lib Call Spawn) i S S') (ht : S.thr i = some t)
    (hl : ¬ lib t.st.pc) : S'.lib = S.lib := by
  have hmv : ∀ {d g' x}, Moves (arch lib Call Spawn) t.tb S.lib (t.st, d) g' x → g' = S.lib := fun hm ↦
    hm.2 (fun g' _ ↦ g' = S.lib) (by
      rcases hm.1 with ⟨hl', -⟩ | ⟨hl', hs⟩
      · exact absurd hl' hl
      · exact .inr ⟨hl', stepS.mono (fun _ _ _ _ _ _ ↦ rfl) hs⟩)
  have hns : t.st.pc ≠ Kraken.label! "syscall" := fun e ↦ hl (e ▸ hsys)
  have hwk : (arch lib Call Spawn).wake t.st = none := by simp [arch, hns]
  cases h with
  | @exec _ g l es ht' _ _ _ _ _ hm _ => rw [ht] at ht'; cases ht'; exact hmv hm
  | @execD _ g l es m ht' _ _ _ _ _ hm _ => rw [ht] at ht'; cases ht'; exact hmv hm
  | sleep => rfl
  | wake _ _ ht' _ _ hk => rw [ht] at ht'; cases ht'; rw [hwk] at hk; cases hk
  | spurious => rfl
  | @resume _ g l es m ht' _ _ hm _ => rw [ht] at ht'; cases ht'; exact hmv hm
  | spawn _ ht' _ _ _ hsp' => rw [ht] at ht'; cases ht'; exact absurd (hsp _ _ _ _ _ _ hsp'.1) hl

open Classical in
/-- **A library call's step meets its contract on the run's states**: thread `i`, running at a place of the C
library other than `syscall`, where no `pthread_create` starts, steps by a call whose contract, on its view and the
library's state, guarantees `Q`. After the step `Q` holds of the library's state and the thread's new state, whose
memory is the view after the step at every byte the library does not own after it. -/
theorem step_lib_post {S S' : Sys MachineState DataMem Ent G} {i : Nat} {t : Thr MachineState}
    (h : Step (arch lib Call Spawn) i S S') (ht : S.thr i = some t) (hr : t.mode = .run) (hl : lib t.st.pc)
    (hns : t.st.pc ≠ Kraken.label! "syscall")
    (hnsp : ∀ g' st' o, ¬ Spawn t.tb S.lib (view t.st (S.view (arch lib Call Spawn) i)) g' st' o)
    {Q : G → MachineState → Prop} (hc : Call.call t.tb S.lib (view t.st (S.view (arch lib Call Spawn) i)) Q) :
    ∃ l, S'.thr i = some { t with st := l } ∧ Q S'.lib l ∧
      ∀ q, ¬ Call.own S'.lib q → (S'.view (arch lib Call Spawn) i).get? q = l.data.dmem.get? q := by
  have hmem : S.buf i = [] → S.view (arch lib Call Spawn) i = S.mem := fun hb ↦ by
    simp [Sys.view, Arch.view, hb]
  have hwk : (arch lib Call Spawn).wake t.st = none := by simp [arch, hns]
  have hwt : (arch lib Call Spawn).wait t.st = none := by simp [arch, hns]
  -- a successor from the view `d`: `Q`, and the call's entries, which name distinct bytes and make its end
  have key : ∀ d, Call.call t.tb S.lib (view t.st d) Q → ∀ g' x, Moves (arch lib Call Spawn) t.tb S.lib (t.st, d) g' x →
      Q g' x.1 ∧ (arch lib Call Spawn).view d x.2 = x.1.data.dmem ∧ ((x.2.flatMap Ent.bytes).map Prod.fst).Nodup :=
    fun d hcd g' x hm ↦ hm.2 (fun g' x ↦ Q g' x.1 ∧ (arch lib Call Spawn).view d x.2 = x.1.data.dmem ∧
        ((x.2.flatMap Ent.bytes).map Prod.fst).Nodup)
      (.inl ⟨hl, Call.mono _ _ _ _ _ (fun _ _ hq _ _ hes ↦ ⟨hq, hes.1, by rw [List.map_flatMap]; exact hes.2.1⟩) hcd⟩)
  cases h with
  | @exec _ g l es ht' _ _ _ _ _ hm _ =>
    rw [ht] at ht'; cases ht'
    obtain ⟨hQ, h1, hnd⟩ := key _ hc _ _ hm
    refine ⟨l, by simp [Sys.set], hQ, fun q hq ↦ ?_⟩
    simp only [Sys.view, Sys.set, ite_true]
    unfold Arch.view Arch.landed Arch.held
    rw [flatten_push]
    rcases split_get _ h1 hnd q with h | ⟨-, hq'⟩
    · exact h
    · simp only [List.mem_map, List.mem_flatMap, List.mem_filter] at hq'
      obtain ⟨y, ⟨e, ⟨-, hn⟩, hy⟩, rfl⟩ := hq'
      exact absurd ((of_decide_eq_true hn).2.2 y hy) hq
  | @execD _ g l es m ht' _ _ _ hb _ hm hvw =>
    rw [ht] at ht'; cases ht'
    rw [hmem hb] at hc
    obtain ⟨hQ, h1, -⟩ := key _ hc _ _ hm
    have hE : (S.set i { t with st := l } m [] g).view (arch lib Call Spawn) i = l.data.dmem := by
      simp only [Sys.view, Sys.set, ite_true, List.flatten_nil]
      rw [← hvw, ← h1]
      rfl
    exact ⟨l, by simp [Sys.set], hQ, fun q _ ↦ by rw [hE]⟩
  | sleep ht' _ _ hw => rw [ht] at ht'; cases ht'; rw [hwt] at hw; cases hw
  | wake _ _ ht' _ _ hk => rw [ht] at ht'; cases ht'; rw [hwk] at hk; cases hk
  | spurious ht' hm => rw [ht] at ht'; cases ht'; rw [hr] at hm; cases hm
  | resume ht' hm => rw [ht] at ht'; cases ht'; rw [hr] at hm; cases hm
  | spawn _ ht' _ hb _ hsp' =>
    rw [ht] at ht'; cases ht'
    rw [hmem hb] at hnsp
    exact (hnsp _ _ _ hsp'.1).elim

/-! ## The run -/

/-- Thread `i` steps at `k`. -/
def IS (r : Run (arch lib Call Spawn)) (i k : Nat) : Prop :=
  r.who k = i ∧ Step (arch lib Call Spawn) i (r.s k) (r.s (k + 1))

/-- **Thread `i`'s step at `j` keeps the bytes of `F`**: on its view, and it adds no entry naming one to its
buffer. -/
def QuietAt (r : Run (arch lib Call Spawn)) (i : Nat) (F : BitVec 64 → Prop) (j : Nat) : Prop :=
  Keeps (fun q ↦ F q ∧ ¬ Call.own (r.s (j + 1)).lib q) ((r.s j).view (arch lib Call Spawn) i)
    ((r.s (j + 1)).view (arch lib Call Spawn) i) ∧
    ∀ e ∈ ((r.s (j + 1)).buf i).flatten, e ∈ ((r.s j).buf i).flatten ∨ ∀ y ∈ e.bytes, ¬ F y.1

/-- **Thread `i`'s steps from `a` up to `b` keep the bytes of `F`** (`QuietAt`). -/
def Quiet (r : Run (arch lib Call Spawn)) (i : Nat) (F : BitVec 64 → Prop) (a b : Nat) : Prop :=
  ∀ j, a ≤ j → j < b → IS r i j → QuietAt r i F j

theorem Quiet.next {r : Run (arch lib Call Spawn)} {i : Nat} {F : BitVec 64 → Prop} {a k : Nat}
    (h : Quiet r i F a k) (hk : IS r i k → QuietAt r i F k) :
    Quiet r i F a (k + 1) := fun j h1 h2 hj ↦ by
  rcases Nat.lt_or_ge j k with hjk | hjk
  · exact h j h1 hjk hj
  · obtain rfl : j = k := by omega
    exact hk hj

/-- A move that is not a step of thread `i` leaves it as it is and does not grow its buffer. -/
theorem not_step_keeps (r : Run (arch lib Call Spawn)) {i k : Nat} (hn : ¬ IS r i k) :
    size ((r.s (k + 1)).buf i) ≤ size ((r.s k).buf i) ∧
      ∀ t, (r.s k).thr i = some t → t.mode = .run → (r.s (k + 1)).thr i = some t := by
  rcases r.next k with hst | hfl | ⟨-, -, he⟩
  · by_cases hw : r.who k = i
    · exact absurd ⟨hw, hw ▸ hst⟩ hn
    · exact ⟨others_size hst hw, fun t ht hr ↦ (others_keep hst hw ht hr).1⟩
  · exact ⟨flush_size hfl, fun t ht _ ↦ by rw [flush_thr hfl]; exact ht⟩
  · rw [he]; exact ⟨Nat.le_refl _, fun t ht _ ↦ ht⟩

/-- Without steps of thread `i` its buffer does not grow. -/
theorem size_mono (r : Run (arch lib Call Spawn)) {i a : Nat} :
    ∀ e, (∀ j, a ≤ j → j < a + e → ¬ IS r i j) → size ((r.s (a + e)).buf i) ≤ size ((r.s a).buf i)
  | 0, _ => Nat.le_refl _
  | e + 1, h => Nat.le_trans (not_step_keeps r (h (a + e) (by omega) (by omega))).1
      (size_mono r e fun j h1 h2 ↦ h (j) h1 (by omega))

/-- **Thread `i` steps, or its buffer empties without a step of it** (`drains`). -/
theorem drain_wait (r : Run (arch lib Call Spawn)) (hfair : r.Fair) (i : Nat) :
    ∀ L n, size ((r.s n).buf i) ≤ L → (∃ k, n ≤ k ∧ IS r i k) ∨
      ∃ k, n ≤ k ∧ (r.s k).buf i = [] ∧ ∀ j, n ≤ j → j < k → ¬ IS r i j := by
  intro L
  induction L with
  | zero => intro n hn; exact .inr ⟨n, Nat.le_refl _, size_eq_zero (by omega), fun j h1 h2 ↦ by omega⟩
  | succ L ih =>
    intro n hn
    by_cases hb : (r.s n).buf i = []
    · exact .inr ⟨n, Nat.le_refl _, hb, fun j h1 h2 ↦ by omega⟩
    obtain ⟨k1, hk1, hb1, hpop⟩ := hfair.drains i n hb
    by_cases hst : ∃ j, n ≤ j ∧ j ≤ k1 ∧ IS r i j
    · obtain ⟨j, hj, -, h⟩ := hst
      exact .inl ⟨j, hj, h⟩
    · have hno : ∀ j, n ≤ j → j < n + (k1 - n) → ¬ IS r i j := fun j h1 h2 h ↦ hst ⟨j, h1, by omega, h⟩
      have h1 := size_mono r (a := n) (k1 - n) hno
      rw [show n + (k1 - n) = k1 by omega] at h1
      have h2 := pop_size (A := arch lib Call Spawn) hb1
      rw [← hpop] at h2
      rcases ih (k1 + 1) (by omega) with ⟨k, hk, h⟩ | ⟨k, hk, hbk, hnk⟩
      · exact .inl ⟨k, by omega, h⟩
      · refine .inr ⟨k, by omega, hbk, fun j hj1 hj2 h ↦ ?_⟩
        by_cases hj : j ≤ k1
        · exact hst ⟨j, hj1, hj, h⟩
        · exact hnk j (by omega) hj2 h

omit [Host] in
/-- **The thread stands at the end of a step** whose state `l` agrees but for memory with the end `m₁` of the step,
its view `d` related to `m₁`'s memory by `R`. -/
theorem at_end {t : Thr MachineState} {l : MachineState} {m₁ : MachineData} {d : DataMem} (hag : R m₁.dmem d)
    (heq : { l.data with dmem := d } = { m₁ with dmem := d }) : At R { t with st := l } d ⟨m₁, l.pc⟩ := by
  refine ⟨?_, hag⟩
  show (⟨{ l.data with dmem := d }, l.pc⟩ : MachineState) = ⟨{ m₁ with dmem := d }, l.pc⟩
  rw [heq]

/-- **A step within `R` of thread `i` is taken in the run**: in a fair run in which, from `n₀` on, every move but
thread `i`'s own steps keeps `R` on its view while thread `i`'s steps have kept the bytes of `F` (`Quiet`), thread `i`,
standing at `n` at the step, takes it at some `m`: up to `m` it stands where it stood, and after it its state is an
end of the step within `R`, its view that end's memory. -/
theorem run_step (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (r : Run (arch lib Call Spawn)) (hfair : r.Fair) (i : Nat) {tb : BitVec 64} {F : BitVec 64 → Prop}
    (htr : ∀ a b c, R a b → R b c → R a c) (n₀ : Nat)
    (hkeep : ∀ k, n₀ ≤ k → ¬ IS r i k → Quiet r i F n₀ k →
      R ((r.s k).view (arch lib Call Spawn) i) ((r.s (k + 1)).view (arch lib Call Spawn) i))
    (hg : ∀ k, n₀ ≤ k → Lg (r.s k).lib) {s : MachineState} {mid : MachineState → Prop}
    (hs : StepAt lib Call Spawn tb F R Lg s mid) :
    ∀ n t, n₀ ≤ n → Quiet r i F n₀ n → (r.s n).thr i = some t → t.tb = tb → t.mode = .run →
      At R t ((r.s n).view (arch lib Call Spawn) i) s →
      ∃ m, n ≤ m ∧ IS r i m ∧ Quiet r i F n₀ (m + 1) ∧ (r.s m).thr i = some t ∧
        At R t ((r.s m).view (arch lib Call Spawn) i) s ∧ ∃ l m₁, (r.s (m + 1)).thr i = some { t with st := l } ∧
        (¬ lib s.pc → (r.s (m + 1)).view (arch lib Call Spawn) i = l.data.dmem) ∧ mid ⟨m₁, l.pc⟩ ∧
        R m₁.dmem ((r.s (m + 1)).view (arch lib Call Spawn) i) ∧
        { l.data with dmem := (r.s (m + 1)).view (arch lib Call Spawn) i } =
          { m₁ with dmem := (r.s (m + 1)).view (arch lib Call Spawn) i } := by
  intro n t hn hq₀ ht htb hr hat
  -- a first moment at which thread `i` steps, or cannot with an empty buffer
  have hex : ∃ k, n ≤ k ∧ (IS r i k ∨ (¬ Enabled (arch lib Call Spawn) i (r.s k) ∧ (r.s k).buf i = [])) := by
    by_cases hany : ∃ k, n ≤ k ∧ IS r i k
    · obtain ⟨k, hk, h⟩ := hany; exact ⟨k, hk, .inl h⟩
    · have hnone : ∀ k, n ≤ k → ¬ IS r i k := fun k hk h ↦ hany ⟨k, hk, h⟩
      obtain ⟨ke, hke, hbe, -⟩ := (drain_wait r hfair i _ n (Nat.le_refl _)).resolve_left
        fun ⟨k, hk, h⟩ ↦ hnone k hk h
      obtain ⟨k, hk, hk'⟩ := hfair.threads i ke
      rcases hk' with h | h
      · exact absurd h (hnone k (by omega))
      · have hs0 := size_mono r (a := ke) (k - ke) fun j h1 _ ↦ hnone j (by omega)
        rw [show ke + (k - ke) = k by omega, hbe] at hs0
        exact ⟨k, by omega, .inr ⟨h, size_eq_zero (by simp [size] at hs0 ⊢; omega)⟩⟩
  obtain ⟨K, hK⟩ := hex
  obtain ⟨k, hk, hmin⟩ := exists_min (P := fun k ↦ n ≤ k ∧ (IS r i k ∨
    (¬ Enabled (arch lib Call Spawn) i (r.s k) ∧ (r.s k).buf i = []))) K K (Nat.le_refl _) hK
  -- up to `k` thread `i` stands where it stood
  have stay : ∀ e, n + e ≤ k → (r.s (n + e)).thr i = some t ∧
      At R t ((r.s (n + e)).view (arch lib Call Spawn) i) s ∧ Quiet r i F n₀ (n + e) := by
    intro e
    induction e with
    | zero => exact fun _ => ⟨ht, hat, hq₀⟩
    | succ e ihe =>
      intro hek
      obtain ⟨htj, hatj, hqj⟩ := ihe (by omega)
      have hnot : ¬ IS r i (n + e) := fun h ↦ hmin (n + e) (by omega) ⟨by omega, .inl h⟩
      exact ⟨(not_step_keeps r hnot).2 t htj hr, hatj.move htr (hkeep _ (by omega) hnot hqj),
        hqj.next fun h ↦ absurd h hnot⟩
  obtain ⟨htk, hatk, hqk⟩ := (show n + (k - n) = k by omega) ▸ stay (k - n) (by omega)
  obtain ⟨hen, hmv⟩ := can_step_buf hsys hsp htk htb hr hatk (hg k (by omega)) hs
  rcases hk.2 with hIS | ⟨hne, hbe⟩
  · obtain ⟨l, hl, hview, ⟨m₁, hm₁, hag₁, heq₁⟩, hkp, hbuf⟩ := hmv _ hIS.2 (hg _ (by omega))
    exact ⟨k, hk.1, hIS, hqk.next fun _ ↦ ⟨hkp, hbuf⟩, htk, hatk, l, m₁, hl, hview, hm₁, hag₁, heq₁⟩
  · exact absurd (hen (.inl hbe)) hne

/-- **A confined run of thread `i` is a run of it in the relation**: in a fair run in which, from `n₀` on, every move
but thread `i`'s own steps keeps `R` on its view while thread `i`'s steps have kept the bytes of `F` (`Quiet`),
thread `i`, standing at `n` where the run starts, reaches a state where the run ends, its steps having kept `F`. -/
theorem run_lift (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (r : Run (arch lib Call Spawn)) (hfair : r.Fair) (i : Nat) {tb : BitVec 64} {F : BitVec 64 → Prop}
    (htr : ∀ a b c, R a b → R b c → R a c) (n₀ : Nat)
    (hkeep : ∀ k, n₀ ≤ k → ¬ IS r i k → Quiet r i F n₀ k →
      R ((r.s k).view (arch lib Call Spawn) i) ((r.s (k + 1)).view (arch lib Call Spawn) i))
    (hg : ∀ k, n₀ ≤ k → Lg (r.s k).lib) {Q : MachineState → Prop} {s : MachineState}
    (h : Eventually (StepAt lib Call Spawn tb F R Lg) Q s) :
    ∀ n t, n₀ ≤ n → Quiet r i F n₀ n → (r.s n).thr i = some t → t.tb = tb → t.mode = .run →
      At R t ((r.s n).view (arch lib Call Spawn) i) s →
      ∃ k, n ≤ k ∧ Quiet r i F n₀ k ∧ ∃ t' s', (r.s k).thr i = some t' ∧ t'.tb = tb ∧ t'.mode = .run ∧ Q s' ∧
        At R t' ((r.s k).view (arch lib Call Spawn) i) s' := by
  induction h with
  | done s hq => exact fun n t _ hq₀ ht htb hr hat => ⟨n, Nat.le_refl n, hq₀, t, s, ht, htb, hr, hq, hat⟩
  | step s mid hs _ ih =>
    intro n t hn hq₀ ht htb hr hat
    obtain ⟨k, hk, -, hqk, -, -, l, m₁, hl, -, hm₁, hag₁, heq₁⟩ :=
      run_step hsys hsp r hfair i htr n₀ hkeep hg hs n t hn hq₀ ht htb hr hat
    obtain ⟨k', hk', rest⟩ := ih _ hm₁ (k + 1) _ (by omega) hqk hl htb hr (at_end hag₁ heq₁)
    exact ⟨k', by omega, rest⟩

/-! ## Reading atomically -/

omit [Host] in
/-- A run under one step relation is a run under a weaker one. -/
theorem eventually_rel {A B : MachineState → (MachineState → Prop) → Prop} (hAB : ∀ s P, A s P → B s P)
    {Q : MachineState → Prop} {s : MachineState} (h : Eventually A Q s) : Eventually B Q s := by
  induction h with
  | done s hq => exact .done s hq
  | step s mid hs _ ih => exact .step s mid (hAB _ _ hs) ih

omit [Host] in
/-- **The read spans of a checked effect tree hold only bytes of `Rd`.** -/
theorem allS_rd {Rd Wr : BitVec 64 → Prop} {P : MachineState → Prop} :
    ∀ (e : Effects) (rs ws : List (Std.Rco Kraken.AddressBound)), (∀ sp ∈ rs, Sym.SpanOk Rd sp) →
      e.AllAcc Rd Wr P → AllS (fun _ rs' _ ↦ ∀ sp ∈ rs', Sym.SpanOk Rd sp) e rs ws
  | .done _, _, _, hr, _ => hr
  | @Kraken.Effects.undefined _ _ _ cont, rs, ws, hr, h => fun v ↦ allS_rd (cont v) rs ws hr (h v)
  | .require_read_access sp cont, rs, ws, hr, h => allS_rd (cont ()) _ ws (fun sp' hsp ↦ by
      rcases List.mem_append.mp hsp with hsp | hsp
      · exact hr sp' hsp
      · simp only [List.mem_singleton] at hsp; subst hsp; exact h.1) h.2
  | .require_write_access _ cont, rs, ws, hr, h => allS_rd (cont ()) rs _ hr h.2
  | .require_exec_access _ cont, rs, ws, hr, h => allS_rd (cont ()) rs ws hr h
  | .unimplemented _, _, _, _, h => h.elim
  | .gp_unaligned .., _, _, _, h => h.elim
  | .divide_error, _, _, _, h => h.elim
  | .invalid_opcode, _, _, _, h => h.elim
  | .unaligned_sp _, _, _, _, h => h.elim
  | .nonmem_load .., _, _, _, h => h.elim
  | .nonmem_store .., _, _, _, h => h.elim
  | .nonmem_rmw .., _, _, _, h => h.elim

/-- **A confined instruction reads only bytes of `Rd`** (`Reads`). -/
theorem reads_rd {Rd Wr : BitVec 64 → Prop} {tb : BitVec 64} {g : G} {l : MachineState} {m : DataMem}
    {P : MachineState → Prop} (hl : ¬ lib l.pc) (h : Sym.step1Acc Rd Wr Host.exe (view l m) P) {q : BitVec 64}
    (hq : Reads lib Call tb g l m q) : Rd q := by
  rcases hq with ⟨hl', -⟩ | ⟨-, hq⟩
  · exact absurd hl' hl
  · refine Classical.byContradiction fun hn ↦ hq ?_
    exact stepS.mono (fun _ rs _ h sp hsp ha ↦ hn (h sp hsp q (mem_addrs ha).1 (mem_addrs ha).2))
      (allS_rd _ [] [] (fun _ h ↦ by cases h) h)

/-- **A confined step reads atomically** when `R` gives agreement on its footprint: it reads only bytes of `Rd`, on
which memories related by `R` agree. -/
theorem atomAt_of_acc {Rd Wr W : BitVec 64 → Prop} {tb : BitVec 64} (hA : ∀ d₁ d₂, R d₁ d₂ → Ag Rd Wr d₁ d₂)
    {s : MachineState} {P : MachineState → Prop} (hl : ¬ lib s.pc) (h : Sym.step1Acc Rd Wr Host.exe s P) :
    AtomAt lib Call tb W Rd R Lg s := by
  intro g d _ hd
  have hrd : ∀ q, Reads lib Call tb g s d q → Rd q := fun q hq ↦ by
    obtain ⟨m, pc⟩ := s
    exact reads_rd hl (step1Acc_frame (step1Acc_agree (d₂ := d) (hA _ _ hd) (step1Acc_frame h))) hq
  exact ⟨.inr fun q hq d₁ d₂ hR ↦ hA _ _ hR q (.inl (hrd q hq)), fun h' ↦ absurd h' hl, hrd⟩

/-- **A confined step is a step within `R` that reads atomically** (`stepAt_of_acc`, `atomAt_of_acc`). -/
theorem stepA_of_acc {Rd Wr F W : BitVec 64 → Prop} {wl : List (BitVec 64)} {tb : BitVec 64}
    (hA : ∀ d₁ d₂, R d₁ d₂ → Ag Rd Wr d₁ d₂)
    (hW : ∀ d₁ d₂ e₁ e₂, R d₁ d₂ → SameOutside d₁ e₁ Wr → SameOutside d₂ e₂ Wr → Ag Rd Wr e₁ e₂ → R e₁ e₂)
    (hwl : ∀ q, Wr q → q ∈ wl) (hF : ∀ q, F q → ¬ Wr q) {s : MachineState} {P : MachineState → Prop}
    (hl : ¬ lib s.pc) (h : Sym.step1Acc Rd Wr Host.exe s P) : StepA lib Call Spawn tb F W Rd R Lg s P :=
  ⟨stepAt_of_acc hA hW hwl hF hl h, atomAt_of_acc hA hl h⟩

/-- **Each step of a confined run off the library's places is a step within `R` that reads atomically**
(`eventually_stepAt`). -/
theorem eventually_stepA
    {Rd Wr F W : BitVec 64 → Prop} {wl : List (BitVec 64)} {tb : BitVec 64} (hA : ∀ d₁ d₂, R d₁ d₂ → Ag Rd Wr d₁ d₂)
    (hW : ∀ d₁ d₂ e₁ e₂, R d₁ d₂ → SameOutside d₁ e₁ Wr → SameOutside d₂ e₂ Wr → Ag Rd Wr e₁ e₂ → R e₁ e₂)
    (hwl : ∀ q, Wr q → q ∈ wl) (hF : ∀ q, F q → ¬ Wr q) {Q : MachineState → Prop} {s : MachineState}
    (h : Eventually (fun s P ↦ Sym.step1Acc Rd Wr Host.exe s P ∧ ¬ lib s.pc) Q s) :
    Eventually (StepA lib Call Spawn tb F W Rd R Lg) Q s :=
  Eventually.of_imp (fun _ _ hs ↦ stepA_of_acc hA hW hwl hF hs.2 hs.1) h

/-- **A step proved from every view that `R` reaches, in one piece, reading only `Rd`, is a step within `R` that
reads atomically** (`stepAt_any`). -/
theorem stepA_any {tb : BitVec 64} {F W Rd : BitVec 64 → Prop} {s : MachineState} {P : MachineState → Prop}
    (hl : ¬ lib s.pc)
    (h : ∀ d : DataMem, R s.data.dmem d → stepS Host.exe (view s d) fun st _ ws ↦
      (P st ∧ R st.data.dmem st.data.dmem ∧ Keeps F d st.data.dmem ∧ ∀ sp ∈ ws, ∀ a ∈ addrs sp, ¬ F a) ∧
        ∃ cs, Changed (ntAt s.pc) d st.data.dmem ws cs)
    (hone : ∀ d : DataMem, R s.data.dmem d → OnePiece lib s d)
    (hrd : ∀ (g : G) (d : DataMem), Lg g → R s.data.dmem d → ∀ q, Reads lib Call tb g s d q → Rd q) :
    StepA lib Call Spawn tb F W Rd R Lg s P :=
  ⟨stepAt_any hl h, fun g d hg hd ↦ ⟨.inl (hone d hd), fun h' ↦ absurd h' hl, hrd g d hg hd⟩⟩

/-- A larger `W` and `Rd`. -/
theorem AtomAt.mono {tb : BitVec 64} {W W' Rd Rd' : BitVec 64 → Prop} (hW : ∀ q, W q → W' q)
    (hRd : ∀ q, Rd q → Rd' q) {s : MachineState}
    (h : AtomAt lib Call tb W Rd R Lg s) : AtomAt lib Call tb W' Rd' R Lg s :=
  fun g d hg hd ↦ ⟨(h g d hg hd).1, fun hl q hq hm ↦ hW q ((h g d hg hd).2.1 hl q hq hm),
    fun q hq ↦ hRd q ((h g d hg hd).2.2 q hq)⟩

end

end ProverAsm.Threads.Lift
