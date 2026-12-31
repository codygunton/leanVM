import ProverX64V3Clmul.Runtime.Threads.ReadFrame
import Elf.X64.Sym.AccFrame
import ProverX64V3Clmul.Runtime.Threads.Spans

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
  that step, its view after it the step's end memory (a library call's group of entries exists, `libEntries_of`);
- `run_lift`: in a fair run in which, from `n₀` on and while the thread's steps have kept `F`, every move but the
  thread's own steps keeps `R` on its view (the other threads' steps and flushes, and its own flushes), the thread
  reaches the end of its run: `drains` empties its buffer before a draining step, and weak fairness gives it its steps.
-/

namespace ProverAsm.Threads.Lift

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64

theorem _root_.NativeRustcX64.Ag.trans {Rd Wr : BitVec 64 → Prop} {d₁ d₂ d₃ : DataMem} (h₁ : Ag Rd Wr d₁ d₂)
    (h₂ : Ag Rd Wr d₂ d₃) : Ag Rd Wr d₁ d₃ :=
  fun q hq => (h₁ q hq).trans (h₂ q hq)

/-! ## Moves of the other threads, and flushes -/

section
variable {L M B : Type} {A : Arch L M B}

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
theorem others_keep {S S' : Sys L M B} {i j : Nat} {t : Thr L} (hs : Step A j S S') (hji : j ≠ i)
    (ht : S.thr i = some t) (hr : t.mode = .run) : S'.thr i = some t ∧ S'.buf i = S.buf i := by
  have hij : i ≠ j := fun h => hji h.symm
  cases hs with
  | exec => simp [Sys.set, hij, ht]
  | execD => simp [Sys.set, hij, ht]
  | sleep => simp [Sys.set, hij, ht]
  | spurious => simp [Sys.set, hij, ht]
  | resume => simp [Sys.set, hij, ht]
  | wake W _ _ _ _ _ _ hW _ =>
    by_cases hw : W i
    · obtain ⟨t', ht', hm⟩ := hW i hw
      rw [ht] at ht'; cases ht'; rw [hr] at hm; cases hm
    · simp [hij, hw, ht]
  | spawn jj _ _ _ hj _ =>
    have hi : i ≠ jj := by intro e; subst e; rw [ht] at hj; cases hj
    simp [hij, hi, ht]

/-- A step of another thread does not grow a buffer. -/
theorem others_size {S S' : Sys L M B} {i j : Nat} (hs : Step A j S S') (hji : j ≠ i) :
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
theorem flush_thr {S S' : Sys L M B} {j : Nat} (h : Flush A j S S') : S'.thr = S.thr := by
  cases h with
  | head => unfold Sys.pop; split <;> rfl
  | pass => rfl

/-- **The oldest entry reaching memory shrinks the buffer.** -/
theorem pop_size {S : Sys L M B} {i : Nat} (h : S.buf i ≠ []) : size ((S.pop A i).buf i) < size (S.buf i) := by
  unfold Sys.pop
  split <;> (rename_i hb) <;> simp_all [size] <;> omega

/-- A flush does not grow a buffer. -/
theorem flush_size {S S' : Sys L M B} {i j : Nat} (h : Flush A j S S') : size (S'.buf i) ≤ size (S.buf i) := by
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
variable [Host] (lib : Int64 → Prop) (Call : LibCalls)
  (Spawn : BitVec 64 → MachineState → MachineState → Option (Thr MachineState) → Prop)
  {R : DataMem → DataMem → Prop}

/-- The memory `d'` holds the bytes of `F` as `d` does. -/
def Keeps (F : BitVec 64 → Prop) (d d' : DataMem) : Prop := ∀ q, F q → d'.get? q = d.get? q

/-- **An end of a step within `R`**: `st` is an end `m₁` of the step but for memory, with `m₁`'s memory related to
`st`'s by `R`. -/
def EndIn (R : DataMem → DataMem → Prop) (P : MachineState → Prop) (st : MachineState) : Prop :=
  ∃ m₁, P ⟨m₁, st.pc⟩ ∧ R m₁.dmem st.data.dmem ∧ st.data = { m₁ with dmem := st.data.dmem }

/-- **A step within the rely `R`** of the thread whose block is at `tb`, which writes no byte of `F`: from every view
`d` that its own memory relates to by `R`, it steps to ends within `R` (`EndIn`) whose memory holds `F` as `d` does,
and none of its writes (an instruction's write spans, a library call's footprint) is a byte of `F`, so none of its
entries is (`can_step`). The step is
- an instruction, at no place of the C library, with its entries (`Changed`);
- or a call of the C library by its contract (`Call`), neither the `syscall` nor a `pthread_create` nor an
  allocation, that writes no byte the library keeps in the view (so all its entries join the buffer): the call
  returns (an end at which every guarantee of it holds), the bytes it may write are listed, and every post that its
  ends within `R` meet, it guarantees. -/
def StepAt (tb : BitVec 64) (F : BitVec 64 → Prop) (R : DataMem → DataMem → Prop) (s : MachineState)
    (P : MachineState → Prop) : Prop :=
  (¬ lib s.pc ∧ ∀ d : DataMem, R s.data.dmem d → stepS Host.exe (view s d) fun st _ ws ↦
    (EndIn R P st ∧ Keeps F d st.data.dmem ∧ ∀ sp ∈ ws, ∀ a ∈ addrs sp, ¬ F a) ∧
      ∃ cs, Changed (ntAt s.pc) d st.data.dmem ws cs) ∨
  (lib s.pc ∧ s.pc ≠ Kraken.label! "syscall" ∧ ¬ AllocPc s.pc ∧ ∀ d : DataMem, R s.data.dmem d →
    (∀ st' o, ¬ Spawn tb (view s d) st' o) ∧ (∀ q, Call.wr tb (view s d) q → ¬ F q) ∧
      (∀ q, Call.wr tb (view s d) q → ¬ Call.mem d q) ∧ (∃ st', ∀ Q, Call.call tb (view s d) Q → Q st') ∧
    (∃ wl : List (BitVec 64), ∀ q, Call.wr tb (view s d) q → q ∈ wl) ∧
    ∀ Q : MachineState → Prop, (∀ st, EndIn R P st → Keeps (fun q ↦ F q ∨ Call.mem d q) d st.data.dmem → Q st) →
      Call.call tb (view s d) Q)

/-- The thread `t` stands, at its view `d`, where the run's state `s` stands, `s`'s memory related to `d` by `R`. -/
def At (R : DataMem → DataMem → Prop) (t : Thr MachineState) (d : DataMem) (s : MachineState) : Prop :=
  view t.st d = view s d ∧ R s.data.dmem d

/-- **A step within `R` reads atomically, and its library call writes within `W`**: from every view `d` that its own
memory relates to by `R`, it reads in one piece (`OnePiece`), or reads only bytes on which any two memories related by
`R` agree, so the others, keeping `R`, change none of them while it runs; and a library call writes, outside the
library's own memory, only bytes of `W`, which the others must not read while it runs. These are `Atomic`'s two
clauses for the step, as far as the thread's own code gives them. And the step reads only bytes of `Rd` (`Reads`),
which tells the other threads which of their bytes it may read. -/
def AtomAt (tb : BitVec 64) (W Rd : BitVec 64 → Prop) (R : DataMem → DataMem → Prop) (s : MachineState) : Prop :=
  ∀ d : DataMem, R s.data.dmem d →
    (OnePiece lib s d ∨ ∀ q, Reads lib Call tb s d q → ∀ d₁ d₂, R d₁ d₂ → d₁.get? q = d₂.get? q) ∧
      (lib s.pc → ∀ q, Call.wr tb (view s d) q → ¬ Call.mem d q → W q) ∧ ∀ q, Reads lib Call tb s d q → Rd q

/-- **A step within `R` that reads atomically, only bytes of `Rd`** (`StepAt` and `AtomAt`). -/
def StepA (tb : BitVec 64) (F W Rd : BitVec 64 → Prop) (R : DataMem → DataMem → Prop) (s : MachineState)
    (P : MachineState → Prop) : Prop :=
  StepAt lib Call Spawn tb F R s P ∧ AtomAt lib Call tb W Rd R s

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
    (hl : ¬ lib s.pc) (h : Sym.step1Acc Rd Wr Host.exe s P) : StepAt lib Call Spawn tb F R s P := by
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

/-- **Each step of a confined run is a step within `R`**, the C library's places holding none of the program's
code: a step there is no step. -/
theorem eventually_stepAt (hlib : ∀ pc, lib pc → Host.exe.directivesAtAddress pc = [])
    {Rd Wr F : BitVec 64 → Prop} {wl : List (BitVec 64)} {tb : BitVec 64} (hA : ∀ d₁ d₂, R d₁ d₂ → Ag Rd Wr d₁ d₂)
    (hW : ∀ d₁ d₂ e₁ e₂, R d₁ d₂ → SameOutside d₁ e₁ Wr → SameOutside d₂ e₂ Wr → Ag Rd Wr e₁ e₂ → R e₁ e₂)
    (hwl : ∀ q, Wr q → q ∈ wl) (hF : ∀ q, F q → ¬ Wr q) {Q : MachineState → Prop} {s : MachineState}
    (h : Eventually (Sym.step1Acc Rd Wr Host.exe) Q s) : Eventually (StepAt lib Call Spawn tb F R) Q s := by
  induction h with
  | done s hq => exact .done s hq
  | step s mid hs _ ih =>
    by_cases hl : lib s.pc
    · unfold Sym.step1Acc Executable.step at hs
      rw [hlib _ hl] at hs
      exact ih s hs
    · exact .step s mid (stepAt_of_acc hA hW hwl hF hl hs) ih

/-- **A step proved from every view that `R` reaches is a step within `R`**, its end being its own. -/
theorem stepAt_any {tb : BitVec 64} {F : BitVec 64 → Prop} {s : MachineState} {P : MachineState → Prop}
    (hl : ¬ lib s.pc)
    (h : ∀ d : DataMem, R s.data.dmem d → stepS Host.exe (view s d) fun st _ ws ↦
      (P st ∧ R st.data.dmem st.data.dmem ∧ Keeps F d st.data.dmem ∧ ∀ sp ∈ ws, ∀ a ∈ addrs sp, ¬ F a) ∧
        ∃ cs, Changed (ntAt s.pc) d st.data.dmem ws cs) :
    StepAt lib Call Spawn tb F R s P :=
  .inl ⟨hl, fun d hd => stepS.mono (fun st _ _ ⟨⟨hP, hR, hk, hw⟩, hc⟩ ↦ ⟨⟨⟨st.data, hP, hR, rfl⟩, hk, hw⟩, hc⟩)
    (h d hd)⟩

omit [Host] in
/-- A step's group joining the buffer: the view is the old one with the group applied. -/
theorem view_push {L M B : Type} {A : Arch L M B} (m : M) (b : List (List B)) (es : List B) :
    A.view m (if es.isEmpty then b else b ++ [es]).flatten = A.view (A.view m b.flatten) es := by
  unfold Arch.view
  split
  · rename_i h; rw [List.isEmpty_iff.mp h]; rfl
  · rw [List.flatten_append, List.foldl_append]; simp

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
empty or the step does not drain, and every step of it is an end of the step within `R`, its view the end's memory,
which holds the bytes of `F` as the view before it did; the entries it adds to its buffer name no byte of `F`. -/
theorem can_step_buf (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb st st' o, Spawn tb st st' o → lib st.pc)
    {S : Sys MachineState DataMem Ent} {i : Nat} {t : Thr MachineState} {s : MachineState} {tb : BitVec 64}
    {F : BitVec 64 → Prop} {mid : MachineState → Prop} (ht : S.thr i = some t) (htb : t.tb = tb)
    (hr : t.mode = .run) (hat : At R t (S.view (arch lib Call Spawn) i) s) (hs : StepAt lib Call Spawn tb F R s mid) :
    ((S.buf i = [] ∨ ¬ FlushAt Host.exe s) → Enabled (arch lib Call Spawn) i S) ∧
      ∀ S', Step (arch lib Call Spawn) i S S' → ∃ l, S'.thr i = some { t with st := l } ∧
        S'.view (arch lib Call Spawn) i = l.data.dmem ∧ EndIn R mid l ∧
        Keeps F (S.view (arch lib Call Spawn) i) l.data.dmem ∧
        ∀ e ∈ (S'.buf i).flatten, e ∈ (S.buf i).flatten ∨ ∀ y ∈ e.bytes, ¬ F y.1 := by
  subst htb
  obtain ⟨hv, hag⟩ := hat
  have hpc : t.st.pc = s.pc := congrArg (·.pc) hv
  have hregs : t.st.data.regs = s.data.regs := by
    have := congrArg (fun x : MachineState ↦ x.data.regs) hv
    exact this
  have hns : t.st.pc ≠ Kraken.label! "syscall" := by
    rw [hpc]
    rcases hs with ⟨hl, -⟩ | ⟨-, hn, -⟩
    · exact fun e => hl (e ▸ hsys)
    · exact hn
  have hwk : (arch lib Call Spawn).wake t.st = none := by simp [arch, hns]
  have hwt : (arch lib Call Spawn).wait t.st = none := by simp [arch, hns]
  have hfl : FlushAt Host.exe t.st ↔ FlushAt Host.exe s := by simp only [FlushAt, InstrAt, hpc, hregs]
  have hdir : (arch lib Call Spawn).direct t.st ↔ FlushAt Host.exe s := by
    show FlushAt Host.exe t.st ∨ t.st.pc = Kraken.label! "syscall" ↔ _
    exact ⟨fun h ↦ h.elim hfl.1 fun h ↦ absurd h hns, fun h ↦ .inl (hfl.2 h)⟩
  -- No step of it is an allocation, so it takes nothing from the library.
  have hng : ∀ l' m e, ¬ (arch lib Call Spawn).gives t.st l' m e := by
    rintro l' m e ⟨hl', hal, -⟩
    rcases hs with ⟨hl, -⟩ | ⟨-, -, hna, -⟩
    · exact hl (hpc ▸ hl')
    · exact hna (hpc ▸ hal)
  -- What a successor from a view `d` at which the thread stands gives.
  let Goal : DataMem → MachineState × List Ent → Prop := fun d x ↦
    (arch lib Call Spawn).view d x.2 = x.1.data.dmem ∧ EndIn R mid x.1 ∧ Keeps F d x.1.data.dmem ∧
      (∀ e ∈ x.2, ∀ y ∈ e.bytes, ¬ F y.1) ∧ ∀ e ∈ x.2, (arch lib Call Spawn).now t.st d e = false
  have key : ∀ d, view t.st d = view s d → R s.data.dmem d → ∀ Q : MachineState × List Ent → Prop,
      (∀ x, Goal d x → Q x) → (arch lib Call Spawn).step t.tb (t.st, d) Q := by
    intro d hv' hR Q hQ
    rcases hs with ⟨hl, hs⟩ | ⟨hl, -, -, hs⟩
    · refine .inr ⟨fun h ↦ hl (hpc ▸ h), ?_⟩
      have hnow : ∀ e : Ent, (arch lib Call Spawn).now t.st d e = false := fun e ↦
        decide_eq_false fun h ↦ hl (hpc ▸ h.1)
      show stepS Host.exe (view t.st d) fun st _ ws ↦ ∀ cs, Changed (ntAt t.st.pc) d st.data.dmem ws cs →
        Q (st, (if sfAt t.st.pc then [fenceEnt] else []) ++ entriesOf (ntAt t.st.pc) ws st.data.dmem ++ cs)
      rw [hv', hpc]
      exact stepS.mono (fun st _ ws ⟨⟨he, hk, hw⟩, _⟩ cs hcs ↦ hQ _ ⟨view_entries hcs _, he, hk,
        entries_off hcs hk hw, fun e _ ↦ hnow e⟩) (hs d hR)
    · refine .inl ⟨hpc ▸ hl, ?_⟩
      show Call.call t.tb (view t.st d) fun st ↦
        ∀ es, LibEntries d st.data.dmem (Call.wr t.tb (view t.st d)) (Call.fenced t.tb (view t.st d)) es →
          Q (st, es)
      rw [hv']
      obtain ⟨-, hwF, hwM, -, -, hcall⟩ := hs d hR
      refine hcall _ fun st he hk es hes ↦ hQ _ ⟨hes.1, he, fun q hq ↦ hk q (.inl hq), fun e he' y hy hF ↦ ?_,
        fun e he' ↦ ?_⟩
      · obtain ⟨a, v, f, rfl, hw | hne⟩ := hes.2.2 e he'
        · simp only [List.mem_singleton] at hy; subst hy; exact hwF a hw hF
        · simp only [List.mem_singleton] at hy; subst hy; exact hne (hk a (.inl hF)).symm
      · obtain ⟨a, v, f, rfl, hw | hne⟩ := hes.2.2 e he'
        · exact decide_eq_false fun ⟨_, _, h⟩ ↦ hwM a hw (h _ (List.mem_singleton_self _))
        · exact decide_eq_false fun ⟨_, _, h⟩ ↦ hne (hk a (.inr (h _ (List.mem_singleton_self _)))).symm
  -- Every successor is an end of the step.
  have succ : ∀ d, view t.st d = view s d → R s.data.dmem d → ∀ x,
      Moves (arch lib Call Spawn) t.tb (t.st, d) x → Goal d x :=
    fun d hv' hR x hm ↦ hm.2 _ (key d hv' hR _ fun _ h ↦ h)
  -- A successor exists.
  have moves : ∀ d, view t.st d = view s d → R s.data.dmem d → ∃ x, Moves (arch lib Call Spawn) t.tb (t.st, d) x := by
    intro d hv' hR
    rcases hs with ⟨hl, hs⟩ | ⟨hl, -, -, hs⟩
    · obtain ⟨st0, rs0, ws0, ⟨-, cs0, hcs0⟩, hall⟩ := AllS.leaf _ _ _ (hs d hR)
      refine ⟨(st0, (if sfAt s.pc then [fenceEnt] else []) ++ entriesOf (ntAt s.pc) ws0 st0.data.dmem ++ cs0),
        key d hv' hR _ fun _ _ ↦ trivial, fun P hP ↦ ?_⟩
      rcases hP with ⟨hl', -⟩ | ⟨-, hP⟩
      · exact absurd (show lib s.pc from hpc ▸ hl') hl
      · have hP' : stepS Host.exe (view t.st d) fun st _ ws ↦ ∀ cs, Changed (ntAt t.st.pc) d st.data.dmem ws cs →
            P (st, (if sfAt t.st.pc then [fenceEnt] else []) ++ entriesOf (ntAt t.st.pc) ws st.data.dmem ++ cs) := hP
        rw [hv', hpc] at hP'
        exact hall _ hP' cs0 hcs0
    · obtain ⟨-, -, -, ⟨st0, hleaf⟩, ⟨wl, hwl⟩, hcall⟩ := hs d hR
      have hso : SameOutside d st0.data.dmem (Call.wr t.tb (view s d)) :=
        (hleaf _ (Call.frame _ _ _ (hcall (fun _ ↦ True) fun _ _ _ ↦ trivial))).2
      obtain ⟨es, hes⟩ := libEntries_of (W := Call.wr t.tb (view s d)) (m := d) (m' := st0.data.dmem) (wl := wl)
        fun a hne ↦ hwl a (Classical.byContradiction fun hw ↦ hne (hso a hw).symm)
      refine ⟨(st0, es), key d hv' hR _ fun _ _ ↦ trivial, fun P hP ↦ ?_⟩
      rcases hP with ⟨-, hP⟩ | ⟨hl', -⟩
      · rw [hv'] at hP
        exact hleaf _ hP es hes
      · exact absurd (show lib t.st.pc from hpc ▸ hl) hl'
  have hmem : S.buf i = [] → S.view (arch lib Call Spawn) i = S.mem := fun hb ↦ by
    simp [Sys.view, Arch.view, hb]
  refine ⟨fun hcase ↦ ?_, fun S' h' ↦ ?_⟩
  · by_cases hFl : FlushAt Host.exe s
    · have hb : S.buf i = [] := hcase.resolve_right (not_not_intro hFl)
      rw [hmem hb] at hv hag
      obtain ⟨⟨l, es⟩, hm⟩ := moves _ hv hag
      exact ⟨t, ht, fun a e => (by rw [hr] at e; cases e), _,
        .execD ht hr hwk (fun a v e => (by rw [hwt] at e; cases e)) hb (hdir.2 hFl) hm rfl⟩
    · obtain ⟨⟨l, es⟩, hm⟩ := moves _ hv hag
      exact ⟨t, ht, fun a e => (by rw [hr] at e; cases e), _,
        .exec ht hr hwk hwt trivial (fun h ↦ hFl (hdir.1 h)) hm fun _ _ _ _ ↦ hng _ _ _⟩
  · cases h' with
    | @exec _ l es ht' _ _ _ _ _ hm _ =>
      rw [ht] at ht'; cases ht'
      obtain ⟨h1, h2, h3, h4, h5⟩ := succ _ hv hag _ hm
      have hland : (arch lib Call Spawn).landed t.st (S.view (arch lib Call Spawn) i) es = [] :=
        List.filter_eq_nil_iff.mpr fun e he ↦ by simp [h5 e he]
      have hheld : (arch lib Call Spawn).held t.st (S.view (arch lib Call Spawn) i) es = es :=
        List.filter_eq_self.mpr fun e he ↦ by simp [h5 e he]
      have hv0 : (arch lib Call Spawn).view S.mem [] = S.mem := rfl
      rw [hland, hheld, hv0]
      refine ⟨_, by simp [Sys.set], ?_, h2, h3, fun e he ↦ ?_⟩
      · simp only [Sys.view, Sys.set, ite_true]
        rw [view_push]
        exact h1
      · simp only [Sys.set, ite_true] at he
        split at he
        · exact .inl he
        · rw [List.flatten_append, List.mem_append] at he
          rcases he with he | he
          · exact .inl he
          · exact .inr (h4 e (by simpa using he))
    | execD ht' _ _ _ hb _ hm hvw =>
      rw [ht] at ht'; cases ht'
      have hm' := hmem hb
      rw [hm'] at hv hag
      obtain ⟨h1, h2, h3, -⟩ := succ _ hv hag _ hm
      refine ⟨_, by simp [Sys.set], ?_, h2, by rw [hm']; exact h3, fun e he ↦ by simp [Sys.set] at he⟩
      simp only [Sys.view, Sys.set, ite_true, List.flatten_nil]
      rw [← hvw, ← h1]
      rfl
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
      rcases hs with ⟨hl, -⟩ | ⟨-, -, -, hs⟩
      · have h := hsp _ _ _ _ hsp'.1
        exact absurd (show lib s.pc from hpc ▸ (show lib t.st.pc from h)) hl
      · have hm' := hmem hb
        rw [hm'] at hv hag
        exact ((hs _ hag).1 _ _ (hv ▸ hsp'.1)).elim

/-- **A thread at a step within `R` can step, and each step of it is that step** (`can_step_buf` without the
buffer). -/
theorem can_step (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb st st' o, Spawn tb st st' o → lib st.pc)
    {S : Sys MachineState DataMem Ent} {i : Nat} {t : Thr MachineState} {s : MachineState} {tb : BitVec 64}
    {F : BitVec 64 → Prop} {mid : MachineState → Prop} (ht : S.thr i = some t) (htb : t.tb = tb)
    (hr : t.mode = .run) (hat : At R t (S.view (arch lib Call Spawn) i) s) (hs : StepAt lib Call Spawn tb F R s mid) :
    ((S.buf i = [] ∨ ¬ FlushAt Host.exe s) → Enabled (arch lib Call Spawn) i S) ∧
      ∀ S', Step (arch lib Call Spawn) i S S' → ∃ l, S'.thr i = some { t with st := l } ∧
        S'.view (arch lib Call Spawn) i = l.data.dmem ∧ EndIn R mid l ∧
        Keeps F (S.view (arch lib Call Spawn) i) l.data.dmem :=
  let h := can_step_buf hsys hsp ht htb hr hat hs
  ⟨h.1, fun S' hS ↦ let ⟨l, h1, h2, h3, h4, _⟩ := h.2 S' hS; ⟨l, h1, h2, h3, h4⟩⟩

open Classical in
/-- A step at no place of the library lands nothing at once. -/
theorem landed_nolib {l : MachineState} (hl : ¬ lib l.pc) (m : DataMem) (es : List Ent) :
    (arch lib Call Spawn).landed l m es = [] :=
  List.filter_eq_nil_iff.mpr fun e _ ↦ by simp [arch, hl]

open Classical in
/-- A step at no place of the library buffers all its entries. -/
theorem held_nolib {l : MachineState} (hl : ¬ lib l.pc) (m : DataMem) (es : List Ent) :
    (arch lib Call Spawn).held l m es = es :=
  List.filter_eq_self.mpr fun e _ ↦ by simp [arch, hl]

/-! ## The run -/

/-- Thread `i` steps at `k`. -/
def IS (r : Run (arch lib Call Spawn)) (i k : Nat) : Prop :=
  r.who k = i ∧ Step (arch lib Call Spawn) i (r.s k) (r.s (k + 1))

/-- **Thread `i`'s step at `j` keeps the bytes of `F`**: on its view, and it adds no entry naming one to its
buffer. -/
def QuietAt (r : Run (arch lib Call Spawn)) (i : Nat) (F : BitVec 64 → Prop) (j : Nat) : Prop :=
  Keeps F ((r.s j).view (arch lib Call Spawn) i) ((r.s (j + 1)).view (arch lib Call Spawn) i) ∧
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

/-- **A step within `R` of thread `i` is taken in the run**: in a fair run in which, from `n₀` on, every move but
thread `i`'s own steps keeps `R` on its view while thread `i`'s steps have kept the bytes of `F` (`Quiet`), thread `i`,
standing at `n` at the step, takes it at some `m`: up to `m` it stands where it stood, and after it its state is an
end of the step within `R`, its view that end's memory. -/
theorem run_step (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb st st' o, Spawn tb st st' o → lib st.pc)
    (r : Run (arch lib Call Spawn)) (hfair : r.Fair) (i : Nat) {tb : BitVec 64} {F : BitVec 64 → Prop}
    (htr : ∀ a b c, R a b → R b c → R a c) (n₀ : Nat)
    (hkeep : ∀ k, n₀ ≤ k → ¬ IS r i k → Quiet r i F n₀ k →
      R ((r.s k).view (arch lib Call Spawn) i) ((r.s (k + 1)).view (arch lib Call Spawn) i))
    {s : MachineState} {mid : MachineState → Prop} (hs : StepAt lib Call Spawn tb F R s mid) :
    ∀ n t, n₀ ≤ n → Quiet r i F n₀ n → (r.s n).thr i = some t → t.tb = tb → t.mode = .run →
      At R t ((r.s n).view (arch lib Call Spawn) i) s →
      ∃ m, n ≤ m ∧ IS r i m ∧ Quiet r i F n₀ (m + 1) ∧ (r.s m).thr i = some t ∧
        At R t ((r.s m).view (arch lib Call Spawn) i) s ∧ ∃ l m₁, (r.s (m + 1)).thr i = some { t with st := l } ∧
        (r.s (m + 1)).view (arch lib Call Spawn) i = l.data.dmem ∧ mid ⟨m₁, l.pc⟩ ∧ R m₁.dmem l.data.dmem ∧
        l.data = { m₁ with dmem := l.data.dmem } := by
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
  obtain ⟨hen, hmv⟩ := can_step_buf hsys hsp htk htb hr hatk hs
  rcases hk.2 with hIS | ⟨hne, hbe⟩
  · obtain ⟨l, hl, hview, ⟨m₁, hm₁, hag₁, heq₁⟩, hkp, hbuf⟩ := hmv _ hIS.2
    exact ⟨k, hk.1, hIS, hqk.next fun _ ↦ ⟨hview ▸ hkp, hbuf⟩, htk, hatk, l, m₁, hl, hview, hm₁, hag₁, heq₁⟩
  · exact absurd (hen (.inl hbe)) hne

/-- **A confined run of thread `i` is a run of it in the relation**: in a fair run in which, from `n₀` on, every move
but thread `i`'s own steps keeps `R` on its view while thread `i`'s steps have kept the bytes of `F` (`Quiet`),
thread `i`, standing at `n` where the run starts, reaches a state where the run ends, its steps having kept `F`. -/
theorem run_lift (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb st st' o, Spawn tb st st' o → lib st.pc)
    (r : Run (arch lib Call Spawn)) (hfair : r.Fair) (i : Nat) {tb : BitVec 64} {F : BitVec 64 → Prop}
    (htr : ∀ a b c, R a b → R b c → R a c) (n₀ : Nat)
    (hkeep : ∀ k, n₀ ≤ k → ¬ IS r i k → Quiet r i F n₀ k →
      R ((r.s k).view (arch lib Call Spawn) i) ((r.s (k + 1)).view (arch lib Call Spawn) i))
    {Q : MachineState → Prop} {s : MachineState} (h : Eventually (StepAt lib Call Spawn tb F R) Q s) :
    ∀ n t, n₀ ≤ n → Quiet r i F n₀ n → (r.s n).thr i = some t → t.tb = tb → t.mode = .run →
      At R t ((r.s n).view (arch lib Call Spawn) i) s →
      ∃ k, n ≤ k ∧ Quiet r i F n₀ k ∧ ∃ t' s', (r.s k).thr i = some t' ∧ t'.tb = tb ∧ t'.mode = .run ∧ Q s' ∧
        At R t' ((r.s k).view (arch lib Call Spawn) i) s' := by
  induction h with
  | done s hq => exact fun n t _ hq₀ ht htb hr hat => ⟨n, Nat.le_refl n, hq₀, t, s, ht, htb, hr, hq, hat⟩
  | step s mid hs _ ih =>
    intro n t hn hq₀ ht htb hr hat
    obtain ⟨k, hk, -, hqk, -, -, l, m₁, hl, hview, hm₁, hag₁, heq₁⟩ :=
      run_step hsys hsp r hfair i htr n₀ hkeep hs n t hn hq₀ ht htb hr hat
    have hat' : At R { t with st := l } ((r.s (k + 1)).view (arch lib Call Spawn) i) ⟨m₁, l.pc⟩ := by
      rw [hview]
      refine ⟨?_, hag₁⟩
      show (⟨{ l.data with dmem := l.data.dmem }, l.pc⟩ : MachineState) = ⟨{ m₁ with dmem := l.data.dmem }, l.pc⟩
      rw [← heq₁]
    obtain ⟨k', hk', rest⟩ := ih _ hm₁ (k + 1) _ (by omega) hqk hl htb hr hat'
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
theorem reads_rd {Rd Wr : BitVec 64 → Prop} {tb : BitVec 64} {l : MachineState} {m : DataMem}
    {P : MachineState → Prop} (hl : ¬ lib l.pc) (h : Sym.step1Acc Rd Wr Host.exe (view l m) P) {q : BitVec 64}
    (hq : Reads lib Call tb l m q) : Rd q := by
  rcases hq with ⟨hl', -⟩ | ⟨-, hq⟩
  · exact absurd hl' hl
  · refine Classical.byContradiction fun hn ↦ hq ?_
    exact stepS.mono (fun _ rs _ h sp hsp ha ↦ hn (h sp hsp q (mem_addrs ha).1 (mem_addrs ha).2))
      (allS_rd _ [] [] (fun _ h ↦ by cases h) h)

/-- **A confined step reads atomically** when `R` gives agreement on its footprint: it reads only bytes of `Rd`, on
which memories related by `R` agree. -/
theorem atomAt_of_acc {Rd Wr W : BitVec 64 → Prop} {tb : BitVec 64} (hA : ∀ d₁ d₂, R d₁ d₂ → Ag Rd Wr d₁ d₂)
    {s : MachineState} {P : MachineState → Prop} (hl : ¬ lib s.pc) (h : Sym.step1Acc Rd Wr Host.exe s P) :
    AtomAt lib Call tb W Rd R s := by
  intro d hd
  have hrd : ∀ q, Reads lib Call tb s d q → Rd q := fun q hq ↦ by
    obtain ⟨m, pc⟩ := s
    exact reads_rd hl (step1Acc_frame (step1Acc_agree (d₂ := d) (hA _ _ hd) (step1Acc_frame h))) hq
  exact ⟨.inr fun q hq d₁ d₂ hR ↦ hA _ _ hR q (.inl (hrd q hq)), fun h' ↦ absurd h' hl, hrd⟩

/-- **A confined step is a step within `R` that reads atomically** (`stepAt_of_acc`, `atomAt_of_acc`). -/
theorem stepA_of_acc {Rd Wr F W : BitVec 64 → Prop} {wl : List (BitVec 64)} {tb : BitVec 64}
    (hA : ∀ d₁ d₂, R d₁ d₂ → Ag Rd Wr d₁ d₂)
    (hW : ∀ d₁ d₂ e₁ e₂, R d₁ d₂ → SameOutside d₁ e₁ Wr → SameOutside d₂ e₂ Wr → Ag Rd Wr e₁ e₂ → R e₁ e₂)
    (hwl : ∀ q, Wr q → q ∈ wl) (hF : ∀ q, F q → ¬ Wr q) {s : MachineState} {P : MachineState → Prop}
    (hl : ¬ lib s.pc) (h : Sym.step1Acc Rd Wr Host.exe s P) : StepA lib Call Spawn tb F W Rd R s P :=
  ⟨stepAt_of_acc hA hW hwl hF hl h, atomAt_of_acc hA hl h⟩

/-- **Each step of a confined run is a step within `R` that reads atomically** (`eventually_stepAt`). -/
theorem eventually_stepA (hlib : ∀ pc, lib pc → Host.exe.directivesAtAddress pc = [])
    {Rd Wr F W : BitVec 64 → Prop} {wl : List (BitVec 64)} {tb : BitVec 64} (hA : ∀ d₁ d₂, R d₁ d₂ → Ag Rd Wr d₁ d₂)
    (hW : ∀ d₁ d₂ e₁ e₂, R d₁ d₂ → SameOutside d₁ e₁ Wr → SameOutside d₂ e₂ Wr → Ag Rd Wr e₁ e₂ → R e₁ e₂)
    (hwl : ∀ q, Wr q → q ∈ wl) (hF : ∀ q, F q → ¬ Wr q) {Q : MachineState → Prop} {s : MachineState}
    (h : Eventually (Sym.step1Acc Rd Wr Host.exe) Q s) : Eventually (StepA lib Call Spawn tb F W Rd R) Q s := by
  induction h with
  | done s hq => exact .done s hq
  | step s mid hs _ ih =>
    by_cases hl : lib s.pc
    · unfold Sym.step1Acc Executable.step at hs
      rw [hlib _ hl] at hs
      exact ih s hs
    · exact .step s mid (stepA_of_acc hA hW hwl hF hl hs) ih

/-- **A step proved from every view that `R` reaches, in one piece, reading only `Rd`, is a step within `R` that
reads atomically** (`stepAt_any`). -/
theorem stepA_any {tb : BitVec 64} {F W Rd : BitVec 64 → Prop} {s : MachineState} {P : MachineState → Prop}
    (hl : ¬ lib s.pc)
    (h : ∀ d : DataMem, R s.data.dmem d → stepS Host.exe (view s d) fun st _ ws ↦
      (P st ∧ R st.data.dmem st.data.dmem ∧ Keeps F d st.data.dmem ∧ ∀ sp ∈ ws, ∀ a ∈ addrs sp, ¬ F a) ∧
        ∃ cs, Changed (ntAt s.pc) d st.data.dmem ws cs)
    (hone : ∀ d : DataMem, R s.data.dmem d → OnePiece lib s d)
    (hrd : ∀ d : DataMem, R s.data.dmem d → ∀ q, Reads lib Call tb s d q → Rd q) :
    StepA lib Call Spawn tb F W Rd R s P :=
  ⟨stepAt_any hl h, fun d hd ↦ ⟨.inl (hone d hd), fun h' ↦ absurd h' hl, hrd d hd⟩⟩

/-- A larger `W` and `Rd`. -/
theorem AtomAt.mono {tb : BitVec 64} {W W' Rd Rd' : BitVec 64 → Prop} (hW : ∀ q, W q → W' q)
    (hRd : ∀ q, Rd q → Rd' q) {s : MachineState}
    (h : AtomAt lib Call tb W Rd R s) : AtomAt lib Call tb W' Rd' R s :=
  fun d hd ↦ ⟨(h d hd).1, fun hl q hq hm ↦ hW q ((h d hd).2.1 hl q hq hm), fun q hq ↦ hRd q ((h d hd).2.2 q hq)⟩

end

end ProverAsm.Threads.Lift
