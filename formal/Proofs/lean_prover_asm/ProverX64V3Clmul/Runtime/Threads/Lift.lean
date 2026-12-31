import ProverX64V3Clmul.Runtime.Threads.ReadFrame
import Elf.X64.Sym.AccFrame
import ProverX64V3Clmul.Runtime.Threads.Spans

/-!
# A thread's confined run, inside the relation with store buffers (threads, step 1b)

A thread reads memory through its store buffer (`Sys.view`). A run of one thread whose every step does its work from
any view `d` that its own memory relates to by a rely `R` (`StepAt`), at no place of the C library, is a run of that
thread in the relation, whatever the other threads and the flushes do within `R`. The rely is agreement on a set `K`
of kept bytes (`Ag K K`), or that and more: `drain`'s adds that the counter, which the others write, only grows.

- `stepAt_of_acc`: by the read and write frames (`step1Acc_agree`, `step1Acc_frame`), a step confined to `Rd` and `Wr`
  is such a step, when `R` gives agreement on `Rd` and `Wr` and survives equal writes there (`ag_resp` for `Ag K K`),
  and `Wr`'s bytes are listed (`wl`: the bytes the step changes outside its write spans are among them, so its
  entries exist, `changed_of`); `eventually_stepAt`: so is each step of a confined run, the library's places holding
  none of the program's code;
- `stepAt_any`: so is a step proved from every view that `R` reaches, as a step that reads a word the others write
  (`drain`'s counter) is, with the word's value left free;
- `can_step`: a thread at such a step can step (a draining step once its buffer is empty), and each of its steps is
  that step, its view after it the step's end memory;
- `run_lift`: in a fair run in which every move but the thread's own steps keeps `R` on its view (the other threads'
  steps and flushes, and its own flushes), the thread reaches the end of its run: `drains` empties its buffer before
  a draining step, and weak fairness gives it its steps.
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
variable [Host] (lib : Int64 → Prop) {Call : LibCalls}
  {Spawn : BitVec 64 → MachineState → MachineState → Option (Thr MachineState) → Prop}
  {R : DataMem → DataMem → Prop}

/-- **A step within the rely `R`**: at no place of the C library, and from every view that its own memory relates to
by `R` it steps to states that are an end `m₁` of the step but for memory, with `m₁`'s memory related to theirs by
`R`; and the step has its entries (`Changed`). -/
def StepAt (R : DataMem → DataMem → Prop) (s : MachineState) (P : MachineState → Prop) : Prop :=
  ¬ lib s.pc ∧ ∀ d : DataMem, R s.data.dmem d → stepS Host.exe (view s d) fun st _ ws ↦
    (∃ m₁, P ⟨m₁, st.pc⟩ ∧ R m₁.dmem st.data.dmem ∧ st.data = { m₁ with dmem := st.data.dmem }) ∧
      ∃ cs, Changed (ntAt s.pc) d st.data.dmem ws cs

/-- The thread `t` stands, at its view `d`, where the run's state `s` stands, `s`'s memory related to `d` by `R`. -/
def At (R : DataMem → DataMem → Prop) (t : Thr MachineState) (d : DataMem) (s : MachineState) : Prop :=
  view t.st d = view s d ∧ R s.data.dmem d

variable {lib}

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
equal writes there (`hW`), and the bytes it may write are listed (`hwl`). -/
theorem stepAt_of_acc {Rd Wr : BitVec 64 → Prop} {wl : List (BitVec 64)} (hA : ∀ d₁ d₂, R d₁ d₂ → Ag Rd Wr d₁ d₂)
    (hW : ∀ d₁ d₂ e₁ e₂, R d₁ d₂ → SameOutside d₁ e₁ Wr → SameOutside d₂ e₂ Wr → Ag Rd Wr e₁ e₂ → R e₁ e₂)
    (hwl : ∀ q, Wr q → q ∈ wl) {s : MachineState} {P : MachineState → Prop} (hl : ¬ lib s.pc)
    (h : Sym.step1Acc Rd Wr Host.exe s P) : StepAt lib R s P := by
  refine ⟨hl, fun d hd => ?_⟩
  obtain ⟨m, pc⟩ := s
  have h3 := step1Acc_frame (step1Acc_agree (d₂ := d) (hA _ _ hd) (step1Acc_frame h))
  refine stepS.mono ?_ (stepS_of_step1Acc h3)
  rintro st _ ws ⟨⟨⟨m₁, ⟨hP, hso₁⟩, hag, heq⟩, hso₂⟩, -⟩
  refine ⟨⟨m₁, hP, hW _ _ _ _ hd hso₁ hso₂ hag, heq⟩, changed_of _ fun a _ hne ↦ hwl a ?_⟩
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
    {Rd Wr : BitVec 64 → Prop} {wl : List (BitVec 64)} (hA : ∀ d₁ d₂, R d₁ d₂ → Ag Rd Wr d₁ d₂)
    (hW : ∀ d₁ d₂ e₁ e₂, R d₁ d₂ → SameOutside d₁ e₁ Wr → SameOutside d₂ e₂ Wr → Ag Rd Wr e₁ e₂ → R e₁ e₂)
    (hwl : ∀ q, Wr q → q ∈ wl) {Q : MachineState → Prop} {s : MachineState}
    (h : Eventually (Sym.step1Acc Rd Wr Host.exe) Q s) : Eventually (StepAt lib R) Q s := by
  induction h with
  | done s hq => exact .done s hq
  | step s mid hs _ ih =>
    by_cases hl : lib s.pc
    · unfold Sym.step1Acc Executable.step at hs
      rw [hlib _ hl] at hs
      exact ih s hs
    · exact .step s mid (stepAt_of_acc hA hW hwl hl hs) ih

/-- **A step proved from every view that `R` reaches is a step within `R`**, its end being its own. -/
theorem stepAt_any {s : MachineState} {P : MachineState → Prop} (hl : ¬ lib s.pc)
    (h : ∀ d : DataMem, R s.data.dmem d → stepS Host.exe (view s d) fun st _ ws ↦
      (P st ∧ R st.data.dmem st.data.dmem) ∧ ∃ cs, Changed (ntAt s.pc) d st.data.dmem ws cs) :
    StepAt lib R s P :=
  ⟨hl, fun d hd => stepS.mono (fun st _ _ ⟨⟨hP, hR⟩, hc⟩ ↦ ⟨⟨st.data, hP, hR, rfl⟩, hc⟩) (h d hd)⟩

omit [Host] in
/-- A step's group joining the buffer: the view is the old one with the group applied. -/
theorem view_push {L M B : Type} {A : Arch L M B} (m : M) (b : List (List B)) (es : List B) :
    A.view m (if es.isEmpty then b else b ++ [es]).flatten = A.view (A.view m b.flatten) es := by
  unfold Arch.view
  split
  · rename_i h; rw [List.isEmpty_iff.mp h]; rfl
  · rw [List.flatten_append, List.foldl_append]; simp

/-- **A thread at a step within `R` can step, and each step of it is that step**: it is enabled when its buffer is
empty or the step does not drain, and every step of it is an end of the step, its view the end's memory. -/
theorem can_step (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb st st' o, Spawn tb st st' o → lib st.pc)
    {S : Sys MachineState DataMem Ent} {i : Nat} {t : Thr MachineState} {s : MachineState}
    {mid : MachineState → Prop} (ht : S.thr i = some t) (hr : t.mode = .run)
    (hat : At R t (S.view (arch lib Call Spawn) i) s) (hs : StepAt lib R s mid) :
    ((S.buf i = [] ∨ ¬ FlushAt Host.exe s) → Enabled (arch lib Call Spawn) i S) ∧
      ∀ S', Step (arch lib Call Spawn) i S S' → ∃ l, S'.thr i = some { t with st := l } ∧
        S'.view (arch lib Call Spawn) i = l.data.dmem ∧ ∃ m₁, mid ⟨m₁, l.pc⟩ ∧ R m₁.dmem l.data.dmem ∧
          l.data = { m₁ with dmem := l.data.dmem } := by
  obtain ⟨hv, hag⟩ := hat
  have hpc : t.st.pc = s.pc := congrArg (·.pc) hv
  have hregs : t.st.data.regs = s.data.regs := by
    have := congrArg (fun x : MachineState ↦ x.data.regs) hv
    exact this
  have hnl : ¬ lib t.st.pc := hpc ▸ hs.1
  have hns : t.st.pc ≠ Kraken.label! "syscall" := fun e => hnl (e ▸ hsys)
  have hwk : (arch lib Call Spawn).wake t.st = none := by simp [arch, hns]
  have hwt : (arch lib Call Spawn).wait t.st = none := by simp [arch, hns]
  have hfl : FlushAt Host.exe t.st ↔ FlushAt Host.exe s := by simp only [FlushAt, InstrAt, hpc, hregs]
  have hdir : (arch lib Call Spawn).direct t.st ↔ FlushAt Host.exe s := by
    show FlushAt Host.exe t.st ∨ t.st.pc = Kraken.label! "syscall" ↔ _
    exact ⟨fun h ↦ h.elim hfl.1 fun h ↦ absurd h hns, fun h ↦ .inl (hfl.2 h)⟩
  -- The step from a view `d` at which the thread stands, in the arch's terms.
  let mk : List (Std.Rco Kraken.AddressBound) → MachineState → List Ent → List Ent := fun ws st cs ↦
    (if sfAt s.pc then [fenceEnt] else []) ++ entriesOf (ntAt s.pc) ws st.data.dmem ++ cs
  have key : ∀ d, view t.st d = view s d → R s.data.dmem d → ∀ Q : MachineState × List Ent → Prop,
      (∀ st ws cs, ((∃ m₁, mid ⟨m₁, st.pc⟩ ∧ R m₁.dmem st.data.dmem ∧ st.data = { m₁ with dmem := st.data.dmem }) ∧
        Changed (ntAt s.pc) d st.data.dmem ws cs) → Q (st, mk ws st cs)) →
      (arch lib Call Spawn).step t.tb (t.st, d) Q := by
    intro d hv' hR Q hQ
    refine .inr ⟨hnl, ?_⟩
    show stepS Host.exe (view t.st d) fun st _ ws ↦ ∀ cs, Changed (ntAt t.st.pc) d st.data.dmem ws cs →
      Q (st, (if sfAt t.st.pc then [fenceEnt] else []) ++ entriesOf (ntAt t.st.pc) ws st.data.dmem ++ cs)
    rw [hv', hpc]
    exact stepS.mono (fun st _ ws ⟨hc, _⟩ cs hcs ↦ hQ st ws cs ⟨hc, hcs⟩) (hs.2 d hR)
  -- Every successor is an end of the step.
  have succ : ∀ d, view t.st d = view s d → R s.data.dmem d → ∀ l es, Moves (arch lib Call Spawn) t.tb (t.st, d) (l, es) →
      (arch lib Call Spawn).view d es = l.data.dmem ∧ ∃ m₁, mid ⟨m₁, l.pc⟩ ∧ R m₁.dmem l.data.dmem ∧
        l.data = { m₁ with dmem := l.data.dmem } := by
    intro d hv' hR l es hm
    obtain ⟨st, ws, cs, he, hc, hcs⟩ := hm.2 (fun x ↦ ∃ st ws cs, x = (st, mk ws st cs) ∧
      (∃ m₁, mid ⟨m₁, st.pc⟩ ∧ R m₁.dmem st.data.dmem ∧ st.data = { m₁ with dmem := st.data.dmem }) ∧
      Changed (ntAt s.pc) d st.data.dmem ws cs) (key d hv' hR _ fun st ws cs h ↦ ⟨st, ws, cs, rfl, h⟩)
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨view_entries hcs _, hc⟩
  -- A successor exists.
  have moves : ∀ d, view t.st d = view s d → R s.data.dmem d → ∃ x, Moves (arch lib Call Spawn) t.tb (t.st, d) x := by
    intro d hv' hR
    obtain ⟨st0, rs0, ws0, ⟨-, cs0, hcs0⟩, hall⟩ := AllS.leaf _ _ _ (hs.2 d hR)
    refine ⟨(st0, mk ws0 st0 cs0), key d hv' hR _ fun _ _ _ _ ↦ trivial, fun P hP ↦ ?_⟩
    rcases hP with ⟨hl, -⟩ | ⟨-, hP⟩
    · exact absurd hl hnl
    · have hP' : stepS Host.exe (view t.st d) fun st _ ws ↦ ∀ cs, Changed (ntAt t.st.pc) d st.data.dmem ws cs →
          P (st, (if sfAt t.st.pc then [fenceEnt] else []) ++ entriesOf (ntAt t.st.pc) ws st.data.dmem ++ cs) := hP
      rw [hv', hpc] at hP'
      exact hall _ hP' cs0 hcs0
  have hmem : S.buf i = [] → S.view (arch lib Call Spawn) i = S.mem := fun hb ↦ by
    simp [Sys.view, Arch.view, hb]
  refine ⟨fun hcase ↦ ?_, fun S' h' ↦ ?_⟩
  · by_cases hF : FlushAt Host.exe s
    · have hb : S.buf i = [] := hcase.resolve_right (not_not_intro hF)
      rw [hmem hb] at hv hag
      obtain ⟨⟨l, es⟩, hm⟩ := moves _ hv hag
      exact ⟨t, ht, fun a e => (by rw [hr] at e; cases e), _,
        .execD ht hr hwk (fun a v e => (by rw [hwt] at e; cases e)) hb (hdir.2 hF) hm rfl⟩
    · obtain ⟨⟨l, es⟩, hm⟩ := moves _ hv hag
      exact ⟨t, ht, fun a e => (by rw [hr] at e; cases e), _,
        .exec ht hr hwk hwt trivial (fun h ↦ hF (hdir.1 h)) hm⟩
  · cases h' with
    | exec ht' _ _ _ _ _ hm =>
      rw [ht] at ht'; cases ht'
      obtain ⟨h1, h2⟩ := succ _ hv hag _ _ hm
      refine ⟨_, by simp [Sys.set], ?_, h2⟩
      simp only [Sys.view, Sys.set, ite_true]
      rw [view_push]
      exact h1
    | execD ht' _ _ _ hb _ hm hvw =>
      rw [ht] at ht'; cases ht'
      rw [hmem hb] at hv hag
      obtain ⟨h1, h2⟩ := succ _ hv hag _ _ hm
      refine ⟨_, by simp [Sys.set], ?_, h2⟩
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
    | spawn _ ht' _ _ _ hsp' =>
      rw [ht] at ht'; cases ht'
      exact absurd (hsp _ _ _ _ hsp'.1) hnl

/-! ## The run -/

/-- Thread `i` steps at `k`. -/
def IS (r : Run (arch lib Call Spawn)) (i k : Nat) : Prop :=
  r.who k = i ∧ Step (arch lib Call Spawn) i (r.s k) (r.s (k + 1))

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

/-- **A confined run of thread `i` is a run of it in the relation**: in a fair run in which every move but thread
`i`'s own steps keeps `R` on its view, thread `i`, standing at `n` where the run starts, reaches a state where the
run ends. -/
theorem run_lift (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb st st' o, Spawn tb st st' o → lib st.pc)
    (r : Run (arch lib Call Spawn)) (hfair : r.Fair) (i : Nat)
    (htr : ∀ a b c, R a b → R b c → R a c)
    (hkeep : ∀ k, ¬ IS r i k → R ((r.s k).view (arch lib Call Spawn) i) ((r.s (k + 1)).view (arch lib Call Spawn) i))
    {Q : MachineState → Prop} {s : MachineState} (h : Eventually (StepAt lib R) Q s) :
    ∀ n t, (r.s n).thr i = some t → t.mode = .run → At R t ((r.s n).view (arch lib Call Spawn) i) s →
      ∃ k, n ≤ k ∧ ∃ t' s', (r.s k).thr i = some t' ∧ t'.mode = .run ∧ Q s' ∧
        At R t' ((r.s k).view (arch lib Call Spawn) i) s' := by
  induction h with
  | done s hq => exact fun n t ht hr hat => ⟨n, Nat.le_refl n, t, s, ht, hr, hq, hat⟩
  | step s mid hs _ ih =>
    intro n t ht hr hat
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
    have stay : ∀ e, n + e ≤ k → (r.s (n + e)).thr i = some t ∧ At R t ((r.s (n + e)).view (arch lib Call Spawn) i) s := by
      intro e
      induction e with
      | zero => exact fun _ => ⟨ht, hat⟩
      | succ e ihe =>
        intro hek
        obtain ⟨htj, hatj⟩ := ihe (by omega)
        have hnot : ¬ IS r i (n + e) := fun h ↦ hmin (n + e) (by omega) ⟨by omega, .inl h⟩
        exact ⟨(not_step_keeps r hnot).2 t htj hr, hatj.move htr (hkeep _ hnot)⟩
    obtain ⟨htk, hatk⟩ := (show n + (k - n) = k by omega) ▸ stay (k - n) (by omega)
    obtain ⟨hen, hmv⟩ := can_step hsys hsp htk hr hatk hs
    rcases hk.2 with ⟨-, hst⟩ | ⟨hne, hbe⟩
    · obtain ⟨l, hl, hview, m₁, hm₁, hag₁, heq₁⟩ := hmv _ hst
      have hat' : At R { t with st := l } ((r.s (k + 1)).view (arch lib Call Spawn) i) ⟨m₁, l.pc⟩ := by
        rw [hview]
        refine ⟨?_, hag₁⟩
        show (⟨{ l.data with dmem := l.data.dmem }, l.pc⟩ : MachineState) = ⟨{ m₁ with dmem := l.data.dmem }, l.pc⟩
        rw [← heq₁]
      obtain ⟨k', hk', rest⟩ := ih _ hm₁ (k + 1) _ hl hr hat'
      exact ⟨k', by omega, rest⟩
    · exact absurd (hen (.inl hbe)) hne

end

end ProverAsm.Threads.Lift
