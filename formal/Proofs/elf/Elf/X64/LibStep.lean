module

public import Elf.X64.Beside

/-!
# The C library as abstract steps: what its contracts rest on

A contract of the library, such as `Spec (label! "malloc") P Q`, is a premise of the prover's theorems. `L : Lib` is a library beside a host's program, which need not be the host's own (`Host.withLib` makes it so).

- `toLib`: each run of the program alone is a run beside `L`. So a proof that uses no contract carries over.
- `spec_ofHost`: the contracts that code of the library meets, on a host of its own with no entries, hold beside another program.
- `ofHost_live`: a call whose return address holds nothing in the model host has an answer, and ONE answer meets all the contracts.
- `mute_spec`: a library that never answers meets each contract. So a theorem says nothing on a host whose library is mute on a call that the run reaches (`HostLib.Live`).
-/

namespace NativeRustcX64.LibStep

public section

/-- No run comes to nothing: the results of a step are never empty. -/
theorem all_false : ∀ e : Effects, ¬ e.All fun _ ↦ False := by
  intro e
  induction e with
  | done _ => exact id
  | @undefined α i _ ih => exact fun h ↦ ih (i.from_hash 0) (h (i.from_hash 0))
  | require_read_access _ _ ih => exact fun h ↦ ih () h
  | require_write_access _ _ ih => exact fun h ↦ ih () h
  | require_exec_access _ _ ih => exact fun h ↦ ih () h
  | _ => exact id

theorem all_and {P Q : MachineState → Prop} : ∀ e : Effects, e.All P → e.All Q → e.All fun t ↦ P t ∧ Q t := by
  intro e
  induction e with
  | done _ => exact And.intro
  | undefined _ ih => exact fun h h' v ↦ ih v (h v) (h' v)
  | require_read_access _ _ ih => exact fun h h' ↦ ih () h h'
  | require_write_access _ _ ih => exact fun h h' ↦ ih () h h'
  | require_exec_access _ _ ih => exact fun h h' ↦ ih () h h'
  | _ => exact fun h _ ↦ h

theorem run_live {e : Executable} {P : MachineState → Prop} {s : MachineState} (h : Eventually (_root_.step1 e) P s) : ∃ t, P t := by
  induction h with
  | done s h => exact ⟨s, h⟩
  | step s mid h _ ih =>
    refine Classical.byContradiction fun hn ↦ all_false _ (effects_mono ?_ _ h)
    exact fun t ht ↦ hn (ih t ht)

/-- A library beside the host's program. -/
abbrev Lib [Host] := HostLib Host.prog Host.layout

/-- **The program of `K` beside the library `L`**, in the same thread. -/
@[expose, instance_reducible] def _root_.Host.withLib (K : Host) (L : @Lib K) : Host where
  prog := K.prog
  layout := K.layout
  addr_determines_offset := K.addr_determines_offset
  library := L
  refuses := K.refuses
  tp := K.tp
  secs := K.secs
  secs_law := K.secs_law

section
variable [Host] (L : Lib)

@[expose] def _root_.HostLib.step (s : MachineState) (Q : MachineState → Prop) : Prop :=
  (L.entry s.pc ∧ ∀ t, L.ans s t → Q t) ∨ (¬ L.entry s.pc ∧ _root_.step1 Host.exe s Q)

/-- **A run of the program is a run beside the library.** -/
theorem toLib {P : MachineState → Prop} {s : MachineState} (h : Eventually (_root_.step1 Host.exe) P s) : Eventually L.step P s := by
  induction h with
  | done s h => exact .done _ h
  | step s mid h _ ih =>
    by_cases hl : L.entry s.pc
    · exact ih s (L.step1_entry hl h)
    · exact .step _ mid (.inr ⟨hl, h⟩) ih

/-- `Spec` beside the library. -/
@[expose] def _root_.HostLib.Spec (entry : Int64) (P : MachineData → Prop) (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → Eventually L.step (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ⟨m, entry⟩

end

/-- A run beside `L` is a run of the host that has `L`. -/
theorem _root_.HostLib.run {K : Host} {L : @Lib K} {P : MachineState → Prop} {s : MachineState} (h : Eventually (@HostLib.step K L) P s) :
    Eventually (@NativeRustcX64.step1 (K.withLib L) (@Host.exe (K.withLib L))) P s := @Eventually.guard (K.withLib L) _ _ _ h

theorem _root_.HostLib.Spec.host {K : Host} {L : @Lib K} {entry : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} (h : @HostLib.Spec K L entry P Q) :
    @NativeRustcX64.Spec (K.withLib L) entry P Q := fun m hm ↦ HostLib.run (h m hm)

/-- The state is at the return of the call entered at `s`. -/
@[expose] def Back (s t : MachineState) : Prop := t.pc = retOf s.data ∧ rspOf t.data = rspOf s.data + 8#64

/-- A step has a result that is in each set that the step surely reaches. -/
theorem all_meet : ∀ e : Effects, (∃ Q, e.All Q) → ∃ b, ∀ Q : MachineState → Prop, e.All Q → Q b := by
  intro e
  induction e with
  | done a => exact fun _ ↦ ⟨a, fun _ h ↦ h⟩
  | @undefined α i _ ih =>
    exact fun ⟨Q, h⟩ ↦ (ih (i.from_hash 0) ⟨Q, h (i.from_hash 0)⟩).imp fun _ hb Q h ↦ hb Q (h (i.from_hash 0))
  | require_read_access _ _ ih => exact fun h ↦ ih () h
  | require_write_access _ _ ih => exact fun h ↦ ih () h
  | require_exec_access _ _ ih => exact fun h ↦ ih () h
  | _ => exact fun ⟨_, h⟩ ↦ h.elim

/-- The run of the code of `H` cannot go on from `u`: it has nothing there, or nothing that runs. -/
@[expose] def Dead (H : Host) (u : MachineState) : Prop := ∀ Q : MachineState → Prop, _root_.step1 (@Host.exe H) u Q → _root_.step1 (@Host.exe H) u (· = u)

theorem dead_done {H : Host} {Z : MachineState → Prop} {u : MachineState} (hu : Dead H u) (h : Eventually (_root_.step1 (@Host.exe H)) Z u) : Z u := by
  have key : ∀ v, Eventually (_root_.step1 (@Host.exe H)) Z v → v = u → Z u := by
    intro v hv
    induction hv with
    | done _ h => exact fun e ↦ e ▸ h
    | step v mid hm _ ih =>
      intro e
      subst e
      obtain ⟨w, h1, h2⟩ := run_live (e := @Host.exe H) (P := fun w ↦ mid w ∧ w = v) (.step _ _ (all_and _ hm (hu _ hm)) fun _ h ↦ .done _ h)
      exact ih w h1 h2
  exact key u h rfl

/-- **One end for all goals** at whose states the run ends. -/
theorem one_end {H : Host} {Z : MachineState → Prop} {s : MachineState} (hZ : ∀ u, Z u → Dead H u) (h : Eventually (_root_.step1 (@Host.exe H)) Z s) :
    ∃ t, ∀ Z' : MachineState → Prop, (∀ u, Z' u → Dead H u) → Eventually (_root_.step1 (@Host.exe H)) Z' s → Z' t := by
  induction h with
  | done s h => exact ⟨s, fun _ _ h' ↦ dead_done (hZ _ h) h'⟩
  | step s mid hm _ ih =>
    obtain ⟨b, hb⟩ := all_meet _ ⟨mid, hm⟩
    obtain ⟨t, ht⟩ := ih b (hb mid hm)
    refine ⟨t, fun Z' hZ' h' ↦ ht Z' hZ' ?_⟩
    cases h' with
    | done _ h => exact (hb _ (hZ' _ h _ hm) : b = s) ▸ .done _ h
    | step _ mid' hm' hrest => exact hrest _ (hb mid' hm')

/-- What the library's own code does at a call entered at `s`: `t` is in each set that holds every return of the run of `H` from `s`. -/
@[expose] def Ends (H : Host) (s t : MachineState) : Prop :=
  t.data.fsBase = s.data.fsBase ∧ ∀ Q : MachineState → Prop, Eventually (_root_.step1 (@Host.exe H)) (fun u ↦ Back s u ∧ Q u) s → Q t

/-- **One answer meets each contract at once**, where the host's run ends at the return. -/
theorem one_answer {H : Host} {s : MachineState} (h0 : ∀ u, Back s u → Dead H u) : ∃ t, Ends H s t := by
  by_cases h : ∃ Q : MachineState → Prop, Eventually (_root_.step1 (@Host.exe H)) (fun t ↦ Back s t ∧ Q t) s
  · obtain ⟨Q, hQ⟩ := h
    obtain ⟨t, ht⟩ := one_end (fun u hu ↦ h0 u hu.1) hQ
    exact ⟨t, (ht _ (fun u hu ↦ h0 u hu.1.1) (eventually_of_step1At (eventually_step1At hQ) rfl)).2, fun Q' h' ↦ (ht _ (fun u hu ↦ h0 u hu.1) h').2⟩
  · exact ⟨s, rfl, fun Q h' ↦ absurd ⟨Q, h'⟩ h⟩

/-- **The library that other hosts run**, beside the program of `K`, at the entries `E`: for a call entered at `s` the code of the host `H s`, whose run ends at the call's return. -/
@[expose, implicit_reducible] def ofHost (K : Host) (H : MachineState → Host) (E : Int64 → Prop)
    (off : ∀ k d, (@Host.prog K)[k]? = some d → 0 < @Kraken.Layout.size _ _ (@Host.prog K) (@Host.layout K) k → E (@Host.addrOf K k) → IsData d) : @Lib K :=
  @HostLib.mk (@Host.prog K) (@Host.layout K) E (fun s ↦ Ends (H s) s) off fun _ _ h ↦ h.1

/-- Each call has an answer, where the host's run ends at the call's return. -/
theorem ofHost_live {K : Host} {H : MachineState → Host} {E : Int64 → Prop} {off} (away : ∀ s, E s.pc → ¬ E (retOf s.data) → ∀ u, Back s u → Dead (H s) u) : (ofHost K H E off).Live :=
  fun s h h' ↦ one_answer (away s h h')

/-- **Each contract that the hosts meet at an entry holds beside the program of `K`**, in one step. So contracts that one host meets together hold together beside `K`, and one answer
meets them all. The hosts have no library of their own (`hl`), and the one for a call runs in the calling thread (`ht`). -/
theorem spec_ofHost {K : Host} {H : MachineState → Host} {E : Int64 → Prop} {off} (hl : ∀ s a, ¬ (H s).library.entry a) (ht : ∀ s, (H s).tp = s.data.fsBase) {entry : Int64} (hE : E entry)
    {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} (h : ∀ s, @NativeRustcX64.Spec (H s) entry P Q) : @HostLib.Spec K (ofHost K H E off) entry P Q := fun m hm ↦
  .step _ (fun t ↦ t.pc = retOf m ∧ rspOf t.data = rspOf m + 8#64 ∧ Q m t.data)
    (.inl ⟨hE, fun _ hr ↦ hr.2 _ (eventually_weaken _ _ _ _ (fun _ h ↦ ⟨⟨h.1, h.2.1⟩, h⟩)
      (@Eventually.ofNone (H ⟨m, entry⟩) (hl _) _ _ (h ⟨m, entry⟩ m hm) (ht ⟨m, entry⟩).symm))⟩) fun _ ht ↦ .done _ ht

section
variable [Host] (L : Lib)

/-- A call site beside the library. -/
theorem _root_.HostLib.spec_apply {entry : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} {s : MachineState} (h : L.Spec entry P Q) (hpc : s.pc = entry) (hP : P s.data) :
    Eventually L.step (fun st ↦ st.pc = retOf s.data ∧ rspOf st.data = rspOf s.data + 8#64 ∧ Q s.data st.data) s := by
  obtain ⟨m, pc⟩ := s
  subst hpc
  exact h m hP

/-- **The wrong example**: a library that never answers meets each contract, also one that no library can meet. -/
theorem mute_spec {entry : Int64} (hE : L.entry entry) (hm : ∀ s t, ¬ L.ans s t) (P : MachineData → Prop) (Q : MachineData → MachineData → Prop) : L.Spec entry P Q :=
  fun _ _ ↦ .step _ (fun _ ↦ False) (.inl ⟨hE, fun t h ↦ hm _ t h⟩) fun _ h ↦ h.elim

/-- **A library with fewer answers makes each run that the first one makes.** So each contract goes over to it. -/
theorem fewer {L' : Lib} (hE : ∀ a, L'.entry a ↔ L.entry a) (hA : ∀ s t, L'.ans s t → L.ans s t) {P : MachineState → Prop} {s : MachineState} (h : Eventually L.step P s) : Eventually L'.step P s := by
  induction h with
  | done s h => exact .done _ h
  | step s mid h _ ih => exact .step _ mid (h.imp (fun h ↦ ⟨(hE _).2 h.1, fun t ht ↦ h.2 t (hA _ _ ht)⟩) fun h ↦ ⟨fun h' ↦ h.1 ((hE _).1 h'), h.2⟩) ih

theorem step_library : (Host.library : Lib).step = Host.step := rfl

end

end

end NativeRustcX64.LibStep
