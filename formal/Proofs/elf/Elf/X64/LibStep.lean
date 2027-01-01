module

public import Elf.X64.Sym.Run

/-!
# An experiment: the C library as an abstract step

`Lib` gives the entries of the library beside a host's program and, for a call entered at one of them, the sets that hold each of its answers. `Lib.step` is the machine with that step.

- `toLib`: each run of the program alone is a run beside the library. So a proof with no contract carries over.
- `step_empty`: with no entry, the step is the machine's.
- `spec_ofHost`: the contracts that a host with a model library meets hold beside another program.
- `one_answer`: for a call whose return address holds nothing in the model host, ONE answer meets all the contracts.
-/

namespace NativeRustcX64.LibStep

open Kraken (Labels)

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

theorem all_mono {P Q : MachineState → Prop} (h : ∀ t, P t → Q t) : ∀ e : Effects, e.All P → e.All Q := by
  intro e
  induction e with
  | done _ => exact h _
  | undefined _ ih => exact fun he v ↦ ih v (he v)
  | require_read_access _ _ ih => exact fun he ↦ ih () he
  | require_write_access _ _ ih => exact fun he ↦ ih () he
  | require_exec_access _ _ ih => exact fun he ↦ ih () he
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

theorem run_live {e : Executable} {P : MachineState → Prop} {s : MachineState} (h : Eventually (step1 e) P s) : ∃ t, P t := by
  induction h with
  | done s h => exact ⟨s, h⟩
  | step s mid h _ ih =>
    refine Classical.byContradiction fun hn ↦ all_false _ (all_mono ?_ _ h)
    exact fun t ht ↦ hn (ih t ht)

/-- The library as an abstract step. -/
abbrev Lib [Host] := HostLib Host.prog Host.layout

section
variable [Host] (L : Lib)

@[expose] def _root_.HostLib.step (s : MachineState) (Q : MachineState → Prop) : Prop :=
  (L.entry s.pc ∧ ∀ t, L.ans s t → Q t) ∨ (¬ L.entry s.pc ∧ step1 Host.exe s Q)

/-- A step at a place with nothing but data and directives of no size stands still, if there is one. -/
theorem interp_data [Labels] {Q : MachineState → Prop} : ∀ (ds : List (Kraken.Sized Directive)) (s : MachineData) (pc : Int64) (ret : Int64 → MachineData → Effects),
    (∀ sd ∈ ds, ∃ k, Host.prog[k]? = some sd.directive ∧ Host.layout.size k = sd.size ∧ (0 < sd.size → IsData sd.directive)) →
      (Directives.interp ds s pc ret).All Q → (ret pc s).All Q := by
  intro ds
  induction ds with
  | nil => exact fun _ _ _ _ h ↦ h
  | cons sd ds ih =>
    intro s pc ret hk h
    obtain ⟨k, hd, hs, hdata⟩ := hk sd List.mem_cons_self
    unfold Directives.interp at h
    by_cases hz : sd.size = 0
    · have e : pc + Int64.ofNat sd.size = pc := by rw [hz]; exact Int64.add_zero pc
      rw [e, inert_of_size_zero hd (hs.trans hz) _ ⟨_, _⟩ rfl] at h
      exact ih s pc ret (fun x hx ↦ hk x (List.mem_cons_of_mem _ hx)) h
    · have hpos := Nat.pos_of_ne_zero hz
      have hdt := hdata hpos
      rw [← hs] at hpos
      unfold Kraken.Layout.size at hpos
      rw [hd] at hpos
      revert h hdt hpos
      cases sd.directive with
      | byteArray b =>
        intro h hpos _
        have hb : b.isEmpty = false := by
          simp only [ByteArray.isEmpty, beq_eq_false_iff_ne, ne_eq]
          exact Nat.ne_of_gt hpos
        simp only [Directive.interp, hb, Bool.false_eq_true, ↓reduceIte] at h
        exact h.elim
      | word n c =>
        intro h hpos _
        have hb : (n == 0) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq]
          exact Nat.ne_of_gt hpos
        simp only [Directive.interp, hb, Bool.false_eq_true, ↓reduceIte] at h
        exact h.elim
      | _ => exact fun _ _ h ↦ h.elim

/-- At an entry of the library the program's own step stands still. -/
theorem step1_lib {s : MachineState} {Q : MachineState → Prop} (hl : L.entry s.pc) (h : step1 Host.exe s Q) : Q s := by
  have hmem : ∀ sd ∈ Host.exe.directivesAtAddress s.pc, ∃ k, Host.exe.program[k]? = some sd ∧ Host.addrOf k = s.pc := by
    intro sd hsd
    unfold Kraken.Executable.directivesAtAddress at hsd
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hsd
    have hw : ∀ l : List (Kraken.Addressable Directive), a ∈ l.takeWhile (fun x ↦ decide (x.addr = s.pc)) → a.addr = s.pc := by
      intro l
      induction l with
      | nil => exact fun h ↦ absurd h List.not_mem_nil
      | cons x l ih =>
        intro h
        by_cases hx : x.addr = s.pc
        · rw [List.takeWhile_cons_of_pos (by simpa using hx)] at h
          exact (List.mem_cons.1 h).elim (fun h ↦ h ▸ hx) ih
        · rw [List.takeWhile_cons_of_neg (by simpa using hx)] at h
          exact absurd h List.not_mem_nil
    have hp : a.addr = s.pc := hw _ ha
    have hm := (List.dropWhile_sublist _).mem ((List.takeWhile_sublist _).mem ha)
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hm
    rw [Kraken.Executable.getElem?_withAddresses_eq] at hk
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hk
    exact ⟨k, hc, hp⟩
  have key : ∀ sd ∈ Host.exe.directivesAtAddress s.pc, ∃ k, Host.prog[k]? = some sd.directive ∧ Host.layout.size k = sd.size ∧ Host.addrOf k = s.pc := by
    intro sd hsd
    obtain ⟨k, h1, h2⟩ := hmem sd hsd
    rw [Host.exe_getElem?] at h1
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 h1
    exact ⟨k, hd, rfl, h2⟩
  unfold step1 Executable.step at h
  dsimp only at h
  exact interp_data _ _ _ _ (fun sd hsd ↦ by
    obtain ⟨k, h1, h2, h3⟩ := key sd hsd
    exact ⟨k, h1, h2, fun hz ↦ L.off k _ h1 (h2 ▸ hz) (by show L.entry (Host.addrOf k); rw [h3]; exact hl)⟩) h

/-- **A run of the program is a run beside the library.** -/
theorem toLib {P : MachineState → Prop} {s : MachineState} (h : Eventually (step1 Host.exe) P s) : Eventually L.step P s := by
  induction h with
  | done s h => exact .done _ h
  | step s mid h _ ih =>
    by_cases hl : L.entry s.pc
    · exact ih s (step1_lib L hl h)
    · exact .step _ mid (.inr ⟨hl, h⟩) ih

/-- With no entry the step is the machine's. -/
theorem step_empty (h : ∀ p, ¬ L.entry p) : L.step = step1 Host.exe := by
  funext s Q
  exact propext ⟨fun h' ↦ h'.elim (fun x ↦ (h _ x.1).elim) (·.2), fun h' ↦ .inr ⟨h _, h'⟩⟩

/-- `Spec` beside the library. -/
@[expose] def _root_.HostLib.Spec (entry : Int64) (P : MachineData → Prop) (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → Eventually L.step (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ⟨m, entry⟩

theorem spec_toLib {entry : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} (h : NativeRustcX64.Spec entry P Q) : L.Spec entry P Q :=
  fun m hm ↦ toLib L (h m hm)

end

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

/-- The host's run cannot go on from `u`: it has nothing there, or nothing that runs. -/
@[expose] def Dead (H : Host) (u : MachineState) : Prop := ∀ Q : MachineState → Prop, step1 (@Host.exe H) u Q → step1 (@Host.exe H) u (· = u)

theorem dead_done {H : Host} {Z : MachineState → Prop} {u : MachineState} (hu : Dead H u) (h : Eventually (step1 (@Host.exe H)) Z u) : Z u := by
  have key : ∀ v, Eventually (step1 (@Host.exe H)) Z v → v = u → Z u := by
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
theorem one_end {H : Host} {Z : MachineState → Prop} {s : MachineState} (hZ : ∀ u, Z u → Dead H u) (h : Eventually (step1 (@Host.exe H)) Z s) :
    ∃ t, ∀ Z' : MachineState → Prop, (∀ u, Z' u → Dead H u) → Eventually (step1 (@Host.exe H)) Z' s → Z' t := by
  induction h with
  | done s h => exact ⟨s, fun _ _ h' ↦ dead_done (hZ _ h) h'⟩
  | step s mid hm _ ih =>
    obtain ⟨b, hb⟩ := all_meet _ ⟨mid, hm⟩
    obtain ⟨t, ht⟩ := ih b (hb mid hm)
    refine ⟨t, fun Z' hZ' h' ↦ ht Z' hZ' ?_⟩
    cases h' with
    | done _ h => exact (hb _ (hZ' _ h _ hm) : b = s) ▸ .done _ h
    | step _ mid' hm' hrest => exact hrest _ (hb mid' hm')

/-- **One answer meets each contract at once**, where the host's run ends at the return. -/
theorem one_answer {H : Host} {s : MachineState} (h0 : ∀ u, Back s u → Dead H u) :
    ∃ t, ∀ Q : MachineState → Prop, Eventually (step1 (@Host.exe H)) (fun t ↦ Back s t ∧ Q t) s → Q t := by
  by_cases h : ∃ Q : MachineState → Prop, Eventually (step1 (@Host.exe H)) (fun t ↦ Back s t ∧ Q t) s
  · obtain ⟨Q, hQ⟩ := h
    obtain ⟨t, ht⟩ := one_end (fun u hu ↦ h0 u hu.1) hQ
    exact ⟨t, fun Q' h' ↦ (ht _ (fun u hu ↦ h0 u hu.1) h').2⟩
  · exact ⟨s, fun Q h' ↦ absurd ⟨Q, h'⟩ h⟩

/-- **The library that other hosts run**, beside the program of `K`, at the entries `E`: for a call entered at `s` the host `H s`, whose run ends at the call's return. An answer is a
state that is in each set that holds every return of that host's run. -/
@[expose, implicit_reducible] def ofHost (K : Host) (H : MachineState → Host) (E : Int64 → Prop)
    (off : ∀ k d, (@Host.prog K)[k]? = some d → 0 < @Kraken.Layout.size _ _ (@Host.prog K) (@Host.layout K) k → E (@Host.addrOf K k) → IsData d) : @Lib K :=
  @HostLib.mk (@Host.prog K) (@Host.layout K) E (fun s t ↦ ∀ Q : MachineState → Prop, Eventually (step1 (@Host.exe (H s))) (fun u ↦ Back s u ∧ Q u) s → Q t)
    off

/-- Each call has an answer, where the host's run ends at the call's return. -/
theorem ofHost_live {K : Host} {H : MachineState → Host} {E : Int64 → Prop} {off} (away : ∀ s, E s.pc → ¬ E (retOf s.data) → ∀ u, Back s u → Dead (H s) u) : (ofHost K H E off).Live :=
  fun s h h' ↦ one_answer (away s h h')

/-- **Each contract that the hosts meet at an entry holds beside the program of `K`**, in one step. So contracts that one host meets together hold together beside `K`, and one answer
meets them all. -/
theorem spec_ofHost {K : Host} {H : MachineState → Host} {E : Int64 → Prop} {off} {entry : Int64} (hE : E entry) {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (h : ∀ s, @NativeRustcX64.Spec (H s) entry P Q) : @HostLib.Spec K (ofHost K H E off) entry P Q := fun m hm ↦
  .step _ (fun t ↦ t.pc = retOf m ∧ rspOf t.data = rspOf m + 8#64 ∧ Q m t.data)
    (.inl ⟨hE, fun _ ht ↦ ht _ (eventually_weaken _ _ _ _ (fun _ h ↦ ⟨⟨h.1, h.2.1⟩, h⟩) (h ⟨m, entry⟩ m hm))⟩) fun _ ht ↦ .done _ ht

section
variable [Host] (L : Lib)

/-- A call site beside the library. -/
theorem _root_.HostLib.spec_apply {entry : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} {s : MachineState} (h : L.Spec entry P Q) (hpc : s.pc = entry) (hP : P s.data) :
    Eventually L.step (fun st ↦ st.pc = retOf s.data ∧ rspOf st.data = rspOf s.data + 8#64 ∧ Q s.data st.data) s := by
  obtain ⟨m, pc⟩ := s
  subst hpc
  exact h m hP

/-- **The wrong example**: a library that never answers meets each contract, also one that no library can meet. This is why an end theorem has the premise `HostLib.Live`. -/
theorem mute_spec {entry : Int64} (hE : L.entry entry) (hm : ∀ s t, ¬ L.ans s t) (P : MachineData → Prop) (Q : MachineData → MachineData → Prop) : L.Spec entry P Q :=
  fun _ _ ↦ .step _ (fun _ ↦ False) (.inl ⟨hE, fun t h ↦ hm _ t h⟩) fun _ h ↦ h.elim

/-- **A library with fewer answers makes each run that the first one makes.** So each contract goes over to it. -/
theorem fewer {L' : Lib} (hE : ∀ a, L'.entry a ↔ L.entry a) (hA : ∀ s t, L'.ans s t → L.ans s t) {P : MachineState → Prop} {s : MachineState} (h : Eventually L.step P s) : Eventually L'.step P s := by
  induction h with
  | done s h => exact .done _ h
  | step s mid h _ ih => exact .step _ mid (h.imp (fun h ↦ ⟨(hE _).2 h.1, fun t ht ↦ h.2 t (hA _ _ ht)⟩) fun h ↦ ⟨fun h' ↦ h.1 ((hE _).1 h'), h.2⟩) ih

theorem step_library : (Host.library : Lib).step = Host.step := rfl

/-- **Each run of the program alone is a run of the host's own step.** -/
theorem _root_.Eventually.toHost {P : MachineState → Prop} {s : MachineState} (h : Eventually (step1 Host.exe) P s) : Eventually Host.step P s := toLib Host.library h

/-- **A caller beside the library**: the program's code to the call (`walk`, proved under the machine's step alone), the library's contract, and the program's code after it. -/
theorem caller {entry : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} {R : MachineState → Prop} {s : MachineState} (hS : L.Spec entry P Q)
    (walk : Eventually (step1 Host.exe) (fun t ↦ t.pc = entry ∧ P t.data ∧
      ∀ u : MachineState, u.pc = retOf t.data → rspOf u.data = rspOf t.data + 8#64 → Q t.data u.data → Eventually (step1 Host.exe) R u) s) : Eventually L.step R s :=
  eventually_trans _ _ _ _ (toLib L walk) fun ⟨m, _⟩ ⟨h1, h2, h3⟩ ↦ by
    cases h1
    exact eventually_trans _ _ _ _ (hS m h2) fun u ⟨a, b, c⟩ ↦ toLib L (h3 u a b c)

end

end

end NativeRustcX64.LibStep
