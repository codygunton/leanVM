module

public import Elf.X64.Sym.Run

/-!
# An experiment: the C library as an abstract step

`Lib` gives the entries of the library beside a host's program and, for a call entered at one of them, the sets that hold each of its answers. `Lib.step` is the machine with that step.

- `toLib`: each run of the program alone is a run beside the library. So a proof with no contract carries over.
- `step_empty`: with no entry, the step is the machine's.
- `spec_ofHost`: the contracts that a host with a model library meets hold beside another program.
- `ofRel`: answers given as a relation. They meet the law `conj` by their form; `ofHost_conj` says when the answers of a host do.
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
structure Lib [Host] where
  lib : Int64 → Prop
  libStep : MachineState → (MachineState → Prop) → Prop
  mono : ∀ s P Q, (∀ t, P t → Q t) → libStep s P → libStep s Q
  live : ∀ s, lib s.pc → ¬ libStep s fun _ ↦ False
  off : ∀ k, 0 < Host.layout.size k → ¬ lib (Host.addrOf k)

variable [Host] (L : Lib)

@[expose] def Lib.step (s : MachineState) (Q : MachineState → Prop) : Prop :=
  (L.lib s.pc ∧ L.libStep s Q) ∨ (¬ L.lib s.pc ∧ step1 Host.exe s Q)

theorem interp_zero [Labels] : ∀ (ds : List (Kraken.Sized Directive)) (s : MachineData) (pc : Int64) (ret : Int64 → MachineData → Effects),
    (∀ sd ∈ ds, sd.size = 0) → (∀ sd ∈ ds, ∃ k, Host.prog[k]? = some sd.directive ∧ Host.layout.size k = sd.size) →
      Directives.interp ds s pc ret = ret pc s := by
  intro ds
  induction ds with
  | nil => intros; rfl
  | cons sd ds ih =>
    intro s pc ret h0 hk
    obtain ⟨k, hd, hs⟩ := hk sd List.mem_cons_self
    have hz : sd.size = 0 := h0 sd List.mem_cons_self
    have e : pc + Int64.ofNat sd.size = pc := by rw [hz]; exact Int64.add_zero pc
    unfold Directives.interp
    rw [e, inert_of_size_zero hd (hs.trans hz) _ ⟨_, _⟩ rfl]
    exact ih s pc ret (fun x hx ↦ h0 x (List.mem_cons_of_mem _ hx)) fun x hx ↦ hk x (List.mem_cons_of_mem _ hx)

/-- At an entry of the library the program's own step stands still. -/
theorem step1_lib {s : MachineState} {Q : MachineState → Prop} (hl : L.lib s.pc) (h : step1 Host.exe s Q) : Q s := by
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
  rw [interp_zero _ _ _ _ (fun sd hsd ↦ ?_) fun sd hsd ↦ let ⟨k, h1, h2, _⟩ := key sd hsd; ⟨k, h1, h2⟩] at h
  · exact h
  · obtain ⟨k, -, h2, h3⟩ := key sd hsd
    refine Classical.byContradiction fun hn ↦ L.off k (by omega) (by rw [h3]; exact hl)

/-- **A run of the program is a run beside the library.** -/
theorem toLib {P : MachineState → Prop} {s : MachineState} (h : Eventually (step1 Host.exe) P s) : Eventually L.step P s := by
  induction h with
  | done s h => exact .done _ h
  | step s mid h _ ih =>
    by_cases hl : L.lib s.pc
    · exact ih s (step1_lib L hl h)
    · exact .step _ mid (.inr ⟨hl, h⟩) ih

/-- With no entry the step is the machine's. -/
theorem step_empty (h : ∀ p, ¬ L.lib p) : L.step = step1 Host.exe := by
  funext s Q
  exact propext ⟨fun h' ↦ h'.elim (fun x ↦ (h _ x.1).elim) (·.2), fun h' ↦ .inr ⟨h _, h'⟩⟩

/-- `Spec` beside the library. -/
@[expose] def Lib.Spec (entry : Int64) (P : MachineData → Prop) (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → Eventually L.step (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ⟨m, entry⟩

theorem spec_toLib {entry : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} (h : NativeRustcX64.Spec entry P Q) : L.Spec entry P Q :=
  fun m hm ↦ toLib L (h m hm)

/-- **The library that another host `H` runs**, beside the program of `K`, at the entries `E`: a call's answers are the states that `H` can reach at its return. -/
@[expose, implicit_reducible] def ofHost (K H : Host) (E : Int64 → Prop) (off : ∀ k, 0 < @Kraken.Layout.size _ _ (@Host.prog K) (@Host.layout K) k → ¬ E (@Host.addrOf K k))
    (ends : MachineState → MachineState → Prop) : @Lib K :=
  @Lib.mk K E (fun s Q ↦ Eventually (step1 (@Host.exe H)) (fun t ↦ ends s t ∧ Q t) s)
    (fun _ _ _ hPQ h ↦ eventually_weaken _ _ _ _ (fun _ ht ↦ ⟨ht.1, hPQ _ ht.2⟩) h) (fun _ _ h ↦ (run_live h).elim fun _ ht ↦ ht.2) off

/-- The state is at the return of the call entered at `s`. -/
@[expose] def Back (s t : MachineState) : Prop := t.pc = retOf s.data ∧ rspOf t.data = rspOf s.data + 8#64

/-- The library whose answers are given by the relation `ans`: each call has one. -/
@[expose, implicit_reducible] def ofRel [Host] (E : Int64 → Prop) (off : ∀ k, 0 < Host.layout.size k → ¬ E (Host.addrOf k)) (ans : MachineState → MachineState → Prop)
    (some_ans : ∀ s, E s.pc → ∃ t, ans s t) : Lib where
  lib := E
  libStep s Q := ∀ t, ans s t → Q t
  mono _ _ _ h h' t ht := h t (h' t ht)
  live s hs h := (some_ans s hs).elim h
  off := off

omit [Host] in
/-- **The answers of a host meet `conj`, where its program has nothing at the return address**: the run stands still once it is back, so there is one answer on each run. -/
theorem ofHost_conj {H : Host} {s : MachineState} (h0 : (@Host.exe H).directivesAtAddress (retOf s.data) = []) {P Q : MachineState → Prop} {t : MachineState}
    (h : Eventually (step1 (@Host.exe H)) (fun u ↦ Back s u ∧ P u) t) (h' : Eventually (step1 (@Host.exe H)) (fun u ↦ Back s u ∧ Q u) t) :
    Eventually (step1 (@Host.exe H)) (fun u ↦ Back s u ∧ P u ∧ Q u) t := by
  have stay : ∀ {Z : MachineState → Prop} {u : MachineState}, Eventually (step1 (@Host.exe H)) (fun u ↦ Back s u ∧ Z u) u → Back s u → Z u := by
    intro Z u hu
    induction hu with
    | done _ h => exact fun _ ↦ h.2
    | step u mid hm _ ih =>
      intro hb
      refine ih u ?_ hb
      unfold step1 Executable.step at hm
      rw [hb.1, h0] at hm
      have e : (⟨u.data, retOf s.data⟩ : MachineState) = u := by rw [← hb.1]
      rw [← e]
      exact hm
  induction h with
  | done u h => exact .done _ ⟨h.1, h.2, stay h' h.1⟩
  | step u mid hm hrest ih =>
    cases h' with
    | done _ h' => exact .done _ ⟨h'.1, stay (.step u mid hm hrest) h'.1, h'.2⟩
    | step _ mid' hm' hrest' => exact .step _ _ (all_and _ hm hm') fun v hv ↦ ih v hv.1 (hrest' v hv.2)

omit [Host] in
/-- **Each contract that `H` meets at an entry holds beside the program of `K`**, in one step. So the contracts that one host meets together hold together beside `K`. -/
theorem spec_ofHost {K H : Host} {E : Int64 → Prop} {off} {entry : Int64} (hE : E entry) {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (h : @NativeRustcX64.Spec H entry P Q) : @Lib.Spec K (ofHost K H E off Back) entry P Q := fun m hm ↦
  .step _ _ (.inl ⟨hE, eventually_weaken _ _ _ _ (fun _ ht ↦ ⟨⟨ht.1, ht.2.1⟩, ht⟩) (h m hm)⟩) fun _ ht ↦ .done _ ht

/-- A call site beside the library. -/
theorem Lib.spec_apply {entry : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} {s : MachineState} (h : L.Spec entry P Q) (hpc : s.pc = entry) (hP : P s.data) :
    Eventually L.step (fun st ↦ st.pc = retOf s.data ∧ rspOf st.data = rspOf s.data + 8#64 ∧ Q s.data st.data) s := by
  obtain ⟨m, pc⟩ := s
  subst hpc
  exact h m hP

/-- **A caller beside the library**: the program's code to the call (`walk`, proved under the machine's step alone), the library's contract, and the program's code after it. -/
theorem caller {entry : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} {R : MachineState → Prop} {s : MachineState} (hS : L.Spec entry P Q)
    (walk : Eventually (step1 Host.exe) (fun t ↦ t.pc = entry ∧ P t.data ∧
      ∀ u : MachineState, u.pc = retOf t.data → rspOf u.data = rspOf t.data + 8#64 → Q t.data u.data → Eventually (step1 Host.exe) R u) s) : Eventually L.step R s :=
  eventually_trans _ _ _ _ (toLib L walk) fun ⟨m, _⟩ ⟨h1, h2, h3⟩ ↦ by
    cases h1
    exact eventually_trans _ _ _ _ (hS m h2) fun u ⟨a, b, c⟩ ↦ toLib L (h3 u a b c)

end

end NativeRustcX64.LibStep
