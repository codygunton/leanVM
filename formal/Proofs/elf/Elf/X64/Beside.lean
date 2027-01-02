module

public import Bridge.Elf.X64.Basic

/-!
# Runs of the program beside the library

The host's step (`Host.stepOn`) is the machine's own, Kraken's `_root_.step1`, but for the entries of the C library beside the program, where it is each answer of the library.

- `step1_lib`: at an entry of the library the program has nothing that runs, so the machine's own step stands still there.
- `Eventually.beside`: so each run of the program alone is a run beside the library. Proofs that use no contract of the library carry over by it.
- `Host.alone h`: the program of `h` with no library beside it. What holds of every step of the program, and not of every answer of a library (a larger memory, a kept register), is proved of runs there
  and `Eventually.ofAlone` takes the run back to `h`.
- `Eventually.atBase`: the guard in `NativeRustcX64.step1` hides nothing. From a state with the base `Host.tp`, a run is a run of `Host.step`, and its end has the base too.
-/

namespace NativeRustcX64

open Kraken (Labels)

public section

theorem effects_mono {P Q : MachineState → Prop} (h : ∀ t, P t → Q t) : ∀ e : Effects, e.All P → e.All Q := by
  intro e
  induction e with
  | done _ => exact h _
  | undefined _ ih => exact fun he v ↦ ih v (he v)
  | require_read_access _ _ ih => exact fun he ↦ ih () he
  | require_write_access _ _ ih => exact fun he ↦ ih () he
  | require_exec_access _ _ ih => exact fun he ↦ ih () he
  | _ => exact id

variable [Host]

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

/-- **At an entry of a library beside the program the machine's own step stands still.** -/
theorem _root_.HostLib.step1_entry (L : HostLib Host.prog Host.layout) {s : MachineState} {Q : MachineState → Prop} (hl : L.entry s.pc)
    (h : _root_.step1 Host.exe s Q) : Q s := by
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
  unfold _root_.step1 Executable.step at h
  dsimp only at h
  exact interp_data _ _ _ _ (fun sd hsd ↦ by
    obtain ⟨k, h1, h2, h3⟩ := key sd hsd
    exact ⟨k, h1, h2, fun hz ↦ L.off k _ h1 (h2 ▸ hz) (by show L.entry (Host.addrOf k); rw [h3]; exact hl)⟩) h

/-- At an entry of the host's library the machine's own step stands still. -/
theorem step1_lib {s : MachineState} {Q : MachineState → Prop} (hl : Host.library.entry s.pc) (h : _root_.step1 Host.exe s Q) : Q s := Host.library.step1_entry hl h

/-- Off the library's entries a step of the machine is a step of the host. -/
theorem step_of_off {s : MachineState} {Q : MachineState → Prop} (hl : ¬ Host.library.entry s.pc) (h : _root_.step1 Host.exe s Q) : step1 Host.exe s Q := fun _ ↦ .inr ⟨hl, h⟩

/-- **A run of the program alone is a run beside the library**, in the thread of each base. -/
theorem _root_.Eventually.beside {P : MachineState → Prop} {s : MachineState} (h : Eventually (_root_.step1 Host.exe) P s) : Eventually (step1 Host.exe) P s := by
  induction h with
  | done s h => exact .done _ h
  | step s mid h _ ih =>
    by_cases hl : Host.library.entry s.pc
    · exact ih s (step1_lib hl h)
    · exact .step _ mid (step_of_off hl h) ih

/-- **One step of the machine is a run beside the library**: at an entry of the library the machine's own step stands still, and the run has nothing to do. -/
theorem _root_.Eventually.one {P : MachineState → Prop} {s : MachineState} (h : _root_.step1 Host.exe s P) : Eventually (step1 Host.exe) P s :=
  Eventually.beside (.step _ P h fun _ h ↦ .done _ h)

/-- A step's postcondition weakens. -/
theorem stepOn_mono {exe : Executable} {P Q : MachineState → Prop} (h : ∀ t, P t → Q t) {s : MachineState} : Host.stepOn exe s P → Host.stepOn exe s Q :=
  Or.imp (fun h' ↦ ⟨h'.1, fun t ht ↦ h t (h'.2 t ht)⟩) fun h' ↦ ⟨h'.1, effects_mono h _ h'.2⟩

omit [Host] in
/-- Each result of a machine's effects is in each set that they surely reach. -/
theorem effects_meet {Q : MachineState → Prop} {e : Effects} (h : e.All Q) : e.All fun s ↦ Q s ∧ ∀ R : MachineState → Prop, e.All R → R s := by
  induction e with
  | done a => exact ⟨h, fun _ hR ↦ hR⟩
  | undefined _ ih => exact fun v ↦ effects_mono (fun s hs ↦ ⟨hs.1, fun R hR ↦ hs.2 R (hR v)⟩) _ (ih v (h v))
  | require_read_access _ _ ih => exact ih () h
  | require_write_access _ _ ih => exact ih () h
  | require_exec_access _ _ ih => exact ih () h
  | _ => exact h.elim

/-- **A step of the host surely reaches the states that it can lead to**: its results among `Q` that are in each set the step surely reaches. -/
theorem stepOn_meet {exe : Executable} {Q : MachineState → Prop} {s : MachineState} (h : Host.stepOn exe s Q) :
    Host.stepOn exe s fun t ↦ Q t ∧ (∃ R, Host.stepOn exe s R) ∧ ∀ R : MachineState → Prop, Host.stepOn exe s R → R t :=
  have e : ∃ R, Host.stepOn exe s R := ⟨Q, h⟩
  h.imp (fun h ↦ ⟨h.1, fun t ht ↦ ⟨h.2 t ht, e, fun _ hR ↦ (hR.resolve_right fun hx ↦ hx.1 h.1).2 t ht⟩⟩)
    fun h ↦ ⟨h.1, effects_mono (fun _ ht ↦ ⟨ht.1, e, fun R hR ↦ ht.2 R (hR.resolve_left fun hx ↦ h.1 hx.1).2⟩) _ (effects_meet h.2)⟩

/-- No step of the host changes the FS base. -/
theorem stepOn_fs {exe : Executable} {P : MachineState → Prop} {s : MachineState} (h : Host.stepOn exe s P) : Host.stepOn exe s fun t ↦ P t ∧ t.data.fsBase = s.data.fsBase :=
  h.imp (fun h ↦ ⟨h.1, fun t ht ↦ ⟨h.2 t ht, Host.library.fs s t ht⟩⟩) fun h ↦ ⟨h.1, step1_fsBase h.2⟩

/-- **The guard hides nothing**: from a state with the thread's base, a run is one of `Host.stepOn`, and its end has the base. -/
theorem _root_.Eventually.atBase {exe : Executable} {P : MachineState → Prop} {s : MachineState} (h : Eventually (step1 exe) P s) (hb : s.data.fsBase = Host.tp) :
    Eventually (Host.stepOn exe) (fun t ↦ P t ∧ t.data.fsBase = Host.tp) s := by
  induction h with
  | done s h => exact .done _ ⟨h, hb⟩
  | step s mid h _ ih => exact .step _ _ (stepOn_fs (h hb)) fun t ht ↦ ih t ht.1 (ht.2.trans hb)

theorem _root_.Eventually.guard {exe : Executable} {P : MachineState → Prop} {s : MachineState} (h : Eventually (Host.stepOn exe) P s) : Eventually (step1 exe) P s := by
  induction h with
  | done s h => exact .done _ h
  | step s mid h _ ih => exact .step _ mid (fun _ ↦ h) ih

/-- From a state with another base than the thread's, the guarded step holds for every set. So only the states with the thread's base need a run. -/
theorem _root_.Eventually.ofThread {exe : Executable} {P : MachineState → Prop} {s : MachineState} (h : s.data.fsBase = Host.tp → Eventually (step1 exe) P s) : Eventually (step1 exe) P s := by
  by_cases hb : s.data.fsBase = Host.tp
  · exact h hb
  · exact .step _ (fun _ ↦ False) (fun h ↦ (hb h).elim) fun _ h ↦ h.elim

/-- A run keeps the thread's base to its end. -/
theorem _root_.Eventually.keepsBase {exe : Executable} {P : MachineState → Prop} {s : MachineState} (h : Eventually (step1 exe) P s) :
    Eventually (step1 exe) (fun t ↦ P t ∧ t.data.fsBase = s.data.fsBase) s :=
  .ofThread fun hb ↦ (eventually_weaken _ _ _ _ (fun _ h ↦ ⟨h.1, h.2.trans hb.symm⟩) (h.atBase hb)).guard

/-- With no entry the host's step is the machine's. -/
theorem stepOn_empty (h : ∀ a, ¬ Host.library.entry a) (exe : Executable) : Host.stepOn exe = _root_.step1 exe := by
  funext s Q
  exact propext ⟨fun h' ↦ h'.elim (fun x ↦ (h _ x.1).elim) (·.2), fun h' ↦ .inr ⟨h _, h'⟩⟩

end

/-! ## The program alone -/

/-- **The program of `h` with no library beside it**, in the same thread. -/
@[expose, instance_reducible] public def _root_.Host.alone (h : Host) : Host where
  prog := h.prog
  layout := h.layout
  addr_determines_offset := h.addr_determines_offset
  library := .none _ _
  refuses := h.refuses
  tp := h.tp
  secs := h.secs
  secs_law := h.secs_law

public section

/-- A run of a host with no library is one of the machine alone, from each state with the thread's base. -/
theorem _root_.Eventually.ofNone [Host] (hl : ∀ a, ¬ Host.library.entry a) {P : MachineState → Prop} {s : MachineState} (h : Eventually (step1 Host.exe) P s)
    (hb : s.data.fsBase = Host.tp) : Eventually (_root_.step1 Host.exe) P s := by
  have h' := h.atBase hb
  rw [stepOn_empty hl] at h'
  exact eventually_weaken _ _ _ _ (fun _ h ↦ h.1) h'

/-- **What a run of the program alone reaches, the run beside the library reaches.** -/
theorem _root_.Eventually.ofAlone {h : Host} {P : MachineState → Prop} {s : MachineState} (hr : Eventually (@step1 h.alone (@Host.exe h.alone)) P s) :
    Eventually (@step1 h (@Host.exe h)) P s :=
  @Eventually.ofThread h _ _ _ fun hb ↦ @Eventually.beside h _ _ (@Eventually.ofNone h.alone (fun _ h ↦ h) _ _ hr hb)

/-- A function proved with no library beside the program keeps its contract beside one. -/
theorem Spec.ofAlone {h : Host} {entry : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} (hs : @Spec h.alone entry P Q) : @Spec h entry P Q :=
  fun m hm ↦ (hs m hm).ofAlone

theorem Placed.alone [h : Host] {F : List Directive} {k : Nat} (hp : Placed F k) : @Placed h.alone F k := hp

end

end NativeRustcX64
