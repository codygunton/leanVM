module

public import Elf.X64.Frame
import all Elf.X64.Frame
import ProverAsm.Heavy

/-!
# A host whose runs cannot step past given places

`Host.mask M`: the program with the directives at the indices `M` replaced by data of the same size. The addresses and the labels are the same (`mask_addrOf`,
`mask_labels`), each function that has no directive of positive size in `M` is placed where it was (`Placed.mask`), and `DfKept` stays (`DfKept.mask`).

No step is possible at an address of replaced code (`mask_stuck`), and each other step is the step of the first host. So a run of the masked host is a run of the first
host that does not step past such an address (`eventually_unmask`, `eventually_mask`). The theorems on the prover's code hold for every host. Used at `Host.mask M`, they
say of the first host's run also that it did not pass `M` before its end.

What they ask of the code outside the prover, its contracts, must then hold at `Host.mask M`. By `eventually_mask` this is a fact on the first host's own
steps: the call ends as its contract says and no step of it starts at `M`. It does not follow from the contract at the first host, which does not say through
which addresses a call runs.
-/

namespace NativeRustcX64

open Kraken (Layout Labels ZeroSizePrefix)

@[expose] public section

/-- `n` bytes of data in the place of a directive. -/
def dataOf (n : Nat) : Directive := .byteArray ⟨Array.replicate n 0⟩

/-- The directive at `i`, of size `n`, or data of its size. -/
def maskAt (M : Nat → Prop) [DecidablePred M] (n i : Nat) (d : Directive) : Directive := if M i ∧ 0 < n then dataOf n else d

/-- The program with the directives at the indices `M` replaced by data. -/
def maskProg [Host] (M : Nat → Prop) [DecidablePred M] : Program := Host.prog.mapIdx fun i d ↦ maskAt M (Host.layout.size i) i d

/-- Its layout: the same sizes. -/
@[instance_reducible] def maskLayout [Host] (M : Nat → Prop) [DecidablePred M] : Layout (maskProg M) where
  start := Host.layout.start
  instrSize := Host.layout.instrSize
  instrSize_pos := Host.layout.instrSize_pos
  alignSize := Host.layout.alignSize

/-- The code at the address `a` is all masked, or there is none. -/
def ExitAt [Host] (M : Nat → Prop) (a : Int64) : Prop := ∀ k, k < Host.prog.length → Host.addrOf k = a → 0 < Host.layout.size k → M k

/-- Steps of the host that do not leave an address of `ExitAt`. A call of the library is a step: the mask is on the program. -/
def rawOff [Host] (M : Nat → Prop) (st : MachineState) (next : MachineState → Prop) : Prop :=
  (Host.library.entry st.pc ∧ ∀ t, Host.library.ans st t → next t) ∨ (¬ Host.library.entry st.pc ∧ ¬ ExitAt M st.pc ∧ _root_.step1 Host.exe st next)

/-- **Steps of the run's thread that do not leave an address of `ExitAt`.** -/
def stepOff [Host] (M : Nat → Prop) (st : MachineState) (next : MachineState → Prop) : Prop := st.data.fsBase = Host.tp → rawOff M st next

end

public section

section
variable [Host] {M : Nat → Prop} [DecidablePred M]

theorem maskProg_getElem? (i : Nat) : (maskProg M)[i]? = Host.prog[i]?.map (maskAt M (Host.layout.size i) i) := by
  unfold maskProg
  rw [List.getElem?_mapIdx]

theorem maskProg_length : (maskProg M).length = Host.prog.length := List.length_mapIdx

theorem mask_size (i : Nat) : (maskLayout M).size i = Host.layout.size i := by
  have e := maskProg_getElem? (M := M) i
  unfold Layout.size
  rw [e]
  cases hd : Host.prog[i]? with
  | none => rfl
  | some d =>
    rw [Option.map_some]
    unfold maskAt
    by_cases h : M i ∧ 0 < Host.layout.size i
    · rw [ite_eq_left h]
      show (ByteArray.mk (Array.replicate (Host.layout.size i) 0)).size = _
      rw [ByteArray.size, Array.size_replicate]
      unfold Layout.size
      rw [hd]
    · rw [ite_eq_right h]
      cases d <;> rfl

theorem mask_sizes : ((maskLayout M).apply (maskProg M)).program.map (·.size) = Host.exe.program.map (·.size) := by
  refine List.ext_getElem? fun i ↦ ?_
  rw [List.getElem?_map, List.getElem?_map, Host.exe_getElem?]
  have h := Layout.apply_getElem? (maskProg M) (l := maskLayout M) i
  rw [show ((maskLayout M).apply (maskProg M)).program[i]? = _ from h, maskProg_getElem?]
  cases Host.prog[i]? with
  | none => rfl
  | some d => simp only [Option.map_some, mask_size]

theorem mask_sizeBefore (n : Nat) : ((maskLayout M).apply (maskProg M)).sizeBefore n = Host.exe.sizeBefore n := by
  unfold Kraken.Executable.sizeBefore
  rw [List.map_take, List.map_take, mask_sizes]

theorem mask_addr (n : Nat) : ((maskLayout M).apply (maskProg M)).addrOf n = Host.exe.addrOf n := by
  unfold Kraken.Executable.addrOf
  rw [mask_sizeBefore]
  rfl

end

@[expose] public section

/-- **The masked host**, beside the same library: an entry of the library has no code before or after. -/
@[instance_reducible] def _root_.Host.mask (H : Host) (M : Nat → Prop) [DecidablePred M] : Host where
  prog := maskProg M
  layout := maskLayout M
  tp := H.tp
  refuses := H.refuses
  library :=
    { entry := H.library.entry
      ans := H.library.ans
      off := fun k d hd hz he ↦ by
        rw [maskProg_getElem?] at hd
        obtain ⟨d', hd', rfl⟩ := Option.map_eq_some_iff.1 hd
        rw [mask_size] at hz
        rw [mask_addr] at he
        unfold maskAt
        split
        · trivial
        · exact H.library.off k d' hd' hz he
      fs := H.library.fs }
  addr_determines_offset j k h := by
    rw [mask_sizeBefore, mask_sizeBefore]
    rw [mask_addr, mask_addr] at h
    exact H.addr_determines_offset j k h
  secs := H.secs
  secs_law s hs := by
    obtain ⟨hp, k, n, h1, h2, h3⟩ := H.secs_law s hs
    exact ⟨hp, k, n, by rw [maskProg_length]; exact h1, by rw [mask_addr]; exact h2,
      by rw [mask_sizeBefore, mask_sizeBefore]; exact h3⟩

end

section
variable [H : Host] {M : Nat → Prop} [DecidablePred M]

theorem mask_addrOf (n : Nat) : @Host.addrOf (H.mask M) n = Host.addrOf n := mask_addr n

theorem mask_label (i : Nat) (d : Directive) (l : Label) (hd : Host.prog[i]? = some d) : (maskAt M (Host.layout.size i) i d).isLabel l = d.isLabel l := by
  unfold maskAt
  split
  · next h =>
    cases d with
    | label l' => exact absurd h.2 (by simp [Layout.size, hd])
    | _ => rfl
  · rfl

/-- **The labels are the same.** -/
theorem mask_labels : Kraken.Executable.labels (@Host.exe (H.mask M)) = Kraken.Executable.labels Host.exe := by
  have h : ∀ l, (Kraken.Executable.labels (@Host.exe (H.mask M))).label? l = (Kraken.Executable.labels Host.exe).label? l := fun l ↦ by
    have g : ∀ e : _root_.Executable, (Kraken.Executable.labels e).label? l =
        (e.withAddresses.map fun c ↦ if c.directive.isLabel l then some c.addr else none).findSome? id := fun e ↦ by
      rw [List.findSome?_map]
      rfl
    rw [g, g]
    congr 1
    refine List.ext_getElem? fun i ↦ ?_
    rw [List.getElem?_map, List.getElem?_map, Kraken.Executable.getElem?_withAddresses_eq, Kraken.Executable.getElem?_withAddresses_eq, Host.exe_getElem?,
      @Host.exe_getElem? (H.mask M), show (H.mask M).prog[i]? = _ from maskProg_getElem? i]
    cases hd : Host.prog[i]? with
    | none => rfl
    | some d =>
      simp only [Option.map_some, mask_label i d l hd]
      rw [show (@Host.exe (H.mask M)).addrOf i = Host.exe.addrOf i from mask_addr i]
  show (⟨_⟩ : Labels) = ⟨_⟩
  exact congrArg Labels.mk (funext h)

end

/-! ## A step -/

section
variable [Host]

/-- **A step at a directive of positive size.** -/
theorem step_at {k : Nat} {d : Directive} (hd : Host.prog[k]? = some d) (hz : 0 < Host.layout.size k) {m : MachineData} {Q : MachineState → Prop} :
    _root_.step1 Host.exe ⟨m, Host.addrOf k⟩ Q ↔
      (@Directives.interp (Kraken.Executable.labels Host.exe) [{directive := d, size := Host.layout.size k}] m (Host.addrOf k) fun pc s ↦ .done ⟨s, pc⟩).All Q := by
  unfold _root_.step1 _root_.Executable.step
  dsimp only
  rw [show Host.exe = Host.prog.toExecutable from rfl, Directives.interp_directivesAtAddress_of_zeroSizePrefix (p := Host.prog)
    (Host.directivesAtAddress_addrOf hd hz)]

/-- **A step at an address with no code** changes nothing. -/
theorem step_none {a : Int64} (h : ∀ k, k < Host.prog.length → Host.addrOf k = a → Host.layout.size k = 0) {m : MachineData} {Q : MachineState → Prop} :
    _root_.step1 Host.exe ⟨m, a⟩ Q ↔ Q ⟨m, a⟩ := by
  have hz : ZeroSizePrefix (Host.exe.directivesAtAddress a) [] := ⟨_, (List.append_nil _).symm, fun c hc ↦ by
    unfold Kraken.Executable.directivesAtAddress at hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
    have ha : x.addr = a := by simpa using List.all_eq_true.1 List.all_takeWhile x hx
    have hm : x ∈ Host.exe.withAddresses := (List.dropWhile_sublist _).subset ((List.takeWhile_sublist _).subset hx)
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hm
    rw [Kraken.Executable.getElem?_withAddresses_eq, Host.exe_getElem?] at hk
    cases hd : Host.prog[k]? with
    | none => rw [hd] at hk; cases hk
    | some d =>
      rw [hd] at hk
      obtain rfl := Option.some.inj hk
      exact h k (List.getElem?_eq_some_iff.1 hd).1 ha⟩
  unfold _root_.step1 _root_.Executable.step
  dsimp only
  rw [show Host.exe = Host.prog.toExecutable from rfl, Directives.interp_directivesAtAddress_of_zeroSizePrefix (p := Host.prog) hz]
  exact Iff.rfl

end

section
variable [H : Host] {M : Nat → Prop} [DecidablePred M]

/-- **No step from masked code**: `step1` holds there for no postcondition. -/
theorem mask_stuck {k : Nat} (hl : k < Host.prog.length) (hz : 0 < Host.layout.size k) (hM : M k) {m : MachineData} {Q : MachineState → Prop} :
    ¬ _root_.step1 (@Host.exe (H.mask M)) ⟨m, Host.addrOf k⟩ Q := fun h ↦ by
  have hd' : (H.mask M).prog[k]? = some (dataOf (Host.layout.size k)) := by
    rw [show (H.mask M).prog[k]? = _ from maskProg_getElem? k, List.getElem?_eq_getElem hl, Option.map_some, maskAt, ite_eq_left ⟨hM, hz⟩]
  rw [← mask_addrOf (M := M) k] at h
  have h' := (@step_at (H.mask M) k _ hd' (by rw [show (H.mask M).layout.size k = _ from mask_size k]; exact hz) m Q).1 h
  have hne : (ByteArray.mk (Array.replicate (Host.layout.size k) 0)).isEmpty = false := by
    simp only [ByteArray.isEmpty, ByteArray.size, Array.size_replicate, beq_eq_false_iff_ne, ne_eq]
    omega
  simp only [dataOf, Directives.interp, Directive.interp, hne, Bool.false_eq_true, ↓reduceIte] at h'
  exact h'

/-- **A step of the masked program** is a step of the first one, not at masked code, or the address has no code and the state stays. -/
theorem step_mask_raw {st : MachineState} {Q : MachineState → Prop} (h : _root_.step1 (@Host.exe (H.mask M)) st Q) :
    (ExitAt M st.pc ∧ Q st ∧ ∀ Q' : MachineState → Prop, Q' st → _root_.step1 (@Host.exe (H.mask M)) st Q') ∨ (¬ ExitAt M st.pc ∧ _root_.step1 Host.exe st Q) := by
  obtain ⟨m, a⟩ := st
  by_cases hk : ∃ k, k < Host.prog.length ∧ Host.addrOf k = a ∧ 0 < Host.layout.size k
  · obtain ⟨k, hl, rfl, hz⟩ := hk
    have hd : Host.prog[k]? = some Host.prog[k] := List.getElem?_eq_getElem hl
    have hd' : (H.mask M).prog[k]? = some (maskAt M (Host.layout.size k) k Host.prog[k]) := by
      rw [show (H.mask M).prog[k]? = _ from maskProg_getElem? k, hd]
      rfl
    rw [← mask_addrOf (M := M) k] at h
    have h' := (@step_at (H.mask M) k _ hd' (by rw [show (H.mask M).layout.size k = _ from mask_size k]; exact hz) m Q).1 h
    rw [mask_labels, show (H.mask M).layout.size k = _ from mask_size k, mask_addrOf] at h'
    by_cases hM : M k
    · exact absurd (mask_addrOf (M := M) k ▸ h) (mask_stuck hl hz hM)
    · unfold maskAt at h'
      rw [ite_eq_right fun h ↦ hM h.1] at h'
      exact .inr ⟨fun hx ↦ hM (hx k hl rfl hz), (step_at hd hz).2 h'⟩
  · have h0 : ∀ k, k < Host.prog.length → Host.addrOf k = a → Host.layout.size k = 0 := fun k hl ha ↦ Nat.eq_zero_of_not_pos fun hz ↦ hk ⟨k, hl, ha, hz⟩
    refine .inl ⟨fun k hl ha hz ↦ absurd hz (by rw [h0 k hl ha]; exact Nat.lt_irrefl 0), ?_⟩
    have e : ∀ Q' : MachineState → Prop, _root_.step1 (@Host.exe (H.mask M)) ⟨m, a⟩ Q' ↔ Q' ⟨m, a⟩ := fun Q' ↦ @step_none (H.mask M) a (fun k hl ha ↦ by
      rw [show (H.mask M).layout.size k = _ from mask_size k]
      exact h0 k (lt_of_lt_of_eq hl maskProg_length) ((mask_addrOf k).symm.trans ha)) m Q'
    exact ⟨(e Q).1 h, fun Q' ↦ (e Q').2⟩

/-- **A step of the masked host** is a step of the first one that does not leave masked code, or the address has no code and the state stays. -/
theorem step_mask {st : MachineState} {Q : MachineState → Prop} (h : @NativeRustcX64.step1 (H.mask M) (@Host.exe (H.mask M)) st Q) :
    (ExitAt M st.pc ∧ Q st ∧ ∀ Q' : MachineState → Prop, Q' st → @NativeRustcX64.step1 (H.mask M) (@Host.exe (H.mask M)) st Q') ∨ stepOff M st Q := by
  by_cases hb : st.data.fsBase = H.tp
  · rcases h (hb : st.data.fsBase = (H.mask M).tp) with h | ⟨hl, h⟩
    · exact .inr fun _ ↦ .inl h
    · rcases step_mask_raw h with ⟨h1, h2, h3⟩ | h
      · exact .inl ⟨h1, h2, fun Q' hq _ ↦ .inr ⟨hl, h3 Q' hq⟩⟩
      · exact .inr fun _ ↦ .inr ⟨hl, h⟩
  · exact .inr fun h ↦ absurd h hb

/-- **A run of the masked host** is a run of the first one that does not step past `M`. -/
theorem eventually_unmask {P : MachineState → Prop} {st : MachineState} (h : Eventually (@NativeRustcX64.step1 (H.mask M) (@Host.exe (H.mask M))) P st) : Eventually (stepOff M) P st := by
  induction h with
  | done s hp => exact .done _ hp
  | step s mid hs _ ih =>
    rcases step_mask hs with ⟨-, hm, -⟩ | hs
    · exact ih s hm
    · exact .step _ mid hs ih

/-- **A step that is not at masked code** is a step of the masked host. -/
theorem mask_step1 {st : MachineState} {Q : MachineState → Prop} (h : ¬ ExitAt M st.pc ∧ _root_.step1 Host.exe st Q) : _root_.step1 (@Host.exe (H.mask M)) st Q := by
  obtain ⟨m, a⟩ := st
  obtain ⟨hx, h⟩ := h
  obtain ⟨k, hl, ha, hz, hM⟩ : ∃ k, k < Host.prog.length ∧ Host.addrOf k = a ∧ 0 < Host.layout.size k ∧ ¬ M k :=
    Classical.byContradiction fun hn ↦ hx fun k hl ha hz ↦ Classical.byContradiction fun hM ↦ hn ⟨k, hl, ha, hz, hM⟩
  obtain rfl : Host.addrOf k = a := ha
  have hd : Host.prog[k]? = some Host.prog[k] := List.getElem?_eq_getElem hl
  have hd' : (H.mask M).prog[k]? = some Host.prog[k] := by
    rw [show (H.mask M).prog[k]? = _ from maskProg_getElem? k, hd, Option.map_some, maskAt, ite_eq_right fun h ↦ hM h.1]
  have h' := (step_at hd hz).1 h
  rw [← mask_addrOf (M := M) k]
  refine (@step_at (H.mask M) k _ hd' (by rw [show (H.mask M).layout.size k = _ from mask_size k]; exact hz) m Q).2 ?_
  rw [mask_labels, show (H.mask M).layout.size k = _ from mask_size k, mask_addrOf]
  exact h'

/-- **A step that does not leave masked code** is a step of the masked host. -/
theorem stepOff.mask {st : MachineState} {Q : MachineState → Prop} (h : stepOff M st Q) : @NativeRustcX64.step1 (H.mask M) (@Host.exe (H.mask M)) st Q := fun hb ↦
  (h (hb : st.data.fsBase = H.tp)).imp id fun h ↦ ⟨h.1, mask_step1 h.2⟩

/-- **The two runs are the same**: a run of the masked host is a run of the first one that does not step from `M`, and the other way round. So a fact on the
masked host is a fact on the first host's own steps. -/
theorem eventually_mask {P : MachineState → Prop} {st : MachineState} : Eventually (@NativeRustcX64.step1 (H.mask M) (@Host.exe (H.mask M))) P st ↔ Eventually (stepOff M) P st := by
  refine ⟨eventually_unmask, fun h ↦ ?_⟩
  induction h with
  | done s hp => exact .done _ hp
  | step s mid hs _ ih => exact .step _ mid hs.mask ih

/-- **A run that does not step from a state of `Bad`**, if each address of such a state is masked and is no entry of the library. -/
theorem eventually_guarded {Bad P : MachineState → Prop} (hB : ∀ st, Bad st → ExitAt M st.pc ∧ ¬ Host.library.entry st.pc) {st : MachineState}
    (h : Eventually (@NativeRustcX64.step1 (H.mask M) (@Host.exe (H.mask M))) P st) :
    Eventually (fun st next ↦ st.data.fsBase = Host.tp → ¬ Bad st ∧ Host.step st next) P st := by
  have h1 := eventually_unmask h
  clear h
  induction h1 with
  | done s hp => exact .done _ hp
  | step s mid hs _ ih =>
    refine .step _ mid (fun ht ↦ ?_) ih
    rcases hs ht with h | h
    · exact ⟨fun hb ↦ (hB s hb).2 h.1, .inl h⟩
    · exact ⟨fun hb ↦ h.2.1 (hB s hb).1, .inr ⟨h.1, h.2.2⟩⟩

/-- A run of the thread, from a state with its base, needs no guard: no step changes the base. -/
theorem eventually_unguard {I P : MachineState → Prop} {s : MachineState} (hb : s.data.fsBase = Host.tp)
    (h : Eventually (fun st next ↦ st.data.fsBase = Host.tp → I st ∧ Host.step st next) P s) :
    Eventually (fun st next ↦ I st ∧ Host.step st next) P s := by
  induction h with
  | done s h => exact .done s h
  | step s mid hs _ ih => exact .step s _ ⟨(hs hb).1, stepOn_fs (hs hb).2⟩ fun t ht ↦ ih t ht.1 (ht.2.trans hb)

/-- The direction flag's premise goes to the masked host. -/
theorem DfKept.mask (h : DfKept) : @DfKept (H.mask M) := fun s Q hs ↦ by
  rcases step_mask hs with ⟨-, hq, hs⟩ | hs
  · exact hs _ ⟨hq, rfl⟩
  · refine stepOff.mask fun hb ↦ ?_
    have h' := h s Q (fun _ ↦ (hs hb).imp id fun h ↦ ⟨h.1, h.2.2⟩) hb
    rcases hs hb with h1 | h1
    · exact .inl ⟨h1.1, (h'.resolve_right fun h ↦ h.1 h1.1).2⟩
    · exact .inr ⟨h1.1, h1.2.1, (h'.resolve_left fun h ↦ h1.1 h.1).2⟩

/-- **A function with no masked directive is placed where it was.** A directive without size is never replaced. -/
theorem Placed.mask {F : List Directive} {k : Nat} (h : Placed F k) (hM : ∀ i < F.length, 0 < Host.layout.size (k + i) → ¬ M (k + i)) :
    @Placed (H.mask M) F k := by
  refine ⟨List.isInfixAt_iff_getElem?.2 fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · rw [show (H.mask M).prog[k + i]? = _ from maskProg_getElem? (k + i), List.isInfixAt_iff_getElem?.1 h.1 i hi, Option.map_some, maskAt, ite_eq_right fun h ↦ hM i hi h.2 h.1]
  · have h2 := h.2 j hj
    revert h2
    cases F[j] with
    | label l =>
      intro h2
      show (H.mask M).prog.findIdx? _ = _
      have h2 : Host.prog.findIdx? (· = .label l) = some (k + j) := h2
      rw [List.findIdx?_eq_some_iff_getElem] at h2 ⊢
      obtain ⟨hl, h3, h4⟩ := h2
      have e : ∀ i (hi : i < Host.prog.length), (decide (maskAt M (Host.layout.size i) i Host.prog[i] = .label l)) = decide (Host.prog[i] = .label l) := fun i hi ↦ by
        have := mask_label (M := M) i _ l (List.getElem?_eq_getElem hi)
        exact Bool.eq_iff_iff.2 (by rw [decide_eq_true_iff, decide_eq_true_iff, ← Kraken.Directive.isLabel_iff, ← Kraken.Directive.isLabel_iff, this])
      have g : ∀ i (hi : i < (maskProg M).length), (maskProg M)[i] = maskAt M (Host.layout.size i) i (Host.prog[i]'(lt_of_lt_of_eq hi maskProg_length)) := fun i hi ↦ by
        simp only [maskProg, List.getElem_mapIdx]
      refine ⟨lt_of_lt_of_eq hl maskProg_length.symm, ?_, fun i hi ↦ ?_⟩
      · show decide ((maskProg M)[k + j]'(lt_of_lt_of_eq hl maskProg_length.symm) = _) = true
        rw [g, e]
        exact h3
      · show ¬ decide ((maskProg M)[i]'(lt_of_lt_of_eq (Nat.lt_trans hi hl) maskProg_length.symm) = _) = true
        rw [g, e]
        exact h4 i hi
    | _ => exact fun _ ↦ trivial

end

end

#guard_axioms mask_stuck
#guard_axioms eventually_mask
#guard_axioms eventually_guarded
#guard_axioms Placed.mask
#guard_axioms DfKept.mask
#guard_axioms mask_labels

end NativeRustcX64
