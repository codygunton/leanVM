module

public import ProverAsm.Runtime.X64.MaskedCall
public import Bridge.ProverAsm.Statement.Runtime.Machine
public import Elf.X64.LibStep
import ProverAsm.Runtime.LibcWitness.Confine
import ProverAsm.Heavy
import Elf.X64.Sym.Cfg.Step1

/-!
# Masked code under the confined step

`step_mask_eq`: where no masked code is at the address, a step of the masked host is a step of the first one, as effects. So `step1`, `step1In` and `step1Acc` agree there.
`Under K H`: `H` has `K`'s labels and addresses, and each step of `H` is one of `K`. `mask_under`: a masked host is under the first one. `Serves K H Bad`: `H` makes each step of `K` off `Bad`. `Host.haltAt ls out`: the program
with data at `out` and at the labels `ls`, so that a run ends there (`halt_dead`). `QuietWait.of_steps`, `Safe.under`: a site's wait and its claims on the one host and on the other.
-/

namespace NativeRustcX64

open Kraken (ZeroSizePrefix Labels)
open ProverAsm.Runtime

@[expose] public section

/-- **`H` runs a part of `K`**: the same labels and addresses, and each step of `H` is one of `K`. -/
structure Under (K H : Host) : Prop where
  labels : @instLabelsOfHost H = @instLabelsOfHost K
  addr : ∀ i, @Host.addrOf H i = @Host.addrOf K i
  step : ∀ Rd Wr s P, step1In (@Host.exe H) Rd Wr s P → step1In (@Host.exe K) Rd Wr s P
  one : ∀ s P, step1 (@Host.exe H) s P → step1 (@Host.exe K) s P
  atomic : ∀ L s, @AtomicAt (@instLabelsOfHost K) (@Host.exe H) L s → @AtomicAt (@instLabelsOfHost K) (@Host.exe K) L s

theorem Under.refl (K : Host) : Under K K := ⟨rfl, fun _ ↦ rfl, fun _ _ _ _ h ↦ h, fun _ _ h ↦ h, fun _ _ h ↦ h⟩

/-- **`H` makes the steps of `K` off `Bad`**, with the same labels. -/
structure Serves (K H : Host) (Bad : Int64 → Prop) : Prop where
  labels : @instLabelsOfHost H = @instLabelsOfHost K
  step : ∀ Rd Wr s P, ¬ Bad s.pc → step1In (@Host.exe K) Rd Wr s P → step1In (@Host.exe H) Rd Wr s P
  one : ∀ s P, ¬ Bad s.pc → step1 (@Host.exe K) s P → step1 (@Host.exe H) s P
  atomic : ∀ L s, ¬ Bad s.pc → @AtomicAt (@instLabelsOfHost K) (@Host.exe K) L s → @AtomicAt (@instLabelsOfHost K) (@Host.exe H) L s

/-- `out` and the labels `ls`. -/
def EndsAt [Labels] (ls : List Label) (out a : Int64) : Prop := a = out ∨ ∃ l ∈ ls, a = Kraken.label! l

/-- The host whose run ends at `out` and at the labels `ls`: data in the place of the code there. Only this file looks inside. -/
@[no_expose, instance_reducible] noncomputable def _root_.Host.haltAt (K : Host) (ls : List Label) (out : Int64) : Host :=
  @Host.mask K (AtBad (EndsAt ls out)) fun _ ↦ Classical.propDecidable _

theorem halt_inst {K : Host} {ls : List Label} {out : Int64} : @instLabelsOfHost (K.haltAt ls out) = @instLabelsOfHost K := mask_inst

end

public section

section
variable [Host]

/-- The effects of a step at a directive of positive size. -/
theorem step_eq {k : Nat} {d : Directive} (hd : Host.prog[k]? = some d) (hz : 0 < Host.layout.size k) {m : MachineData} :
    _root_.Executable.step Host.exe ⟨m, Host.addrOf k⟩ .done =
      @Directives.interp (Kraken.Executable.labels Host.exe) [{directive := d, size := Host.layout.size k}] m (Host.addrOf k) fun pc s ↦ .done ⟨s, pc⟩ := by
  unfold _root_.Executable.step
  dsimp only
  rw [show Host.exe = Host.prog.toExecutable from rfl, Directives.interp_directivesAtAddress_of_zeroSizePrefix (p := Host.prog) (Host.directivesAtAddress_addrOf hd hz)]

/-- There is none where there is no code. -/
theorem step_eq_none {a : Int64} (h : ∀ k, k < Host.prog.length → Host.addrOf k = a → Host.layout.size k = 0) {m : MachineData} :
    _root_.Executable.step Host.exe ⟨m, a⟩ .done = .done ⟨m, a⟩ := by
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
  unfold _root_.Executable.step
  dsimp only
  rw [show Host.exe = Host.prog.toExecutable from rfl, Directives.interp_directivesAtAddress_of_zeroSizePrefix (p := Host.prog) hz]
  rfl

end

section
variable [H : Host] {M : Nat → Prop} [DecidablePred M]

/-- **Where no masked code is at the address, the two hosts make the same step**, as effects. -/
theorem step_mask_eq {s : MachineState} (h : ∀ k, k < Host.prog.length → Host.addrOf k = s.pc → 0 < Host.layout.size k → ¬ M k) :
    _root_.Executable.step (@Host.exe (H.mask M)) s .done = _root_.Executable.step Host.exe s .done := by
  obtain ⟨m, a⟩ := s
  by_cases hk : ∃ k, k < Host.prog.length ∧ Host.addrOf k = a ∧ 0 < Host.layout.size k
  · obtain ⟨k, hl, rfl, hz⟩ := hk
    have hM := h k hl rfl hz
    have hd : Host.prog[k]? = some Host.prog[k] := List.getElem?_eq_getElem hl
    have hd' : (H.mask M).prog[k]? = some Host.prog[k] := by
      rw [show (H.mask M).prog[k]? = _ from maskProg_getElem? k, hd, Option.map_some, maskAt, ite_eq_right fun h ↦ hM h.1]
    have e := @step_eq (H.mask M) k _ hd' (by rw [show (H.mask M).layout.size k = _ from mask_size k]; exact hz) m
    rw [mask_labels, show (H.mask M).layout.size k = _ from mask_size k, mask_addrOf] at e
    rw [e, step_eq hd hz]
  · have h0 : ∀ k, k < Host.prog.length → Host.addrOf k = a → Host.layout.size k = 0 := fun k hl ha ↦ Nat.eq_zero_of_not_pos fun hz ↦ hk ⟨k, hl, ha, hz⟩
    rw [step_eq_none h0]
    exact @step_eq_none (H.mask M) a (fun k hl ha ↦ by
      rw [show (H.mask M).layout.size k = _ from mask_size k]
      exact h0 k (lt_of_lt_of_eq hl maskProg_length) ((mask_addrOf k).symm.trans ha)) m

/-- **The confined step off the masked code.** -/
theorem step1In_mask {Rd Wr : BitVec 64 → Prop} {s : MachineState} {P : MachineState → Prop} (h : ∀ k, k < Host.prog.length → Host.addrOf k = s.pc → 0 < Host.layout.size k → ¬ M k) :
    step1In (@Host.exe (H.mask M)) Rd Wr s P ↔ step1In Host.exe Rd Wr s P := by
  unfold step1In
  rw [step_mask_eq h]

/-- **A masked host is under the first one.** -/
theorem mask_under : Under H (H.mask M) where
  labels := mask_inst
  addr := mask_addrOf
  step Rd Wr s P hs := by
    by_cases h : ∀ k, k < Host.prog.length → Host.addrOf k = s.pc → 0 < Host.layout.size k → ¬ M k
    · exact (step1In_mask h).1 hs
    · simp only [Classical.not_forall] at h
      obtain ⟨k, hl, ha, hz, hM⟩ := h
      obtain ⟨m, a⟩ := s
      obtain rfl : Host.addrOf k = a := ha
      exact absurd (ProverAsm.Runtime.LibcWitness.allIn_all hs) (mask_stuck hl hz (Classical.not_not.1 hM))
  one s P hs := (step_mask hs).elim (fun ⟨_, h1, h2⟩ ↦ by
    by_cases h : ∀ k, k < Host.prog.length → Host.addrOf k = s.pc → 0 < Host.layout.size k → ¬ M k
    · unfold step1 at hs ⊢
      rwa [step_mask_eq h] at hs
    · simp only [Classical.not_forall] at h
      obtain ⟨k, hl, ha, hz, hM⟩ := h
      obtain ⟨m, a⟩ := s
      obtain rfl : Host.addrOf k = a := ha
      exact absurd hs (mask_stuck hl hz (Classical.not_not.1 hM))) And.right
  atomic L s := by
    rintro ⟨k, i, sz, h1, h2, h3, a, ha, hf⟩
    have e : ∀ n, (@Host.exe (H.mask M)).addrOf n = Host.exe.addrOf n := mask_addrOf
    rw [e, e] at hf
    rw [e] at h3
    refine ⟨k, i, sz, ?_, h2, h3, a, ha, hf⟩
    rw [@Host.exe_getElem? (H.mask M), show (H.mask M).prog[k]? = _ from maskProg_getElem? k] at h1
    rw [Host.exe_getElem?]
    cases hd : Host.prog[k]? with
    | none => rw [hd] at h1; cases h1
    | some d =>
      rw [hd] at h1
      simp only [Option.map_some, Option.some.injEq, Kraken.Sized.mk.injEq] at h1 ⊢
      obtain ⟨h1, h4⟩ := h1
      refine ⟨?_, (mask_size k).symm.trans h4⟩
      unfold maskAt at h1
      split at h1
      · cases h1
      · exact h1

end

/-- **The run of `haltAt` ends there.** -/
theorem halt_dead [H : Host] {ls : List Label} {out : Int64} {u : MachineState} (h : EndsAt ls out u.pc) : LibStep.Dead (H.haltAt ls out) u := by
  obtain ⟨m, a⟩ := u
  intro Q hQ
  by_cases hk : ∃ i, i < Host.prog.length ∧ Host.addrOf i = a ∧ 0 < Host.layout.size i
  · obtain ⟨i, hl, rfl, hz⟩ := hk
    exact absurd hQ (mask_stuck hl hz h)
  · refine (@step_none (H.haltAt ls out) a (fun i hl ha ↦ ?_) m _).2 rfl
    rw [show (H.haltAt ls out).layout.size i = _ from mask_size i]
    exact Nat.eq_zero_of_not_pos fun hz ↦ hk ⟨i, lt_of_lt_of_eq hl maskProg_length, (mask_addrOf i).symm.trans ha, hz⟩

/-- **The host whose run ends there has the same library.** So a contract on the answers at an entry of the library holds on both hosts. -/
theorem halt_library [H : Host] {ls : List Label} {out : Int64} :
    (∀ a, (@Host.library (H.haltAt ls out)).entry a ↔ Host.library.entry a) ∧ ∀ s t, (@Host.library (H.haltAt ls out)).ans s t ↔ Host.library.ans s t := ⟨fun _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl⟩

/-- **What a run beside the library gives on the host whose run ends there**: the same end, or the run stands where it ends. So a contract of a function of the program goes over only up to this second
case. The contract does not rule it out, as it does not say where the run goes. The function's own proof does, on the host where its code is (`Placed.halt`). -/
theorem halt_run [H : Host] {ls : List Label} {out : Int64} {P : MachineState → Prop} {s : MachineState} (h : Eventually Host.step P s) :
    Eventually (@Host.step (H.haltAt ls out)) (fun st ↦ P st ∨ EndsAt ls out st.pc) s := by
  induction h with
  | done s h => exact .done _ (.inl h)
  | step s mid h _ ih =>
    by_cases hb : EndsAt ls out s.pc
    · exact .done _ (.inr hb)
    refine .step _ mid (h.imp id fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩) ih
    unfold step1 at h2 ⊢
    exact (@step_mask_eq H _ (fun _ ↦ Classical.propDecidable _) s fun k _ e _ hM ↦ hb (e ▸ hM)).symm ▸ h2

section
variable [H : Host] {M : Nat → Prop} [DecidablePred M]

/-- An atomic instruction off the masked code is one of the masked host. -/
theorem atomic_mask {L : List (BitVec 64 × Nat)} {s : MachineState} (h : ∀ k, Host.addrOf k = s.pc → 0 < Host.layout.size k → ¬ M k) (ha : AtomicAt Host.exe L s) :
    @AtomicAt (@instLabelsOfHost H) (@Host.exe (H.mask M)) L s := by
  obtain ⟨k, i, sz, h1, h2, h3, a, ha, hf⟩ := ha
  have e : ∀ n, (@Host.exe (H.mask M)).addrOf n = Host.exe.addrOf n := mask_addrOf
  refine ⟨k, i, sz, ?_, h2, (e k).trans h3, a, ha, by rw [e, e]; exact hf⟩
  rw [Host.exe_getElem?] at h1
  rw [@Host.exe_getElem? (H.mask M), show (H.mask M).prog[k]? = _ from maskProg_getElem? k]
  cases hd : Host.prog[k]? with
  | none => rw [hd] at h1; cases h1
  | some d =>
    rw [hd] at h1
    simp only [Option.map_some, Option.some.injEq, Kraken.Sized.mk.injEq] at h1 ⊢
    exact ⟨by rw [maskAt, ite_eq_right fun hm ↦ h k h3 hm.2 hm.1]; exact h1.1, (mask_size k).trans h1.2⟩

/-- Where the masked host has an atomic instruction, no masked code is at the address. -/
theorem atomic_off {L : List (BitVec 64 × Nat)} {s : MachineState} (ha : @AtomicAt (@instLabelsOfHost H) (@Host.exe (H.mask M)) L s) :
    ∀ k, Host.addrOf k = s.pc → 0 < Host.layout.size k → ¬ M k := by
  obtain ⟨n, i, sz, h1, h2, h3, -⟩ := ha
  have h3 : Host.addrOf n = s.pc := (mask_addrOf (M := M) n).symm.trans h3
  rw [@Host.exe_getElem? (H.mask M), show (H.mask M).prog[n]? = _ from maskProg_getElem? n] at h1
  intro k e hz hM
  cases hd : Host.prog[n]? with
  | none => rw [hd] at h1; cases h1
  | some d =>
    rw [hd] at h1
    simp only [Option.map_some, Option.some.injEq, Kraken.Sized.mk.injEq] at h1
    have hz' : 0 < Host.layout.size n := by rw [← mask_size (M := M) n]; exact lt_of_lt_of_eq h2 h1.2.symm
    obtain rfl := addr_unique hz hz' (e.trans h3.symm)
    have h1 := h1.1
    rw [maskAt, ite_eq_left ⟨hM, hz⟩] at h1
    cases h1

/-- **A masked host makes the steps of the first one off the masked code.** -/
theorem mask_serves {Bad : Int64 → Prop} (h : ∀ k, M k → Bad (Host.addrOf k)) : Serves H (H.mask M) Bad where
  labels := mask_inst
  step _ _ _ _ hs := (step1In_mask fun k _ e _ hM ↦ hs (e ▸ h k hM)).2
  one s P hs hp := by
    unfold step1
    rw [step_mask_eq fun k _ e _ hM ↦ hs (e ▸ h k hM)]
    exact hp
  atomic _ _ hs := atomic_mask fun k e _ hM ↦ hs (e ▸ h k hM)

omit H in
/-- The run that ends there is a part of the program's. -/
theorem halt_self {K : Host} {ls : List Label} {out : Int64} : Under K (K.haltAt ls out) := @mask_under K _ fun _ ↦ Classical.propDecidable _

/-- **Two masks, or one of them.** -/
theorem halt_under {ls : List Label} {out : Int64} : Under (H.haltAt ls out) ((H.mask M).haltAt ls out) := by
  have hC : ∀ k, @AtBad (H.mask M) (@EndsAt (@instLabelsOfHost (H.mask M)) ls out) k ↔ AtBad (EndsAt ls out) k := fun k ↦ by
    unfold AtBad
    rw [show @instLabelsOfHost (H.mask M) = @instLabelsOfHost H from mask_inst, mask_addrOf]
  have U1 : Under H (H.mask M) := mask_under
  have U2 : Under (H.mask M) ((H.mask M).haltAt ls out) := @mask_under (H.mask M) _ (fun _ ↦ Classical.propDecidable _)
  have hi1 : @instLabelsOfHost (H.mask M) = @instLabelsOfHost H := U1.labels
  have off : ∀ {s : MachineState} {P : MachineState → Prop}, step1 (@Host.exe ((H.mask M).haltAt ls out)) s P → ∀ k, k < Host.prog.length → Host.addrOf k = s.pc → 0 < Host.layout.size k → ¬ AtBad (EndsAt ls out) k :=
    fun {s P} hs k hl e hz hM ↦ by
      obtain ⟨m, a⟩ := s
      obtain rfl : Host.addrOf k = a := e
      rw [← mask_addrOf (M := M) k] at hs
      exact @mask_stuck (H.mask M) _ (fun _ ↦ Classical.propDecidable _) k (lt_of_lt_of_eq hl maskProg_length.symm) (by rw [show (H.mask M).layout.size k = _ from mask_size k]; exact hz) ((hC k).2 hM) m P hs
  refine ⟨(U2.labels.trans hi1).trans (mask_inst (H := H)).symm, fun i ↦ (U2.addr i).trans ((U1.addr i).trans (mask_addrOf i).symm), fun Rd Wr s P hs ↦ ?_, fun s P hs ↦ ?_, fun L s hs ↦ ?_⟩
  · exact (step1In_mask (off (ProverAsm.Runtime.LibcWitness.allIn_all hs))).2 (U1.step _ _ _ _ (U2.step _ _ _ _ hs))
  · have h := U1.one _ _ (U2.one _ _ hs)
    unfold step1 Host.haltAt
    rw [step_mask_eq (off hs)]
    exact h
  · rw [show @instLabelsOfHost (H.haltAt ls out) = @instLabelsOfHost H from mask_inst] at hs ⊢
    rw [← hi1] at hs
    have h0 := @atomic_off (H.mask M) _ (fun _ ↦ Classical.propDecidable _) L s hs
    have h2 := U2.atomic _ _ hs
    rw [hi1] at h2
    refine atomic_mask (fun k e hz hM ↦ h0 k ((mask_addrOf k).trans e) (by rw [show (H.mask M).layout.size k = _ from mask_size k]; exact hz) ((hC k).2 hM)) (U1.atomic _ _ h2)

end

/-- `Under` composes. -/
theorem Under.trans {K H G : Host} (U : Under K H) (V : Under H G) : Under K G where
  labels := V.labels.trans U.labels
  addr i := (V.addr i).trans (U.addr i)
  step Rd Wr s P h := U.step Rd Wr s P (V.step Rd Wr s P h)
  one s P h := U.one s P (V.one s P h)
  atomic L s h := U.atomic L s (by have := V.atomic L s; rw [U.labels] at this; exact this h)

/-- The whole makes each step of a part. -/
theorem Under.serves {K H : Host} (U : Under K H) {Bad : Int64 → Prop} : Serves H K Bad where
  labels := U.labels.symm
  step Rd Wr s P _ h := U.step Rd Wr s P h
  one s P _ h := U.one s P h
  atomic L s _ h := by have := U.atomic L s; rw [← U.labels] at this; exact this h

/-- **The host whose run ends at `out` and at `ls` makes the other steps of each part of the program.** -/
theorem serves_halt {M K : Host} (U : Under M K) {ls : List Label} {out : Int64} : Serves K (M.haltAt ls out) (@EndsAt (@instLabelsOfHost K) ls out) := by
  have h : Serves M (M.haltAt ls out) (@EndsAt (@instLabelsOfHost M) ls out) := @mask_serves M _ (fun _ ↦ Classical.propDecidable _) (@EndsAt (@instLabelsOfHost M) ls out) fun _ h ↦ h
  have e := U.labels
  rw [← e] at h
  exact ⟨h.labels.trans e.symm, fun Rd Wr s P hb hs ↦ h.step Rd Wr s P hb (U.step Rd Wr s P hs), fun s P hb hs ↦ h.one s P hb (U.one s P hs), fun L s hb hs ↦ by
    have h1 := U.atomic L s
    have h2 := h.atomic L s hb
    rw [← e] at h1 h2
    exact h2 (h1 hs)⟩

/-- The first directive with bytes from `j` on is at the address of `j`. -/
theorem next_code [Host] {G : List Directive} {b : Nat} (hG : Placed G b) : ∀ {j : Nat}, ((G.drop j).any fun d ↦ match d with | .instr _ => true | _ => false) = true →
    ∃ n < G.length, 0 < Host.layout.size (b + n) ∧ Host.addrOf (b + j) = Host.addrOf (b + n) := by
  intro j hj
  induction h : G.length - j generalizing j with
  | zero => rw [List.drop_eq_nil_of_le (by omega)] at hj; cases hj
  | succ n ih =>
    have hl : j < G.length := by omega
    by_cases hz : 0 < Host.layout.size (b + j)
    · exact ⟨j, hl, hz, rfl⟩
    have hd : Host.prog[b + j]? = some G[j] := hG.1.getElem?_of (List.getElem?_eq_getElem hl) rfl
    rw [List.drop_eq_getElem_cons hl, List.any_cons] at hj
    have hj := (Bool.or_eq_true_iff.1 hj).resolve_left fun hi ↦ by
      revert hi hd
      cases G[j] with
      | instr i => exact fun hd _ ↦ hz (Sym.instr_size_pos hd)
      | _ => exact fun _ h ↦ absurd h Bool.false_ne_true
    obtain ⟨n, h1, h2, h3⟩ := ih hj (by omega)
    refine ⟨n, h1, h2, Eq.trans ?_ h3⟩
    have e := Host.addrOf_succ hd
    rw [Nat.eq_zero_of_not_pos hz] at e
    exact (e.trans (Int64.add_zero _)).symm

/-- **A function is at the host whose run ends in another function and at the labels `ls`**, if neither function has the other's entry label and this one has no code at a label of `ls` (`off_labels`). -/
theorem Placed.halt [H : Host] {ls : List Label} {F G : List Directive} {k b j : Nat} (hF : Placed F k) (hG : Placed G b) (ha : apart F G = true)
    (hj : ((G.drop j).any fun d ↦ match d with | .instr _ => true | _ => false) = true) (hn : ∀ i < F.length, 0 < Host.layout.size (k + i) → ∀ l ∈ ls, Host.addrOf (k + i) ≠ Kraken.label! l) :
    @Placed (H.haltAt ls (Host.addrOf (b + j))) F k := by
  obtain ⟨n, hl, hz, e⟩ := next_code hG hj
  refine hF.mask fun i hi hz' hb ↦ hb.elim (fun hb ↦ ?_) fun ⟨l, hl, hb⟩ ↦ hn i hi hz' l hl hb
  exact off_of_apart hF hG ha hl i hi (addr_unique hz' hz (Eq.trans hb e))

section
variable [lb : Labels] {e e' : _root_.Executable} {p : BitVec 64} {slot : BitVec 64 → Prop} {m : MachineData} {J I : MachineState → Prop} {out : Int64}

/-- **A site's wait on a program that makes the same steps off `Bad`**, if the site is there only at `out`, with its wait over. -/
theorem _root_.ProverAsm.Runtime.QuietWait.of_steps {Bad : Int64 → Prop} (h : QuietWait e p slot m J out I) (hout : ∀ st, I st → Bad st.pc → st.pc = out ∧ ∃ j, Waited p j st.data.dmem)
    (hs : ∀ Rd Wr s P, ¬ Bad s.pc → step1In e Rd Wr s P → step1In e' Rd Wr s P) (h1 : ∀ s P, ¬ Bad s.pc → step1 e s P → step1 e' s P)
    (ha : ∀ L s, ¬ Bad s.pc → AtomicAt e L s → AtomicAt e' L s) : QuietWait e' p slot m J out I where
  enter := h.enter
  others := h.others
  quiet st hI := by
    by_cases hp : Bad st.pc
    · exact .inl (hout st hI hp)
    · exact (h.quiet st hI).imp_right (Or.imp (hs _ _ _ _ hp) fun ⟨a, b⟩ ↦ ⟨ha _ _ hp a, hs _ _ _ _ hp b⟩)
  ends st hI hl := by
    have hr := h.ends st hI hl
    clear hl
    induction hr with
    | done s h => exact .done _ h
    | step s mid hm _ ih =>
      by_cases hp : Bad s.pc
      · exact .done _ (hout s hI hp)
      have go : ∀ {Rd Wr : BitVec 64 → Prop} {P : MachineState → Prop}, step1In e Rd Wr s P → (∀ s, P s → I s) →
          Eventually (step1 e') (fun st' ↦ st'.pc = out ∧ ∃ j, Waited p j st'.data.dmem) s := fun hi hP ↦
        .step _ _ (h1 _ _ hp (LibStep.all_and _ hm (ProverAsm.Runtime.LibcWitness.allIn_all hi))) fun s' ⟨a, b⟩ ↦ ih s' a (hP s' b)
      rcases h.quiet s hI with h | h | ⟨-, h⟩
      · exact .done _ h
      · exact go h fun _ h ↦ h
      · exact go h fun _ h ↦ h.1

/-- **A claim's segments on a program that makes the same steps.** -/
theorem _root_.ProverAsm.Runtime.SegEnd.of_steps (hs : ∀ Rd Wr s P, step1In e Rd Wr s P → step1In e' Rd Wr s P) (h1 : ∀ s P, step1 e s P → step1 e' s P) (ha : ∀ L s, AtomicAt e L s → AtomicAt e' L s)
    {rt : Runtime} {tb : BitVec 64} {on : Option OnceRun} {Rd Wr oR oW held Sh : BitVec 64 → Prop} {st : MachineState} {G : (BitVec 64 → Prop) → Option OnceRun → MachineState → Prop}
    (h : SegEnd e rt tb on Rd Wr oR oW held Sh st G) : SegEnd e' rt tb on Rd Wr oR oW held Sh st G := by
  rcases h with h | ⟨a, h2, h3, h4, h5⟩ | h
  · exact .inl h
  · exact .inr (.inl ⟨a, h2, h3, ha _ _ h4, h5.imp (fun ⟨a, b⟩ ↦ ⟨a, h1 _ _ b⟩) (hs _ _ _ _)⟩)
  · exact .inr (.inr h)

end

end

public section

theorem ev_mono {T T' : MachineState → (MachineState → Prop) → Prop} {P Q : MachineState → Prop} (h : ∀ s P, T s P → T' s P) (hq : ∀ s, P s → Q s) {s : MachineState} (he : Eventually T P s) :
    Eventually T' Q s := by
  induction he with
  | done s h => exact .done _ (hq s h)
  | step s mid hm _ ih => exact .step _ mid (h _ _ hm) ih

/-- **Claims that are safe on a part of the program are safe on it.** -/
theorem _root_.ProverAsm.Runtime.Safe.under {H : Host} [K : Host] (U : Under K H) {D : Disp} {Post : Ghost → DataMem → Prop} {X : Type} {Inv : X → Conf → Prop} {fp : X → Conf → Nat → Foot}
    (h : @Safe H D Post X Inv fp) : @Safe K D Post X Inv fp := by
  have h2 := (@Safe.good H _ _ _ _ _ h)
  have h3 := (@Safe.start H _ _ _ _ _ h)
  have h4 := (@Safe.move H _ _ _ _ _ h)
  have h5 := (@Safe.ret H _ _ _ _ _ h)
  have h6 := (@Safe.fin H _ _ _ _ _ h)
  first | rw [U.labels] at h2 | skip
  first | rw [U.labels] at h3 | skip
  first | rw [U.labels] at h4 | skip
  first | rw [U.labels] at h5 | skip
  first | rw [U.labels] at h6 | skip
  refine @Safe.mk K D Post X Inv fp (@Safe.init H _ _ _ _ _ h) h2 h3 (fun x C w r k a b c ↦ ?_) h5 h6
  exact ev_mono (fun _ _ hm ↦ hm.imp_left (U.step _ _ _ _)) (fun _ h ↦ h.imp_right (SegEnd.of_steps U.step U.one U.atomic)) (h4 x C w r k a b c)

end

#guard_axioms step_mask_eq
#guard_axioms mask_under

end NativeRustcX64
