module

public import ProverAsm.Runtime.X64.MaskedCall
public import Bridge.ProverAsm.Statement.Runtime.Machine
public import ProverAsm.Runtime.QuietKit
public import Elf.X64.LibStep
import ProverAsm.Runtime.LibcWitness.Confine
import ProverAsm.Heavy

/-!
# Masked code under the confined step

`step_mask_eq`: where no masked code is at the address, a step of the masked host is a step of the first one, as effects. So `step1`, `step1In` and `step1Acc` agree there.
`Under K H`: `H` has `K`'s labels and addresses, and each step of `H` is one of `K`. `mask_under`: a masked host is under the first one. `QuietOpen.of_steps`: what a
dispatch site does on `H` it does on `K`.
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
  atomic : ∀ L s, @AtomicAt (@instLabelsOfHost K) (@Host.exe H) L s → @AtomicAt (@instLabelsOfHost K) (@Host.exe K) L s

theorem Under.refl (K : Host) : Under K K := ⟨rfl, fun _ ↦ rfl, fun _ _ _ _ h ↦ h, fun _ _ h ↦ h⟩

/-- The host whose run ends at `out`: data in the place of the code there. -/
@[reducible] noncomputable def _root_.Host.haltAt (K : Host) (out : Int64) : Host := K.mask (AtBad (· = out))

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

/-- **The run of `haltAt out` ends at `out`.** -/
theorem halt_dead [H : Host] {out : Int64} {u : MachineState} (h : u.pc = out) : LibStep.Dead (H.haltAt out) u := by
  obtain ⟨m, a⟩ := u
  have h : a = out := h
  intro Q hQ
  by_cases hk : ∃ i, i < Host.prog.length ∧ Host.addrOf i = a ∧ 0 < Host.layout.size i
  · obtain ⟨i, hl, rfl, hz⟩ := hk
    exact absurd hQ (mask_stuck hl hz h)
  · refine (@step_none (H.haltAt out) a (fun i hl ha ↦ ?_) m _).2 rfl
    rw [show (H.haltAt out).layout.size i = _ from mask_size i]
    exact Nat.eq_zero_of_not_pos fun hz ↦ hk ⟨i, lt_of_lt_of_eq hl maskProg_length, (mask_addrOf i).symm.trans ha, hz⟩

/-- **A function's directives but one are at the host whose run ends at that one.** -/
theorem halt_frag [H : Host] {F : List Directive} {k j : Nat} (hp : Placed F k) {d : Directive} (hj : F[j]? = some d) (hz : 0 < Host.layout.size (k + j)) :
    @ProverAsm.Runtime.Quiet.Frag (H.haltAt (Host.addrOf (k + j))) (F.set j (dataOf (Host.layout.size (k + j)))) k := by
  have hg : ∀ {i e}, F[i]? = some e → Host.prog[k + i]? = some e := fun {i e} h ↦ hp.1.getElem?_of h rfl
  have hjl := (List.getElem?_eq_some_iff.1 hj).1
  refine @ProverAsm.Runtime.Quiet.Frag.mk (H.haltAt (Host.addrOf (k + j))) _ _ (fun i e h ↦ ?_) fun i l h ↦ ?_
  · rw [show (H.haltAt (Host.addrOf (k + j))).prog[k + i]? = _ from maskProg_getElem? (k + i)]
    by_cases hi : i = j
    · subst hi
      rw [List.getElem?_set_self hjl] at h
      rw [hg hj, Option.map_some, maskAt, ite_eq_left ⟨rfl, hz⟩, h]
    · rw [List.getElem?_set_ne (fun h ↦ hi h.symm)] at h
      rw [hg h, Option.map_some, maskAt, ite_eq_right]
      rintro ⟨h1, h2⟩
      exact hi (Nat.add_left_cancel (addr_unique h2 hz h1))
  · have hi : i ≠ j := by
      rintro rfl
      rw [List.getElem?_set_self hjl] at h
      cases h
    rw [List.getElem?_set_ne (fun h ↦ hi h.symm)] at h
    rw [show @instLabelsOfHost (H.haltAt (Host.addrOf (k + j))) = @instLabelsOfHost H from mask_inst]
    exact (hp.label h).trans (mask_addrOf (k + i)).symm

/-- A piece of a fragment that agrees there with a function. -/
theorem _root_.ProverAsm.Runtime.Quiet.Frag.part [Host] {F F' : List Directive} {k : Nat} (hf : ProverAsm.Runtime.Quiet.Frag F' k) (a n : Nat) (h : ∀ i < n, F'[a + i]? = F[a + i]?) :
    ProverAsm.Runtime.Quiet.Frag ((F.drop a).take n) (k + a) := by
  have hw : ∀ {i d}, ((F.drop a).take n)[i]? = some d → F'[a + i]? = some d := fun {i d} e ↦ by
    rw [List.getElem?_take] at e
    split at e
    · next hi =>
      rw [List.getElem?_drop] at e
      rw [h i hi]
      exact e
    · cases e
  exact ⟨fun i d e ↦ by rw [Nat.add_assoc]; exact hf.get _ _ (hw e), fun i l e ↦ by rw [Nat.add_assoc]; exact hf.label _ _ (hw e)⟩

/-- **A site at the host whose run ends at its directive `j`**: its code with data at `j`, and each piece of it before `j`. -/
theorem halt_site [H : Host] {F : List Directive} {k j : Nat} {a : Int64} (hp : Placed F k) {d : Directive} (hj : F[j]? = some d) (hz : 0 < Host.layout.size (k + j)) (ha : Host.addrOf (k + j) = a) :
    (∃ n, @ProverAsm.Runtime.Quiet.Frag (H.haltAt a) (F.set j (dataOf n)) k) ∧ ∀ b n, b + n ≤ j → @ProverAsm.Runtime.Quiet.Frag (H.haltAt a) ((F.drop b).take n) (k + b) := by
  subst ha
  have hf := halt_frag hp hj hz
  exact ⟨⟨_, hf⟩, fun b n hb ↦ @ProverAsm.Runtime.Quiet.Frag.part (H.haltAt (Host.addrOf (k + j))) _ _ _ hf b n fun i hi ↦ List.getElem?_set_ne (by omega)⟩

section
variable [lb : Labels] {e e' : _root_.Executable} (hs : ∀ Rd Wr s P, step1In e Rd Wr s P → step1In e' Rd Wr s P)
include hs

/-- **What a site does from its opening to the call of `drain`**, for a program `e'` that makes the steps of `e`. -/
theorem _root_.ProverAsm.Runtime.QuietOpen.of_steps (ha : ∀ L s, AtomicAt e L s → AtomicAt e' L s) {rt : Runtime} {S T : Nat} {wp : BitVec 64} {σ : RtState} {slot priv : BitVec 64 → Prop} {o : MachineState} {m : MachineData}
    {J : MachineState → Prop} {μ : MachineState → Nat} (h : QuietOpen e rt S T wp σ slot priv o m J μ) :
    QuietOpen e' rt S T wp σ slot priv o m J μ where
  shut := h.shut
  opens := hs _ _ _ _ h.opens
  same := h.same
  mapped := h.mapped
  woken := h.woken
  others := h.others
  quiet st hj := by
    rcases h.quiet st hj with h | ⟨a, h1, h2⟩ | ⟨a, h1, h2, h3⟩ | h
    · exact .inl h
    · exact .inr (.inl ⟨a, h1, hs _ _ _ _ h2⟩)
    · exact .inr (.inr (.inl ⟨a, h1, ha _ _ h2, hs _ _ _ _ h3⟩))
    · exact .inr (.inr (.inr h))
  last := h.last

end

end

#guard_axioms step_mask_eq
#guard_axioms mask_under

end NativeRustcX64
