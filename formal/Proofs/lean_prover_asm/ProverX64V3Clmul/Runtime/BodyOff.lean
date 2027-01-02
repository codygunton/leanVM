module

public import ProverX64V3Clmul.Runtime.BodyStep
public import ProverAsm.Runtime.X64.MaskedCall
public import Bridge.ProverAsm.Statement.Prove
import Elf.X64.Sym.Cfg.Step1
import ProverAsm.Runtime.AtomicLoad
import ProverAsm.Heavy

/-!
# Addresses that a function's own first directives do not have, and the first arrival outside its call (x86-64)

- **`off_site`**: the address of a directive of the placed function `G` is that of no instruction among the first `n` of the placed function `F`, if neither text has the other's entry label (`offOk`, a check of the kernel);
- `site_in`: the address of a directive is that of the first instruction from it on;
- **`off_stops`**: no instruction of a placed function is at a stop entry or at an entry of a failed allocation. This has a premise on the loaded program, `LabelsAlone stopLabels`: no other label is at the address of such an entry;
- `Clear exits s`: the state `s` is at no address of `exits`, at no stop entry and at no entry of a failed allocation;
- `Own.off`: from `Own`, each place before the end is at no exit, or it is in the call (`InCall`). **`Own.clear`**: the same with `Clear`. So if each place in the call is `Clear`, all places before the end are.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement

@[expose] public section

/-- From directive `i` on, `G` has at most 7 labels and then an instruction. -/
def siteOk (G : List Directive) (i : Nat) : Bool :=
  (List.range 8).any fun (f : Nat) ↦ ((List.range f).all fun (d : Nat) ↦ match G[i + d]? with | some (.label _) => true | _ => false) && match G[i + f]? with | some (.instr _) => true | _ => false

/-- What `off_site` needs of the two texts. -/
def offOk (F : List Directive) (n : Nat) (G : List Directive) (i : Nat) : Bool := apart F G && siteOk G i && decide (n ≤ F.length)

/-- The stop entries, and the entries of a failed allocation. -/
def stopLabels : List Label := stopEntries ++ allocFailureEntries

/-- The numbers (`labelKey`) of `stopLabels`. -/
def stopKeys : List Nat := stopLabels.map NativeRustc.ElfWitness.labelKey

/-- The text begins with a label, and none of its labels is a stop entry, by the labels' numbers: each label's number
against the stops', the other directives not read again. -/
def noStops (F : List Directive) : Bool :=
  (match F with | .label _ :: _ => true | _ => false) && (labelKeys F).all fun k ↦ !stopKeys.contains k

/-- **The state `s` is at no address of `exits`, at no stop entry and at no entry of a failed allocation.** -/
def Clear [Kraken.Labels] (exits : List Int64) (s : MachineState) : Prop := s.pc ∉ exits ∧ ¬ AtStop s ∧ ¬ AtAllocFailure s

/-- **The place `j` is in a call** of the function at `e` with return address `a`: between a state at its entry and a later one at a return of it, both from `c` to `z`. -/
def InCall [Kraken.Labels] (r : Nat → MachineState) (e a : Int64) (c z j : Nat) : Prop :=
  ∃ u v, c ≤ u ∧ u ≤ j ∧ j < v ∧ v ≤ z ∧ (r u).pc = e ∧ retOf (r u).data = a ∧ Back (r u) (r v)

end

public section

section
variable [Host] {F G : List Directive} {k b i n : Nat}

/-- A directive's address is that of the first instruction from it on. -/
theorem site_in (h : siteOk G i = true) (hG : Placed G b) : ∃ p, i ≤ p ∧ p < i + 8 ∧ p < G.length ∧ 0 < Host.layout.size (b + p) ∧ Host.addrOf (b + i) = Host.addrOf (b + p) := by
  obtain ⟨f, hf, h⟩ := List.any_eq_true.1 h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
  have hl : ∀ m ≤ f, Host.addrOf (b + (i + m)) = Host.addrOf (b + i) := by
    intro m
    induction m with
    | zero => exact fun _ ↦ rfl
    | succ m ih =>
      intro hm
      have h3 := List.all_eq_true.1 h1 m (List.mem_range.2 (by omega))
      split at h3
      · next l hl => exact (addrOf_label (hG.1.getElem?_of hl rfl)).trans (ih (by omega))
      · cases h3
  split at h2
  · next d hd =>
    refine ⟨i + f, by omega, ?_, (List.getElem?_eq_some_iff.1 hd).1, instr_size_pos (hG.1.getElem?_of hd rfl), (hl f (Nat.le_refl _)).symm⟩
    have := List.mem_range.1 hf
    omega
  · cases h2

omit [Host] in
theorem apart_comm (h : apart F G = true) : apart G F = true := by
  unfold apart at h ⊢
  split at h
  · next h1 h2 =>
    rw [h1, h2]
    exact (Bool.and_comm _ _).trans h
  · cases h

omit [Host] in
theorem offOk_mk (h : apart F G = true) (h1 : siteOk G i = true) (h2 : n ≤ F.length) : offOk F n G i = true := by
  simp only [offOk, h, h1, h2, decide_true, Bool.and_self]

/-- **The address of directive `i` of `G` is that of no instruction among the first `n` of `F`.** -/
theorem off_site (h : offOk F n G i = true) (hF : Placed F k) (hG : Placed G b) : ¬ InBody k n (Host.addrOf (b + i)) := by
  simp only [offOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rintro ⟨j, hj, hz, e⟩
  obtain ⟨p, -, -, hp, hz', e'⟩ := site_in h2 hG
  exact off_of_apart hF hG h1 hp j (by omega) (addr_unique hz hz' (e.symm.trans e'))

/-- The first address of `G`. -/
theorem off_first (h : offOk F n G 0 = true) (hF : Placed F k) (hG : Placed G b) : ¬ InBody k n (Host.addrOf b) := off_site (i := 0) h hF hG

/-- A placed function's first address is that of one of its first 8 instructions. -/
theorem first_in (h : siteOk F 0 = true) (hF : Placed F k) (hn : 8 ≤ n) : InBody k n (Host.addrOf k) := by
  obtain ⟨p, -, h1, -, h2, h3⟩ := site_in h hF
  exact ⟨p, by omega, h2, h3⟩

/-- **No instruction among the first `n` directives of a placed function is at a stop entry.** -/
theorem off_stops (hs : LabelsAlone stopLabels) (h : noStops F = true) (hn : n ≤ F.length) (hF : Placed F k) {a : Int64} (ha : InBody k n a) : ∀ l ∈ stopLabels, a ≠ Kraken.label! l := by
  obtain ⟨j, hj, hz, rfl⟩ := ha
  obtain ⟨h0, h1⟩ := Bool.and_eq_true_iff.1 h
  split at h0
  · refine off_labels hs hF rfl (fun l hl hs' ↦ ?_) (by omega) hz
    have h2 := List.all_eq_true.1 h1 _ (mem_labelKeys.2 hl)
    rw [Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at h2
    exact h2 (List.mem_map_of_mem hs')
  · cases h0

end

section
variable [Kraken.Labels] {r : Nat → MachineState} {On : Int64 → Prop} {e a : Int64} {c z j : Nat} {exits : List Int64}

theorem clear_of {s : MachineState} (h1 : s.pc ∉ exits) (h2 : ∀ l ∈ stopLabels, s.pc ≠ Kraken.label! l) : Clear exits s :=
  ⟨h1, fun ⟨l, hl, e⟩ ↦ h2 l (List.mem_append_left _ hl) e, fun ⟨l, hl, e⟩ ↦ h2 l (List.mem_append_right _ hl) e⟩

/-- **Each place before the end of `Own` is at no exit, or it is in the call**, where no address of `On` is an exit. -/
theorem Own.off (h : Own r On e a c z) (h1 : ∀ x ∈ exits, ¬ On x) (hc : c ≤ j) (hz : j < z) : (r j).pc ∉ exits ∨ InCall r e a c z j :=
  (h.between hc hz).imp (fun h hx ↦ h1 _ hx h) fun ⟨u, v, k1, k2, k3, k4, k5, k6, k7⟩ ↦ ⟨u, v, k1, k2, k3, k4, k5, k6, k7⟩

/-- **Each place before the end of `Own` is `Clear`, or it is in the call**, where no address of `On` is an exit or a stop entry. -/
theorem Own.clear (h : Own r On e a c z) (h1 : ∀ x ∈ exits, ¬ On x) (h2 : ∀ x, On x → ∀ l ∈ stopLabels, x ≠ Kraken.label! l) (hc : c ≤ j) (hz : j < z) : Clear exits (r j) ∨ InCall r e a c z j :=
  (h.between hc hz).imp (fun h ↦ clear_of (fun hx ↦ h1 _ hx h) (h2 _ h)) fun ⟨u, v, k1, k2, k3, k4, k5, k6, k7⟩ ↦ ⟨u, v, k1, k2, k3, k4, k5, k6, k7⟩

end

end

end ProverX64V3Clmul.DispKit

#guard_axioms ProverX64V3Clmul.DispKit.off_site
#guard_axioms ProverX64V3Clmul.DispKit.off_stops
#guard_axioms ProverX64V3Clmul.DispKit.Own.clear
