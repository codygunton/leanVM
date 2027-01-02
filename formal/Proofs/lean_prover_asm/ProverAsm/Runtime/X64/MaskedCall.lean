module

public import ProverAsm.Runtime.X64.MaskedHost
public import Bridge.Elf.ElfWitness
import Elf.X64.Sym.Cfg.Step1
import ProverAsm.Heavy

/-!
# Masked addresses, and the functions beside them

- `mask_inst`: the masked host has the labels of the first one, as an instance;
- `spec_mask_iff`: a contract at the masked host says that the call ends as its contract says and makes no step from the masked code;
- `Host.shut Bad`: the host where the code at each address of `Bad` is masked; `eventually_shut`: a run there makes no step from such an address;
- `addr_unique`: two directives of positive size are at two addresses;
- `apart`, `off_of_apart`: a placed function which has not the other's entry label, nor the other its, has no directive of it;
- `LabelsAlone`, `off_labels`: no instruction of a placed function is at the address of a label of `ls`, if the function has no label of `ls` and each label at such an address is
  one of `ls`.
-/

namespace NativeRustcX64

open Kraken (Labels)

@[expose] public section

/-- The numbers (`labelKey`) of a text's labels. The kernel compares two numbers where it would compare two strings byte
by byte. -/
def labelKeys (F : List Directive) : List Nat :=
  F.filterMap fun d ↦ match d with
    | .label l => some (NativeRustc.ElfWitness.labelKey l)
    | _ => none

/-- Neither function has the entry label of the other, by the labels' numbers: a check of many functions against one
text `G` reads `labelKeys G` once, where a search of `G` for each would walk its directives again. -/
def apart (F G : List Directive) : Bool :=
  match F[0]?, G[0]? with
  | some (Kraken.Directive.label l), some (Kraken.Directive.label l') =>
    !(labelKeys F).contains (NativeRustc.ElfWitness.labelKey l') && !(labelKeys G).contains (NativeRustc.ElfWitness.labelKey l)
  | _, _ => false

theorem mem_labelKeys {F : List Directive} {l : Kraken.Label} :
    NativeRustc.ElfWitness.labelKey l ∈ labelKeys F ↔ Kraken.Directive.label l ∈ F := by
  unfold labelKeys
  rw [List.mem_filterMap]
  refine ⟨fun ⟨d, hd, e⟩ ↦ ?_, fun h ↦ ⟨_, h, rfl⟩⟩
  cases d <;> first | cases e | (obtain rfl := NativeRustc.ElfWitness.labelKey_inj (Option.some.inj e); exact hd)

/-- No directive of `F` is the label `l`. -/
theorem contains_labelKeys {F : List Directive} {l : Kraken.Label} :
    (labelKeys F).contains (NativeRustc.ElfWitness.labelKey l) = false ↔ ∀ d ∈ F, d ≠ .label l := by
  rw [← Bool.not_eq_true, List.contains_iff_mem, mem_labelKeys]
  exact ⟨fun h d hd e ↦ h (e ▸ hd), fun h hm ↦ h _ hm rfl⟩

/-- The directives at an address of `Bad`. -/
def AtBad [Host] (Bad : Int64 → Prop) (k : Nat) : Prop := Bad (Host.addrOf k)

noncomputable instance [Host] (Bad : Int64 → Prop) : DecidablePred (AtBad Bad) := fun _ ↦ Classical.propDecidable _

/-- **The labels `ls` are alone at their addresses**: another label is at none of them, and a label of `ls` that the program has not is at no code. -/
structure LabelsAlone [Host] (ls : List Label) : Prop where
  alone : ∀ l ∈ ls, ∀ k l', Host.prog[k]? = some (.label l') → Host.addrOf k = Kraken.label! l → l' ∈ ls
  here : ∀ l ∈ ls, (∃ j, Host.prog[j]? = some (.label l) ∧ Host.addrOf j = Kraken.label! l) ∨ ∀ k, Host.addrOf k = Kraken.label! l → Host.layout.size k = 0

end

public section

variable [H : Host]

theorem mask_inst {M : Nat → Prop} [DecidablePred M] : @instLabelsOfHost (H.mask M) = @instLabelsOfHost H := mask_labels

/-- **What a contract says at the masked host**: from each state of its precondition the call returns with its postcondition, and no step starts at the masked code. -/
theorem spec_mask_iff {M : Nat → Prop} [DecidablePred M] {e : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} :
    @Spec (H.mask M) e P Q ↔ ∀ m, P m → Eventually (stepOff M) (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ⟨m, e⟩ :=
  forall_congr' fun _ ↦ forall_congr' fun _ ↦ eventually_mask

/-- **A run of the host with the addresses of `Bad` masked** makes no step from one of them. `hL`: none is an entry of the library, which the mask leaves as it is. -/
theorem eventually_shut {Bad : Int64 → Prop} {P : MachineState → Prop} {s : MachineState} (hL : ∀ a, Bad a → ¬ Host.library.entry a) (hb : s.data.fsBase = Host.tp) (h : Eventually (@NativeRustcX64.step1 (H.mask (AtBad Bad)) (@Host.exe (H.mask (AtBad Bad)))) P s) :
    Eventually (fun st next ↦ ¬ Bad st.pc ∧ Host.step st next) P s :=
  eventually_unguard hb (eventually_guarded (Bad := fun st ↦ Bad st.pc) (fun st hb ↦ ⟨fun k _ e _ ↦ by
    unfold AtBad
    rwa [e], hL _ hb⟩) h)

/-- A directive of positive size is alone at its address, up to directives of size zero before it. -/
private theorem addr_lt {a b : Nat} (hz : 0 < Host.layout.size a) (h : a < b) : Host.addrOf a ≠ Host.addrOf b := fun e ↦ by
  obtain ⟨d, ha⟩ : ∃ d, Host.prog[a]? = some d := by
    cases hd : Host.prog[a]? with
    | some d => exact ⟨d, rfl⟩
    | none => simp [Kraken.Layout.size, hd] at hz
  have hc : Host.exe.program[a]? = some {directive := d, size := Host.layout.size a} := by rw [Host.exe_getElem?, ha]; rfl
  have h1 := Host.sizeBefore_eq_of_addrOf_eq e
  have h2 := Host.exe.sizeBefore_mono (Nat.le_succ a)
  have h3 := Host.exe.sizeBefore_mono (Nat.succ_le_of_lt h)
  have h4 : Host.exe.sizeBefore (a + 1) = Host.exe.sizeBefore a := by simp only [Nat.succ_eq_add_one] at h2 h3; omega
  grind

/-- **Two directives of positive size at one address are one.** -/
theorem addr_unique {a b : Nat} (ha : 0 < Host.layout.size a) (hb : 0 < Host.layout.size b) (e : Host.addrOf a = Host.addrOf b) : a = b := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · exact absurd e (addr_lt ha h)
  · exact h
  · exact absurd e.symm (addr_lt hb h)

private theorem get_placed {F : List Directive} {k i : Nat} (hp : Placed F k) (hi : i < F.length) : Host.prog[k + i]? = F[i]? := by
  rw [List.isInfixAt_iff_getElem?.1 hp.1 i hi, List.getElem?_eq_getElem hi]

/-- **A function has no directive of another one**, if neither has the other's entry label. -/
theorem off_of_apart {F G : List Directive} {k b j : Nat} (hF : Placed F k) (hG : Placed G b) (h : apart F G = true) (hj : j < G.length) :
    ∀ i < F.length, k + i ≠ b + j := fun i hi e ↦ by
  unfold apart at h
  split at h
  · next l l' h0 h0' =>
    rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', contains_labelKeys, contains_labelKeys] at h
    rcases Nat.le_total k b with hk | hk
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      have h1 := get_placed hG (i := 0) (by omega)
      rw [Nat.add_zero, get_placed hF (by omega), h0'] at h1
      exact h.1 _ (List.mem_of_getElem? h1) rfl
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      have h1 := get_placed hF (i := 0) (by omega)
      rw [Nat.add_zero, get_placed hG (by omega), h0] at h1
      exact h.2 _ (List.mem_of_getElem? h1) rfl
  · cases h

/-- **No instruction of a placed function is at the address of a label of `ls`.** `h0`, `hn`: the function begins with its entry label and has no label of `ls`. -/
theorem off_labels {ls : List Label} (hs : LabelsAlone ls) {F : List Directive} {k : Nat} (hF : Placed F k) {l0 : Label} (h0 : F[0]? = some (.label l0))
    (hn : ∀ l, .label l ∈ F → l ∉ ls) {i : Nat} (hi : i < F.length) (hz : 0 < Host.layout.size (k + i)) : ∀ l ∈ ls, Host.addrOf (k + i) ≠ Kraken.label! l := fun l hl e ↦ by
  rcases hs.here l hl with ⟨j, hj, ej⟩ | hx
  case inr => exact Nat.ne_of_gt hz (hx _ e)
  have hz' : Host.layout.size j = 0 := by simp [Kraken.Layout.size, hj]
  rcases Nat.lt_trichotomy j (k + i) with h | h | h
  · rcases Nat.lt_or_ge j k with hk | hk
    · have h1 := Host.sizeBefore_eq_of_addrOf_eq (ej.trans e.symm)
      have h2 := Host.exe.sizeBefore_mono (Nat.le_of_lt hk)
      have h3 := Host.exe.sizeBefore_mono (Nat.le_add_right k i)
      have h4 : Host.exe.sizeBefore k = Host.exe.sizeBefore j := by omega
      have h5 : Host.addrOf k = Host.addrOf j := by
        show Host.exe.addrOf k = Host.exe.addrOf j
        unfold Kraken.Executable.addrOf
        rw [h4]
      have h6 := get_placed hF (i := 0) (by omega)
      rw [Nat.add_zero, h0] at h6
      exact hn l0 (List.mem_of_getElem? h0) (hs.alone l hl k l0 h6 (h5.trans ej))
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [get_placed hF (by omega)] at hj
      exact hn l (List.mem_of_getElem? hj) hl
  · rw [h] at hz'
    exact Nat.ne_of_gt hz hz'
  · exact addr_lt hz h (e.trans ej.symm)

end

#guard_axioms spec_mask_iff
#guard_axioms eventually_shut
#guard_axioms off_of_apart
#guard_axioms off_labels

end NativeRustcX64
