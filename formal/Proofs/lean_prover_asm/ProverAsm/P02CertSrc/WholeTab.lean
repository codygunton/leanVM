module

public import ProverAsm.P02CertSrc.RawLists
public import ProverAsm.Runtime.X64.TablesFast
import ProverAsm.Heavy

/-!
# The whole pinned tables, by an index

`wholeRow`: the table `t` is, with all its bytes, over the cut pieces from the place `i` on, at the address `a`, which the layout gives to its label, with the alignment that its label needs.
`wholeList`: one test per table of a list. `pinned_wholes`: from the tests on each of `rawLists` and main's `verifyX64Elf` on the cut tables, each pinned table is whole in the parsed file (`WholeTable`).
The place `i` and the address `a` are literals; the kernel checks them against the pieces.
-/

namespace ProverAsm.P02CertSrc

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime ProverAsm.Runtime.X64
open ProverAsm.Statement ProverAsm.Statement.X64

@[expose] public section

def wholeRow (adr : Label → Option Nat) (ts : List TabAt) (t : Label × List UInt8) (r : Nat × Nat) : Bool :=
  (match ts.drop r.2 with
    | p :: q => p.1.1 == t.1 && Nat.beq p.2 r.1 && prefK t.2 (chain r.1 (p :: q))
    | [] => false) && Nat.blt 0 t.2.length && Nat.beq (r.1 % tableAlign t.1) 0 && adr t.1 == some r.1

/-- The tests on a list of tables, each with its address and the place of its first piece. -/
def wholeList (adr : Label → Option Nat) (ts : List TabAt) : List (Label × List UInt8) → List (Nat × Nat) → Bool
  | [], [] => true
  | t :: l, r :: rs => wholeRow adr ts t r && wholeList adr ts l rs
  | _, _ => false

/-- What a test says of a table. -/
def WholeOf (adr : Label → Option Nat) (ts : List TabAt) (t : Label × List UInt8) (a : Nat) : Prop :=
  startOk (t, a) ts = true ∧ 0 < t.2.length ∧ a % tableAlign t.1 = 0 ∧ adr t.1 = some a

theorem wholeRow_ok {adr : Label → Option Nat} {ts : List TabAt} {t : Label × List UInt8} {r : Nat × Nat} (h : wholeRow adr ts t r = true) :
    WholeOf adr ts t r.1 := by
  unfold wholeRow at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨?_, Nat.le_of_ble_eq_true h2, Nat.eq_of_beq_eq_true h3, beq_iff_eq.mp h4⟩
  split at h1
  · next p q e =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    exact startOk_at e h1.1.1 h1.1.2 h1.2
  · cases h1

theorem wholeList_ok {adr : Label → Option Nat} {ts : List TabAt} :
    ∀ {l : List (Label × List UInt8)} {rs : List (Nat × Nat)}, wholeList adr ts l rs = true → ∀ t ∈ l, ∃ a, WholeOf adr ts t a
  | [], [], _, _, ht => by cases ht
  | t :: l, r :: rs, h, u, hu => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ⟨r.1, wholeRow_ok h1⟩
    · exact wholeList_ok h2 u hu
  | [], _ :: _, h, _, _ => by cases h
  | _ :: _, [], h, _, _ => by cases h

theorem zip_tabs : ∀ ts : List TabAt, ((specOf [] ts).rodataSecs.zip (layOf [] ts).rodataAddrs) = ts
  | [] => rfl
  | t :: ts => by
    have := zip_tabs ts
    unfold specOf layOf at this ⊢
    simp only [List.map_cons] at this ⊢
    rw [List.zip_cons_cons, this]

/-- A list of tables that each have an address, as one list. -/
private theorem choose {α : Type} {Q : α × Nat → Prop} : ∀ {l : List α}, (∀ t ∈ l, ∃ a, Q (t, a)) →
    ∃ W : List (α × Nat), W.map (·.1) = l ∧ ∀ w ∈ W, Q w
  | [], _ => ⟨[], rfl, fun _ h ↦ by cases h⟩
  | t :: l, h => by
    obtain ⟨a, ha⟩ := h t List.mem_cons_self
    obtain ⟨W, h1, h2⟩ := choose fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    refine ⟨(t, a) :: W, by rw [List.map_cons, h1], fun w hw ↦ ?_⟩
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ha
    · exact h2 w hw

/-- **Each pinned table is whole in the parsed file**, at the address of its label: read-only, with all its bytes, off each relocation, aligned. -/
theorem pinned_wholes {bs : ByteArray} {spec : X64ElfSpec} {lay : X64ElfLayout} {ts : List TabAt} {adr : Label → Option Nat}
    (hts : spec.rodataSecs.zip lay.rodataAddrs = ts) (hok : verifyX64Elf spec bs lay = .ok ())
    (h : ∀ l ∈ rawLists, ∀ t ∈ l, ∃ a, WholeOf adr ts t a) :
    ∃ f, NativeRustc.Binary.Elf64.parse bs = .ok f ∧ ∀ t ∈ proverRodata ++ proverRelroLocals, ∃ a, WholeTable tableAlign f (t, a) ∧ adr t.1 = some a := by
  obtain ⟨W, h1, h2⟩ := choose (Q := fun w ↦ WholeOf adr ts w.1 w.2) fun t ht ↦ by
    obtain ⟨l, hl, htl⟩ := pinned_sub ht
    exact h l hl t htl
  have hw : wholesOk tableAlign spec lay W = true := by
    unfold wholesOk
    refine List.all_eq_true.mpr fun w hm ↦ ?_
    rw [hts]
    obtain ⟨s, p, a, _⟩ := h2 w hm
    simp only [Bool.and_eq_true]
    exact ⟨⟨by simpa using p, by simpa using a⟩, s⟩
  obtain ⟨f, hf, hall⟩ := wholes_of_verify hok hw
  refine ⟨f, hf, fun t ht ↦ ?_⟩
  obtain ⟨w, hm, rfl⟩ := List.mem_map.mp (h1 ▸ ht)
  exact ⟨w.2, (hall w hm).1, (h2 w hm).2.2.2⟩

end

#guard_axioms pinned_wholes

end ProverAsm.P02CertSrc
