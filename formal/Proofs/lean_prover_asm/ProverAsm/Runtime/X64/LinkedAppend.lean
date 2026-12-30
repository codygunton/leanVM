module

public import ProverAsm.Runtime.X64.LinkedChecks
import ProverAsm.Heavy

/-!
# The check of the linked objects does not depend on the library

`linkedOk_append`: `linkedOk` stays true with further sections at the end of the list, whatever they are. Each test looks an address or a section
up in a list, from its start. So a certificate for the prover's own sections holds with a C library behind them.
-/

namespace ProverAsm.Runtime.X64

open NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Contract.Prove.EntryImage

public section

variable {tab tab' free free' : List (Nat × Nat)}

private theorem addrIn_append {l : Label} {a : Nat} (h : addrIn tab l = some a) : addrIn (tab ++ tab') l = some a := by
  unfold addrIn at h ⊢
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [List.find?_append, he]
  rfl

private theorem covered_append : ∀ {f lo hi : Nat}, covered free f lo hi = true → covered (free ++ free') f lo hi = true
  | 0, _, _, h => h
  | f + 1, lo, hi, h => by
    unfold covered at h ⊢
    rcases Bool.or_eq_true_iff.mp h with h | h
    · rw [h, Bool.true_or]
    · split at h
      · next e he =>
        rw [List.find?_append, he, Option.some_or]
        dsimp only
        rw [covered_append h, Bool.or_true]
      · cases h

private theorem cover_mono {r : Rg} (h : coverOk tab free r = true) : coverOk (tab ++ tab') (free ++ free') r = true := by
  unfold coverOk at h ⊢
  split at h
  · next a ha =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    rw [addrIn_append ha]
    dsimp only
    rw [h1, covered_append h2]
    rfl
  · cases h

private theorem span_mono {r : Rg} (h : spanOk free r = true) : spanOk (free ++ free') r = true := by
  unfold spanOk at h ⊢
  rw [List.any_append, h, Bool.true_or]

private theorem align_mono {p : Label × Nat} (h : alignOk tab p = true) : alignOk (tab ++ tab') p = true := by
  unfold alignOk at h ⊢
  split at h
  · next a ha =>
    rw [addrIn_append ha]
    exact h
  · cases h

private theorem pos_mono {l : Label} (h : posOk tab l = true) : posOk (tab ++ tab') l = true := by
  unfold posOk at h ⊢
  split at h
  · next a ha =>
    rw [addrIn_append ha]
    exact h
  · cases h

private theorem end_mono {p : Label × Nat} (h : endOk tab p = true) : endOk (tab ++ tab') p = true := by
  unfold endOk at h ⊢
  split at h
  · next a ha =>
    rw [addrIn_append ha]
    exact h
  · cases h

private theorem apart_mono {p p' : Label × Nat} (h : apartOk tab p p' = true) : apartOk (tab ++ tab') p p' = true := by
  unfold apartOk at h ⊢
  split at h
  · next a b ha hb =>
    rw [addrIn_append ha, addrIn_append hb]
    exact h
  · cases h

private theorem sec_mono {secs Y : List (FlatSec Instr ConstExpr)} {p : Label × Nat} (h : secOk tab secs p = true) :
    secOk (tab ++ tab') (secs ++ Y) p = true := by
  unfold secOk at h ⊢
  split at h
  · next a ha =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    rw [addrIn_append ha]
    dsimp only
    rw [h1, List.any_append, h2]
    rfl
  · cases h

private theorem num_congr {A B : Label → Nat} {g : List (Label × List UInt8) × List (Label × Nat)} (e : ∀ r ∈ groupRg g, B r.1 = A r.1)
    (h : GroupNum A g) : GroupNum B g := by
  have e1 : ∀ t ∈ g.1, B t.1 = A t.1 := fun t ht ↦ e _ (List.mem_append_left _ (List.mem_map_of_mem ht))
  have e2 : ∀ s ∈ g.2, B s.1 = A s.1 := fun s hs ↦ e _ (List.mem_append_right _ (List.mem_map_of_mem hs))
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun r hr ↦ by rw [e r hr]; exact h1 r hr, ?_, ?_, fun t ht s hs ↦ ?_⟩
  · refine List.Pairwise.imp_of_mem (fun {a b} ha hb h hne ↦ ?_) h2
    have := h hne
    unfold NumOff at this ⊢
    rwa [e1 a ha, e1 b hb]
  · refine List.Pairwise.imp_of_mem (fun {a b} ha hb h ↦ ?_) h3
    unfold NumOff at h ⊢
    rwa [e2 a ha, e2 b hb]
  · have := h4 t ht s hs
    unfold NumOff at this ⊢
    rwa [e1 t ht, e2 s hs]

private theorem group_mono {g : List (Label × List UInt8) × List (Label × Nat)} (h : groupOk tab g = true) : groupOk (tab ++ tab') g = true := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  have h1 := List.all_eq_true.mp h1
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr fun r hr ↦ ?_, decide_eq_true (num_congr (fun r hr ↦ ?_) (of_decide_eq_true h2))⟩
  · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (h1 r hr)
    rw [addrIn_append ha]
    rfl
  · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (h1 r hr)
    rw [addrIn_append ha, ha]

private theorem all_mono {α : Type} {p q : α → Bool} {L : List α} (hpq : ∀ x, p x = true → q x = true) (h : L.all p = true) : L.all q = true :=
  List.all_eq_true.mpr fun x hx ↦ hpq x (List.all_eq_true.mp h x hx)

/-- **`linkedOk` holds with further sections behind.** -/
theorem linkedOk_append {secs Y : List (FlatSec Instr ConstExpr)} {I J : Image} (h : linkedOk secs I J = true) : linkedOk (secs ++ Y) I J = true := by
  have t : labelTab (secs ++ Y) = labelTab secs ++ labelTab Y := List.flatMap_append
  have d : headTab (secs ++ Y) = headTab secs ++ headTab Y := List.filterMap_append
  have p : ∀ q, pickTab q (secs ++ Y) = pickTab q secs ++ pickTab q Y := fun q ↦ List.filterMap_append
  simp only [linkedOk, Bool.and_eq_true] at h ⊢
  rw [t, d, p, p]
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, s2⟩, s3⟩, s4⟩, s5⟩, hg⟩, s6⟩, s7⟩, s8⟩, s9⟩, s10⟩, s11⟩ := h
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨all_mono (fun _ ↦ cover_mono) c1, all_mono (fun _ ↦ cover_mono) c2⟩, all_mono (fun _ ↦ span_mono) c3⟩,
    all_mono (fun _ ↦ cover_mono) s2⟩, s3⟩, all_mono (fun _ ↦ align_mono) s4⟩, all_mono (fun _ ↦ align_mono) s5⟩,
    all_mono (fun _ ↦ group_mono) hg⟩, all_mono (fun _ ↦ all_mono fun _ ↦ apart_mono) s6⟩, all_mono (fun _ ↦ pos_mono) s7⟩, align_mono s8⟩,
    all_mono (fun _ ↦ end_mono) s9⟩, all_mono (fun _ ↦ pos_mono) s10⟩, all_mono (fun _ ↦ sec_mono) s11⟩

end

#guard_axioms linkedOk_append

end ProverAsm.Runtime.X64
