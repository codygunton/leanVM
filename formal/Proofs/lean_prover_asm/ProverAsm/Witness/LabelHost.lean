module

public import ProverAsm.Witness.SeqHost
import ProverAsm.Heavy

/-!
# A host with given labels

The witnesses of the commitment (`Commit.lean`, `CommitMerkle.lean`) fix the address of each label by a table and take any host with these labels. `labelHost` is such a host, for each table in which finitely many labels have an
address: its program is the labels in the order of their addresses, with gaps between them (`.nops`). `labelHost_labels`: its labels are the table, with no more and no fewer. So a premise "the host has these labels" can hold.

The program has no instruction: no run on this host is meant. It serves premises on a state's memory.
-/

namespace ProverAsm.Witness.LabelHost

open NativeRustcX64 NativeRustc.ElfWitness ProverAsm.Witness.SeqHost

@[expose] public section

/-- The label's address in the table, as a number; `0` for a label without one. -/
def val (L : Kraken.Labels) (l : Label) : Nat := ((L.label? l).getD 0).toBitVec.toNat

/-- The labels with their addresses, in order. -/
def rows (L : Kraken.Labels) (ls : List Label) : List (Label × Nat) :=
  (ls.map fun l ↦ (l, val L l)).mergeSort fun a b ↦ decide (a.2 ≤ b.2)

/-- The program from the address `b` on: each label at its address. -/
def prog : Nat → List (Label × Nat) → Program
  | _, [] => []
  | b, (l, a) :: T => .nops (a - b) :: .label l :: prog a T

end

public section

/-- A label of the program is at its row's address. -/
theorem prog_at {l : Label} : ∀ {T : List (Label × Nat)} {b k : Nat}, (∀ p ∈ T, b ≤ p.2) → T.Pairwise (fun p q ↦ p.2 ≤ q.2) →
    (prog b T)[k]? = some (.label l) → (l, b + bytes ((prog b T).take k)) ∈ T
  | [], _, _, _, _, h => by simp [prog] at h
  | (l', a) :: T, b, k, hb, hs, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hs
    have ha : b ≤ a := hb _ List.mem_cons_self
    rcases k with _ | _ | k
    · simp [prog] at h
    · obtain rfl : l' = l := by simpa [prog] using h
      have e : b + bytes ((prog b ((l', a) :: T)).take 1) = a := by simp [prog, bytes, unit]; omega
      rw [e]
      exact List.mem_cons_self
    · have ih := prog_at (T := T) (b := a) (k := k) h1 h2 (by simpa [prog] using h)
      have e : b + bytes ((prog b ((l', a) :: T)).take (k + 2)) = a + bytes ((prog a T).take k) := by
        simp [prog, bytes, unit]; omega
      rw [e]
      exact List.mem_cons_of_mem _ ih

/-- The program ends at its last label. -/
theorem prog_lt {N : Nat} : ∀ {T : List (Label × Nat)} {b : Nat}, b < N → (∀ p ∈ T, b ≤ p.2 ∧ p.2 < N) → T.Pairwise (fun p q ↦ p.2 ≤ q.2) →
    b + bytes (prog b T) < N
  | [], _, h, _, _ => h
  | (l, a) :: T, b, _, hT, hs => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hs
    have ha := hT _ List.mem_cons_self
    have ih := prog_lt (T := T) (b := a) ha.2 (fun p hp ↦ ⟨h1 p hp, (hT p (List.mem_cons_of_mem _ hp)).2⟩) h2
    have e : bytes (prog b ((l, a) :: T)) = (a - b) + bytes (prog a T) := by simp [prog, bytes, unit]
    have := ha.1
    dsimp only at this
    omega

theorem mem_prog {l : Label} {a : Nat} : ∀ {T : List (Label × Nat)} {b : Nat}, (l, a) ∈ T → Kraken.Directive.label l ∈ prog b T
  | (l', a') :: T, b, h => by
    rcases List.mem_cons.mp h with h | h
    · cases h; simp [prog]
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_prog h))

variable {L : Kraken.Labels} {ls : List Label}

theorem mem_rows {p : Label × Nat} : p ∈ rows L ls ↔ p.1 ∈ ls ∧ p.2 = val L p.1 := by
  unfold rows
  rw [List.mem_mergeSort, List.mem_map]
  exact ⟨fun ⟨l, hl, e⟩ ↦ e ▸ ⟨hl, rfl⟩, fun ⟨h1, h2⟩ ↦ ⟨p.1, h1, by rw [← h2]⟩⟩

theorem rows_sorted : (rows L ls).Pairwise fun p q ↦ p.2 ≤ q.2 := by
  have h := List.pairwise_mergeSort (le := fun a b : Label × Nat ↦ decide (a.2 ≤ b.2)) (by simp; omega) (by simp; omega)
    (ls.map fun l ↦ (l, val L l))
  exact h.imp of_decide_eq_true

theorem rows_lt : bytes (prog 0 (rows L ls)) < 2 ^ 64 := by
  have h := prog_lt (N := 2 ^ 64) (b := 0) (by decide)
    (fun p hp ↦ ⟨Nat.zero_le _, by rw [(mem_rows.mp hp).2]; exact BitVec.isLt _⟩) (rows_sorted (L := L) (ls := ls))
  rwa [Nat.zero_add] at h

end

/-- **The host whose labels are those of the table `L`**, where only labels of `ls` have an address. -/
@[expose, instance_reducible] public def labelHost (L : Kraken.Labels) (ls : List Label) : Host := seqHost (prog 0 (rows L ls)) rows_lt

/-- **Its labels are the table**: the same address for each label of `ls`, and none for another. -/
public theorem labelHost_labels {L : Kraken.Labels} {ls : List Label} (h : ∀ l, (L.label? l).isSome ↔ l ∈ ls) :
    @instLabelsOfHost (labelHost L ls) = L := by
  letI H : Host := labelHost L ls
  have key : ∀ l, (@instLabelsOfHost H).label? l = L.label? l := fun l ↦ by
    by_cases hl : l ∈ ls
    · have hm : Kraken.Directive.label l ∈ prog 0 (rows L ls) := mem_prog (a := val L l) (mem_rows.mpr ⟨hl, rfl⟩)
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (show ((prog 0 (rows L ls)).findIdx? (·.isLabel l)).isSome by
        rw [List.findIdx?_isSome, List.any_eq_true]
        exact ⟨_, hm, by simp [Kraken.Directive.isLabel_iff]⟩)
      have hg : (prog 0 (rows L ls))[k]? = some (.label l) := by
        obtain ⟨h1, h2, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hk
        rw [List.getElem?_eq_getElem h1, Kraken.Directive.isLabel_iff.mp h2]
      have h3 := (mem_rows.mp (prog_at (fun _ _ ↦ Nat.zero_le _) rows_sorted hg)).2
      rw [Nat.zero_add] at h3
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp ((h l).mpr hl)
      dsimp only at h3
      refine (Kraken.label?_eq_some_addrOf (p := Host.prog) hk).trans
        ((congrArg some (seq_addr (p := prog 0 (rows L ls)) (hb := rows_lt) k)).trans ?_)
      rw [h3, ha]
      unfold val
      rw [ha]
      exact congrArg some (by simp)
    · have e1 : (@instLabelsOfHost H).label? l = none := by
        rw [Option.eq_none_iff_forall_not_mem]
        intro a ha
        have hm := Kraken.label?_eq_some_mem ha
        obtain ⟨d, hd, he⟩ := List.mem_filterMap.mp hm
        obtain ⟨k, hk, e⟩ := List.getElem_of_mem hd
        cases d <;> simp at he
        subst he
        have hg := (List.getElem?_eq_getElem hk).trans (congrArg some e)
        exact hl (mem_rows.mp (prog_at (T := rows L ls) (b := 0) (fun _ _ ↦ Nat.zero_le _) rows_sorted hg)).1
      rw [e1]
      exact (Option.not_isSome_iff_eq_none.mp fun hx ↦ hl ((h l).mp hx)).symm
  obtain ⟨f⟩ := L
  show Kraken.Labels.mk _ = _
  congr 1
  exact funext key

#guard_axioms labelHost_labels

end ProverAsm.Witness.LabelHost
